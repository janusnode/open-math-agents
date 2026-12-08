#!/usr/bin/env python3
"""Faithful, fail-closed assembly of an ordered list of Lean source parts.

The assembler does not rewrite theorem terms.  It removes comments, imports of
other explicitly supplied parts, and #print commands, then joins the parts in
the requested order.  Whitespace within nonempty lines is preserved by default.
An optional punctuation-only formatter is deliberately separate from assembly.
Every input and transformation has an exact UTF-8 byte count and SHA-256 receipt.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
from pathlib import Path
import re
import sys


class AssemblyError(ValueError):
    pass


RAW_PREFIX = re.compile(r'r#+"|s!"')


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclasses.dataclass(frozen=True)
class Token:
    text: str
    start: int
    end: int
    line: int
    kind: str


def lex(source: str) -> list[Token]:
    """Read identifiers/comments/literals without interpreting Lean syntax.

    Unicode names and name suffix apostrophes are accepted.  Character literals
    are recognized only in their exact scalar/escape forms, preventing x' from
    being treated as a literal.  Raw string and interpolated string syntax is
    rejected, rather than being approximately stripped.
    """
    tokens: list[Token] = []
    i = 0
    line = 1
    while i < len(source):
        begin = i
        first_line = line
        if RAW_PREFIX.match(source, i):
            raise AssemblyError(f'unsupported raw/interpolated string syntax on line {first_line}')
        if source[i].isspace():
            i += 1
            while i < len(source) and source[i].isspace():
                i += 1
            kind = 'space'
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
            kind = 'comment'
        elif source.startswith('/-', i):
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith('/-', i):
                    depth += 1
                    i += 2
                elif source.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise AssemblyError(f'unterminated block comment on line {first_line}')
            kind = 'comment'
        elif source[i] == '"':
            i += 1
            while i < len(source):
                if source[i] == '\\':
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise AssemblyError(f'unterminated string on line {first_line}')
            kind = 'string'
        elif source[i] == '«':
            end = source.find('»', i + 1)
            if end < 0:
                raise AssemblyError(f'unterminated escaped name on line {first_line}')
            i = end + 1
            kind = 'name'
        elif source[i] == "'" and re.match(r"'(?:[^'\\\n]|\\(?:[nrt\\'\"0]|x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}))'", source[i:]):
            match = re.match(r"'(?:[^'\\\n]|\\(?:[nrt\\'\"0]|x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}))'", source[i:])
            i += len(match.group())
            kind = 'char'
        elif source[i].isalpha() or source[i] == '_':
            i += 1
            while i < len(source) and (source[i].isalnum() or source[i] in "_'₀₁₂₃₄₅₆₇₈₉"):
                i += 1
            kind = 'name'
        else:
            i += 1
            kind = 'symbol'
        text = source[begin:i]
        tokens.append(Token(text, begin, i, first_line, kind))
        line += text.count('\n')
    for a, b in zip(tokens, tokens[1:]):
        if a.kind == 'name' and a.text in {'r', 's'} and b.kind == 'string' and a.end == b.start:
            raise AssemblyError(f'raw/interpolated string syntax on line {a.line}')
    return tokens


def uncomment(source: str) -> str:
    """Replace comments with whitespace, retaining newlines and token separation."""
    out: list[str] = []
    for token in lex(source):
        if token.kind == 'comment':
            out.append(' ' + '\n' * token.text.count('\n'))
        else:
            out.append(token.text)
    return ''.join(out)


def commands(source: str) -> list[tuple[int, str]]:
    """Conservative line-leading command inventory for the supplied source style."""
    result = []
    for line, body in enumerate(source.splitlines(), 1):
        if body and not body[0].isspace():
            match = re.match(r'(?:@\[[^\n]*?\]\s*)?(\S+)', body)
            if match:
                result.append((line, match.group(1)))
    return result


IMPORT = re.compile(r'(?m)^[ \t]*import[ \t]+([^\n]+)[ \t]*\n?')
PRINT = re.compile(r'(?m)^[ \t]*#print\b[^\n]*(?:\n|$)')
DECL = re.compile(r'(?m)^(?:@\[[^\]\n]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe)\s+)*)(?:def|theorem|lemma|abbrev|opaque|structure|inductive|class|instance)\s+([A-Za-z_][\w\u2080-\u2089\']*(?:\.[A-Za-z_][\w\u2080-\u2089\']*)*)')


def import_names(source: str) -> list[str]:
    names = []
    for match in IMPORT.finditer(source):
        row = match.group(1).split()
        if not row or any(not re.fullmatch(r'[\w.]+', x) for x in row):
            raise AssemblyError(f'unsupported import syntax: {match.group().strip()}')
        names.extend(row)
    return names


def private_names(source: str) -> list[str]:
    return [d['full_name'] for d in scoped_declarations(source) if d['private']]


def scoped_declarations(source: str) -> list[dict]:
    """Track namespace and section commands for line-leading declarations.

    This does not guess at arbitrary command syntax.  Unbalanced scopes are an
    error, so a partial module or a source style outside the scanner's supported
    subset cannot silently receive an incorrect collision/rename analysis.
    """
    stack: list[tuple[str, str, list[str]]] = []
    namespace: list[str] = []
    by_start = {m.start(): m for m in DECL.finditer(source)}
    result = []
    offset = 0
    for line_number, line in enumerate(source.splitlines(True), 1):
        if line and not line[0].isspace():
            match = re.match(r'namespace\s+([\w.]+)\s*$', line)
            if match:
                name = match.group(1)
                old = list(namespace)
                if name.startswith('_root_.'):
                    namespace = name[len('_root_.'):].split('.')
                else:
                    namespace += name.split('.')
                stack.append(('namespace', name, old))
            else:
                match = re.match(r'(?:noncomputable\s+)?section(?:\s+(\w+))?\s*$', line)
                if match:
                    stack.append(('section', match.group(1) or '', list(namespace)))
                else:
                    match = re.match(r'end(?:\s+([\w.]+))?\s*$', line)
                    if match:
                        if not stack:
                            raise AssemblyError(f'end without a supported scope on line {line_number}')
                        kind, scope_name, old = stack.pop()
                        if match.group(1) and match.group(1) != scope_name:
                            raise AssemblyError(f'scope end mismatch on line {line_number}: {match.group(1)} != {scope_name}')
                        namespace = old
            declaration = by_start.get(offset)
            if declaration:
                name = declaration.group(2)
                full = name[len('_root_.'):] if name.startswith('_root_.') else '.'.join([*namespace, name])
                result.append({'name': name, 'full_name': full, 'namespace': '.'.join(namespace), 'private': 'private' in declaration.group(1).split(), 'start': declaration.start(), 'end': declaration.end(), 'line': line_number})
        offset += len(line)
    if stack:
        raise AssemblyError(f'unclosed namespace/section scopes: {[s[1] for s in stack]}')
    return result


def name_occurrences(source: str, name: str) -> list[Token]:
    return [t for t in lex(source) if t.kind == 'name' and t.text == name]


def rename_private(source: str, full_name: str, new: str) -> str:
    """Rename a module-local private atom, failing on ambiguous qualified uses.

    Existing sources use simple private declarations and unqualified references.
    A name shared with another declaration or explicitly occurring in a qualified
    name is refused; an integrator must resolve those scopes by hand.
    """
    name = full_name.split('.')[-1]
    declarations = [d for d in scoped_declarations(source) if d['name'].split('.')[-1] == name]
    if len(declarations) != 1 or declarations[0]['name'] != name or declarations[0]['full_name'] != full_name:
        raise AssemblyError(f'private name {full_name} is ambiguous within its part')
    tokens = lex(source)
    changes = []
    for index, token in enumerate(tokens):
        if token.kind != 'name' or token.text != name:
            continue
        prior = next((x for x in reversed(tokens[:index]) if x.kind not in {'space', 'comment'}), None)
        after = next((x for x in tokens[index+1:] if x.kind not in {'space', 'comment'}), None)
        if prior and prior.text == '.' or after and after.text == '.':
            raise AssemblyError(f'qualified/private field ambiguity for {name} on line {token.line}')
        changes.append((token.start, token.end, new))
    for begin, end, replacement in reversed(changes):
        source = source[:begin] + replacement + source[end:]
    return source


def compact_whitespace(source: str) -> str:
    """Only whitespace adjacent to selected punctuation; indentation is untouched.

    The whitelist omits period, minus, slash, Unicode infix operators, and command
    separators.  Each literal token is copied verbatim.  This is opt-in because
    even punctuation whitespace can affect Lean's parser; kernel check required.
    """
    out = []
    for line in source.splitlines(True):
        match = re.fullmatch(r'([ \t]*)(.*?)(\n?)', line)
        indent, body, newline = match.groups()
        tokens = lex(body)
        if any(t.kind in {'string', 'char'} for t in tokens):
            out.append(line)
            continue
        body = re.sub(r' *([,:=+*]) *', r'\1', body)
        body = re.sub(r'([([{⟨]) +', r'\1', body)
        body = re.sub(r' +([])}⟩])', r'\1', body)
        out.append(indent + body + newline)
    return ''.join(out)


def clean_part(source: str, known_modules: set[str], kept_imports: set[str], prior_modules: set[str], strict_order: bool) -> tuple[str, dict]:
    stripped = uncomment(source)
    imports = import_names(stripped)
    for imported in imports:
        if imported not in known_modules | kept_imports:
            raise AssemblyError(f'import {imported} is neither a supplied part nor an allowed external import')
        if strict_order and imported in known_modules and imported not in prior_modules:
            raise AssemblyError(f'import {imported} does not precede its consumer')
    stripped = IMPORT.sub('', stripped)
    stripped = PRINT.sub('', stripped)
    stripped = re.sub(r'(?m)^[ \t]+$', '', stripped)
    stripped = re.sub(r'\n\s*\n+', '\n', stripped).strip() + '\n'
    return stripped, {'imports': imports, 'source_bytes': len(source.encode()), 'uncommented_bytes': len(uncomment(source).encode()), 'clean_bytes': len(stripped.encode())}


def load_parts(path: Path) -> list[dict]:
    raw = json.loads(path.read_text())
    if isinstance(raw, dict):
        raw = raw.get('parts', raw.get('ordered_modules', raw.get('modules')))
    if not isinstance(raw, list) or not raw:
        raise AssemblyError('manifest must be a nonempty ordered array or contain parts/ordered_modules/modules')
    result = []
    for row in raw:
        if not isinstance(row, dict) or not {'module', 'path'} <= row.keys():
            raise AssemblyError('each ordered part needs module and path')
        filename = Path(row['path'])
        if not filename.is_absolute():
            filename = path.parent / filename
        result.append(dict(row, path=str(filename.resolve())))
    return result


def assemble(parts: list[dict], kept_imports: list[str], *, strict_order: bool = True, fix_private: bool = False, compact: bool = False, forbid_quotes: bool = True, scope_options: str | None = None) -> tuple[str, dict]:
    names = [p['module'] for p in parts]
    if len(names) != len(set(names)):
        raise AssemblyError('duplicate input module names')
    provided = [name for row in parts for name in [row['module'], *row.get('provides', [])]]
    if len(provided) != len(set(provided)):
        raise AssemblyError('multiple parts claim the same module/provided-module name')
    known = set(provided)
    external = set(kept_imports)
    clean = []
    prior: set[str] = set()
    private_owner: dict[str, int] = {}
    renamings = []
    receipt = []
    for index, row in enumerate(parts):
        path = Path(row['path'])
        data = path.read_bytes()
        source = data.decode('utf-8')
        if row.get('sha256') and row['sha256'] != sha(data):
            raise AssemblyError(f'input SHA-256 mismatch: {path}')
        if row.get('bytes') is not None and row['bytes'] != len(data):
            raise AssemblyError(f'input byte count mismatch: {path}')
        text, metrics = clean_part(source, known, external, prior, strict_order)
        for name in private_names(text):
            if name in private_owner:
                if not fix_private:
                    raise AssemblyError(f'private atom {name} collides in {names[private_owner[name]]} and {row["module"]}')
                replacement = f'r8p{index}_{name.split(".")[-1]}'
                if name_occurrences(text, replacement) or any(name_occurrences(p, replacement) for p in clean):
                    raise AssemblyError(f'generated private atom already exists: {replacement}')
                text = rename_private(text, name, replacement)
                renamings.append({'module': row['module'], 'from': name, 'to': replacement})
            else:
                private_owner[name] = index
        before_compact = len(text.encode())
        option_transform = None
        if scope_options:
            if scope_options not in {'proofs', 'all', 'ground'}:
                raise AssemblyError('option scoping mode must be proofs, ground or all')
            from source_transforms import scope_global_options
            text, option_transform = scope_global_options(text, proofs_only=scope_options == 'proofs', ground_only=scope_options == 'ground')
        if compact:
            text = compact_whitespace(text)
        if forbid_quotes and any(t.kind == 'string' for t in lex(text)):
            raise AssemblyError(f'string literal remains in {row["module"]}')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', uncomment(text)):
            raise AssemblyError(f'forbidden proof or trust command in {row["module"]}')
        receipt.append({'module': row['module'], 'provides': row.get('provides', []), 'path': str(path), 'bytes': len(data), 'sha256': sha(data), **metrics, 'before_compact_bytes': before_compact, 'option_transform': option_transform, 'assembled_bytes': len(text.encode()), 'assembled_sha256': sha(text.encode()), 'private_names': private_names(text), 'commands': sorted(set(x[1] for x in commands(text)))})
        clean.append(text)
        prior.update([row['module'], *row.get('provides', [])])
    prefix = ''.join(f'import {name}\n' for name in kept_imports)
    output = prefix + ''.join(clean)
    data = output.encode()
    ledger = {'status': 'assembled source; no kernel-check assertion', 'parts': receipt, 'source_bytes': len(data), 'source_sha256': sha(data), 'limit_bytes': 524288, 'headroom_bytes': 524288-len(data), 'kept_imports': kept_imports, 'private_renamings': renamings, 'compacted_punctuation': compact, 'option_scoping_mode': scope_options, 'source_has_doublequotes': '"' in output, 'source_has_string_literals': any(t.kind == 'string' for t in lex(output)), 'character_literal_count': sum(t.kind == 'char' for t in lex(output))}
    return output, ledger


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--receipt', type=Path)
    parser.add_argument('--keep-import', action='append', default=None)
    parser.add_argument('--allow-out-of-order', action='store_true')
    parser.add_argument('--rename-private-collisions', action='store_true')
    parser.add_argument('--compact-punctuation', action='store_true')
    option_group = parser.add_mutually_exclusive_group()
    option_group.add_argument('--scope-proof-options', action='store_true')
    option_group.add_argument('--scope-all-options', action='store_true')
    parser.add_argument('--allow-quoted-literals', action='store_true')
    parser.add_argument('--require-under-limit', action='store_true')
    args = parser.parse_args()
    try:
        output, receipt = assemble(load_parts(args.manifest), args.keep_import or ['Mathlib'], strict_order=not args.allow_out_of_order, fix_private=args.rename_private_collisions, compact=args.compact_punctuation, forbid_quotes=not args.allow_quoted_literals, scope_options='proofs' if args.scope_proof_options else 'all' if args.scope_all_options else None)
        if args.require_under_limit and receipt['headroom_bytes'] < 0:
            raise AssemblyError(f'source exceeds 524288 bytes by {-receipt["headroom_bytes"]}')
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(output)
        target = args.receipt or args.output.with_suffix('.assembly.json')
        target.write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps({k: receipt[k] for k in ['status', 'source_bytes', 'source_sha256', 'headroom_bytes', 'private_renamings']}))
    except (OSError, UnicodeError, AssemblyError) as error:
        print(f'assembly error: {error}', file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
