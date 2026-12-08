#!/usr/bin/env python3
"""Conservatively shorten long custom declaration atoms in flat Lean source.

This mechanical pass requires a complete imported-environment name receipt.
It refuses overloaded source atoms, imported-name overlaps, syntax quotations,
and occurrences that could introduce a local binder.  Successful output is a
new candidate requiring a fresh strict kernel check.  Neither the original
candidate nor its receipt is modified.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

from flat_assemble import AssemblyError, lex, scoped_declarations, sha


LOCAL_COMMANDS = {'intro', 'intros', 'rintro', 'rintros', 'rename_i', 'rcases', 'obtain', 'case', 'cases', 'induction', 'ext', 'funext', 'generalize'}
LOCAL_PREFIXES = {'let', 'have', 'suffices', 'fun', '∀', '∃', 'forall', 'where', 'with'}
UNSUPPORTED_COMMANDS = {'syntax', 'macro', 'elab', 'notation', 'initialize', 'builtin_initialize', 'run_cmd', 'run_meta', 'set_option'}
RESERVED_IDENTIFIERS = {'as', 'at', 'by', 'do', 'if', 'in', 'of', 'or', 'to', 'is', 'on', 'be', 'all', 'and', 'def', 'end', 'for', 'fun', 'let', 'new', 'not', 'out', 'set', 'try', 'use', 'run', 'axiom', 'case', 'class', 'deriving', 'else', 'exists', 'forall', 'import', 'inductive', 'instance', 'match', 'mutual', 'namespace', 'noncomputable', 'opaque', 'open', 'partial', 'private', 'protected', 'renaming', 'return', 'section', 'set_option', 'structure', 'syntax', 'theorem', 'then', 'universe', 'unsafe', 'variable', 'where', 'with'}


def imported_atoms(receipt_path: Path) -> tuple[set[str], dict]:
    manifest = json.loads(receipt_path.read_text())
    if manifest.get('status') != 'complete imported environment constant-name inventory':
        raise AssemblyError('reserved-name receipt does not certify a complete imported environment')
    if manifest.get('imports') != ['Mathlib']:
        raise AssemblyError('reserved-name receipt must describe exactly import Mathlib')
    if manifest.get('lean_version') != '4.33.1' or manifest.get('mathlib_commit') != '0df444a360eaa60ab8c11dca51a86af692955474':
        raise AssemblyError('reserved-name receipt has unrecognized pinned Lean/Mathlib version')
    path = Path(manifest['name_file'])
    data = path.read_bytes()
    if sha(data) != manifest['name_file_sha256']:
        raise AssemblyError('imported-name file hash does not match receipt')
    names = data.decode().splitlines()
    if len(names) != manifest['constant_count']:
        raise AssemblyError('imported-name count does not match receipt')
    atoms = set()
    for name in names:
        atoms.update(name.replace('«', '').replace('»', '').split('.'))
    return atoms, manifest


def binder_ambiguity(tokens, index: int, declaration_starts: set[int], line_tokens: dict[int, list], group_context=None, line_keywords=None) -> str | None:
    token = tokens[index]
    if token.start in declaration_starts:
        return None
    row_text = line_keywords[token.line] if line_keywords is not None else {x.text for x in line_tokens[token.line]}
    if row_text & LOCAL_COMMANDS:
        return 'occurrence on a binder-producing tactic line'
    previous = tokens[index-1].text if index else ''
    if previous in LOCAL_PREFIXES:
        return f'occurrence follows local-binder keyword {previous}'
    if previous == '`':
        return 'occurrence appears in a syntax quotation'
    # A name before the first colon in an open (), {}, or [] group is a
    # potential explicit/implicit/instance binder, even in multiline headers.
    if group_context is not None:
        group = group_context[index]
        if group is not None and group['first_colon'] is not None and group['first_colon'] > index:
            return 'occurrence may name a binder before a colon'
    # Multiple untyped binders after fun/forall/let/have and before their
    # terminating arrow, colon, assignment or comma are refused conservatively.
    for j in range(index-1, -1, -1):
        prior = tokens[j]
        if prior.text in {'=>', '→', ':', ':=', ',', ';', 'by', '='}:
            break
        if prior.text in {'fun', '∀', '∃', 'forall', 'let', 'have', 'suffices'}:
            return 'occurrence lies in a possible untyped binder clause'
        if prior.line < token.line - 2:
            break
    return None


def shorten(source: str, reserved: set[str], *, min_length: int = 20, exclusions: set[str] | None = None, max_count: int | None = None, replacement_pool: list[str] | None = None) -> tuple[str, dict]:
    exclusions = exclusions or set()
    all_tokens = lex(source)
    if any(t.kind == 'comment' for t in all_tokens):
        raise AssemblyError('shortening requires comment-free assembled input')
    if any(t.kind == 'string' for t in all_tokens):
        raise AssemblyError('shortening requires source without string literals')
    tokens = [t for t in all_tokens if t.kind != 'space']
    if any(t.kind == 'name' and t.text in {'syntax', 'macro', 'elab', 'notation', 'initialize', 'builtin_initialize', 'run_cmd', 'run_meta'} for t in tokens):
        raise AssemblyError('source contains unsupported metaprogramming or notation commands')
    declarations = scoped_declarations(source)
    counts = Counter(d['name'].split('.')[-1] for d in declarations)
    occurrences = {}
    line_tokens = {}
    token_by_start = {}
    group_context = []
    groups = []
    pairs = {')': '(', '}': '{', ']': '['}
    for i, token in enumerate(tokens):
        token_by_start[token.start] = token
        line_tokens.setdefault(token.line, []).append(token)
        group_context.append(groups[-1] if groups else None)
        if token.text in {'(', '{', '['}:
            groups.append({'kind': token.text, 'first_colon': None})
        elif token.text in pairs:
            if groups and groups[-1]['kind'] == pairs[token.text]:
                groups.pop()
        elif token.text == ':' and groups and groups[-1]['first_colon'] is None:
            groups[-1]['first_colon'] = i
        if token.kind == 'name':
            occurrences.setdefault(token.text, []).append(i)
    line_keywords = {line: {token.text for token in row} & LOCAL_COMMANDS for line, row in line_tokens.items()}
    source_atoms = set(occurrences)
    candidates = []
    rejected = []
    for declaration in declarations:
        atom = declaration['name'].split('.')[-1]
        if len(atom) < min_length or atom in exclusions or declaration['full_name'] in exclusions:
            continue
        reason = None
        if counts[atom] != 1:
            reason = 'same declaration atom occurs in multiple source scopes'
        elif atom in reserved:
            reason = 'declaration atom overlaps an imported environment name component'
        elif not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', atom):
            reason = 'non-ASCII or apostrophe-bearing declaration atom'
        elif declaration['name'] != atom:
            reason = 'explicitly qualified declaration name'
        # The exact declaration token is the only non-reference occurrence
        # accepted.  It is found lexically within the recognized header.
        header_start = declaration['end'] - len(atom)
        header_token = token_by_start.get(header_start)
        starts = {header_start} if header_token and header_token.text == atom else set()
        if len(starts) != 1:
            reason = 'declaration header name is ambiguous'
        if not reason:
            for index in occurrences.get(atom, []):
                if index and tokens[index-1].text == '.':
                    qualifiers = []
                    cursor = index-1
                    while cursor >= 1 and tokens[cursor].text == '.' and tokens[cursor-1].kind == 'name':
                        qualifiers.insert(0, tokens[cursor-1].text)
                        cursor -= 2
                    qualifier = '.'.join(qualifiers)
                    namespace = declaration['namespace']
                    if not qualifier or not (qualifier == namespace or qualifier == '_root_.' + namespace or qualifier == '_root_' and not namespace or namespace.endswith('.' + qualifier)):
                        reason = 'qualified occurrence is not unambiguously in the declaration namespace'
                        break
                reason = binder_ambiguity(tokens, index, starts, line_tokens, group_context, line_keywords)
                if reason:
                    break
        if reason:
            rejected.append({'full_name': declaration['full_name'], 'atom': atom, 'reason': reason})
            continue
        candidates.append((declaration, len(occurrences.get(atom, []))))
    # Largest proven lexical savings first; assignments remain deterministic.
    candidates.sort(key=lambda x: (-(len(x[0]['name']) - 3) * x[1], x[0]['full_name']))
    if max_count is not None:
        candidates = candidates[:max_count]
    mapping = {}
    rows = []
    next_id = 0
    for declaration, uses in candidates:
        while True:
            if replacement_pool is not None:
                if next_id >= len(replacement_pool):
                    raise AssemblyError('selectively checked replacement-name pool exhausted')
                replacement = replacement_pool[next_id]
            else:
                replacement = 'r' + str(next_id)
            next_id += 1
            if replacement not in source_atoms and replacement not in reserved and replacement not in RESERVED_IDENTIFIERS and replacement not in mapping.values():
                break
        atom = declaration['name']
        if len(replacement) >= len(atom):
            continue
        mapping[atom] = replacement
        rows.append({'full_name': declaration['full_name'], 'old_atom': atom, 'new_atom': replacement, 'occurrences': uses, 'utf8_bytes_saved': uses * (len(atom.encode()) - len(replacement.encode()))})
    edits = [(t.start, t.end, mapping[t.text]) for t in tokens if t.kind == 'name' and t.text in mapping]
    output = source
    for begin, end, replacement in reversed(edits):
        output = output[:begin] + replacement + output[end:]
    # Lexical structure must be unchanged after a one-for-one atom rewrite.
    before = [(t.kind, mapping.get(t.text, t.text)) for t in tokens]
    after = [(t.kind, t.text) for t in lex(output) if t.kind != 'space']
    if before != after:
        raise AssemblyError('renaming altered the token structure')
    expected = sum(row['utf8_bytes_saved'] for row in rows)
    if len(source.encode()) - len(output.encode()) != expected:
        raise AssemblyError('byte delta does not match the name-substitution ledger')
    return output, {'status': 'mechanically shortened candidate; fresh kernel check required', 'input_bytes': len(source.encode()), 'input_sha256': sha(source.encode()), 'output_bytes': len(output.encode()), 'output_sha256': sha(output.encode()), 'bytes_saved': expected, 'renamed_declarations': rows, 'skipped_declarations': rejected, 'minimum_original_length': min_length, 'exclusions': sorted(exclusions), 'token_structure_preserved': True, 'headroom_bytes': 524288-len(output.encode())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--reserved-name-receipt', type=Path, required=True)
    parser.add_argument('--receipt', type=Path)
    parser.add_argument('--min-length', type=int, default=20)
    parser.add_argument('--exclude', action='append', default=[])
    parser.add_argument('--max-count', type=int)
    args = parser.parse_args()
    try:
        reserved, imported = imported_atoms(args.reserved_name_receipt)
        output, receipt = shorten(args.input.read_text(), reserved, min_length=args.min_length, exclusions=set(args.exclude), max_count=args.max_count)
        receipt['imported_environment_receipt'] = str(args.reserved_name_receipt.resolve())
        receipt['imported_environment_receipt_sha256'] = sha(args.reserved_name_receipt.read_bytes())
        receipt['imported_environment_name_file_sha256'] = imported['name_file_sha256']
        args.output.write_text(output)
        target = args.receipt or args.output.with_suffix('.names.json')
        target.write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps({k: receipt[k] for k in ['status', 'input_bytes', 'output_bytes', 'output_sha256', 'bytes_saved', 'headroom_bytes']} | {'renamed_count': len(receipt['renamed_declarations']), 'skipped_count': len(receipt['skipped_declarations'])}))
    except (OSError, UnicodeError, AssemblyError) as error:
        print(f'name-shortening error: {error}', file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
