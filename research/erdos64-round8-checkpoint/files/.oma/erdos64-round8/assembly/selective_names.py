#!/usr/bin/env python3
"""Check only proposed declaration atoms against imported Lean namespaces.

The query covers original and proposed atoms under the root, every explicit
source namespace and all its ancestors, and every explicitly opened namespace.
Both existing constants and namespaces are excluded.  No imported declaration
table is enumerated.  A receipt is bound to the exact comment-free source and
the finite query cross product, imported artifacts, compiler and dependency pins.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
from pathlib import Path
import re
import string
import subprocess
import sys
import time

from flat_assemble import AssemblyError, lex, scoped_declarations, sha
from shorten_identifiers import shorten


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / '.oma/formal-conjectures/lake-manifest.json').exists())
FORMAL = REPO / '.oma/formal-conjectures'
LEAN = REPO.parent / '.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'


def prefixes_for(source: str) -> list[str]:
    prefixes = {''}
    opened_names = set()
    for declaration in scoped_declarations(source):
        namespace = declaration['namespace']
        parts = namespace.split('.') if namespace else []
        prefixes.update('.'.join(parts[:i]) for i in range(len(parts) + 1))
    for match in re.finditer(r'(?m)^open\s+([^\n]+)', source):
        body = match.group(1).strip()
        if body.startswith('scoped '):
            continue
        if body.endswith(' in'):
            body = body[:-3].rstrip()
        if any(x in body for x in ['(', ')', ' in ', ' hiding ', ' renaming ']):
            raise AssemblyError(f'unsupported selective-query open syntax: {body}')
        for name in body.split():
            if not re.fullmatch(r'[A-Za-z_][\w.]*', name):
                raise AssemblyError(f'unsupported selective-query namespace: {name}')
            # An open can be relative to an enclosing namespace. Query every
            # enclosing source namespace as well as its root interpretation.
            prefixes.add(name.removeprefix('_root_.'))
            opened_names.add(name.removeprefix('_root_.'))
    roots = list(prefixes)
    for namespace in roots:
        for opened_namespace in opened_names:
            # Relative opens resolve only if this namespace exists; extra query
            # prefixes are harmless and make the finite exclusion conservative.
            if namespace and opened_namespace not in namespace.split('.'):
                prefixes.add(namespace + '.' + opened_namespace)
    return sorted(prefixes)


def short_pool(source: str, count: int) -> list[str]:
    used = {t.text for t in lex(source) if t.kind == 'name'}
    first = string.ascii_lowercase + string.ascii_uppercase
    rest = first + string.digits
    result = []
    length = 2
    while len(result) < count:
        for prefix in first:
            for suffix in itertools.product(rest, repeat=length-1):
                atom = prefix + ''.join(suffix)
                if atom not in used:
                    result.append(atom)
                    if len(result) >= count:
                        return result
        length += 1
    return result


def quote_name(name: str) -> str:
    if not name:
        return 'Name.anonymous'
    if not re.fullmatch(r'[A-Za-z_][\w.]*', name):
        raise AssemblyError(f'unsupported name in query: {name}')
    return '`' + name


def numeric_string(value: str) -> str:
    return 'String.ofList [' + ','.join(map(str, value.encode())) + ']'


def query(input_path: Path, output_path: Path, *, min_length: int, imports: list[str], extra_paths: list[Path], timeout: int = 90) -> dict:
    input_path = input_path.resolve()
    output_path = output_path.resolve()
    extra_paths = [p.resolve() for p in extra_paths]
    source = input_path.read_text()
    if any(t.kind in {'comment', 'string'} for t in lex(source)):
        raise AssemblyError('selective name query requires comment-free, string-free assembled source')
    declarations = scoped_declarations(source)
    original = sorted({d['name'].split('.')[-1] for d in declarations if len(d['name'].split('.')[-1]) >= min_length and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', d['name'].split('.')[-1])})
    pool = short_pool(source, max(512, 3 * len(original)))
    atoms = sorted(set(original) | set(pool))
    prefixes = prefixes_for(source)
    query_source = ''.join('import ' + name + '\n' for name in imports)
    query_source += '/-! Selective imported-name exclusion query for compact source assembly. -/\n'
    query_source += 'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nopen Lean in\nrun_cmd do\n  let env ← getEnv\n'
    query_source += '  let prefixes : Array Name := #[' + ','.join(map(quote_name, prefixes)) + ']\n'
    query_source += '  let atoms : Array Name := #[' + ','.join(map(quote_name, atoms)) + ']\n'
    query_source += '  for namespaceRoot in prefixes do\n    for atom in atoms do\n      let name := Name.str namespaceRoot atom.getString!\n      if env.contains name || env.isNamespace name then IO.println name\n'
    audit_source = output_path.with_suffix('.query.lean')
    audit_source.write_text(query_source)
    libraries = sorted((FORMAL / '.lake/packages').glob('*/.lake/build/lib/lean'))
    paths = [*extra_paths, *libraries, FORMAL / '.lake/build/lib/lean', LEAN.parent.parent / 'lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    assert 'version 4.33.1,' in subprocess.check_output([str(LEAN), '--version'], text=True)
    mathlib_pin = subprocess.check_output(['git', '-C', str(FORMAL / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip()
    assert mathlib_pin == '0df444a360eaa60ab8c11dca51a86af692955474'
    import_bindings = []
    for imported in imports:
        relative = Path(*imported.split('.')).with_suffix('.olean')
        artifact = next((p / relative for p in paths if (p / relative).exists()), None)
        if artifact is None:
            raise AssemblyError(f'no imported artifact found for {imported}')
        import_bindings.append({'module': imported, 'path': str(artifact), 'sha256': sha(artifact.read_bytes())})
    start = time.monotonic()
    try:
        run = subprocess.run([str(LEAN), '-DwarningAsError=true', str(audit_source)], cwd=FORMAL, env=env, text=True, capture_output=True, timeout=timeout)
        stdout, stderr, code = run.stdout, run.stderr, run.returncode
    except subprocess.TimeoutExpired as error:
        stdout = error.stdout.decode() if isinstance(error.stdout, bytes) else error.stdout or ''
        stderr = error.stderr.decode() if isinstance(error.stderr, bytes) else error.stderr or ''
        code = 124
    output_path.with_suffix('.stdout.log').write_text(stdout)
    output_path.with_suffix('.stderr.log').write_text(stderr)
    matches = stdout.splitlines() if code == 0 else []
    allowed = {'.'.join([p, atom]) if p else atom for p in prefixes for atom in atoms}
    if code == 0 and any(name not in allowed for name in matches):
        raise AssemblyError('selective query produced an unexpected output line')
    receipt = {'status': 'complete selective imported-name query' if code == 0 else 'failed selective imported-name query', 'exit_code': code, 'seconds': time.monotonic()-start, 'input': str(input_path.resolve()), 'input_sha256': sha(source.encode()), 'input_bytes': len(source.encode()), 'minimum_original_length': min_length, 'original_atoms': original, 'replacement_pool': pool, 'query_atoms': atoms, 'query_prefixes': prefixes, 'query_cross_product_size': len(atoms)*len(prefixes), 'matched_constants_or_namespaces': matches, 'reserved_atoms': sorted({name.split('.')[-1] for name in matches}), 'query_source': str(audit_source), 'query_source_sha256': sha(query_source.encode()), 'query_stdout_sha256': sha(stdout.encode()), 'query_stderr_sha256': sha(stderr.encode()), 'imports': imports, 'import_bindings': import_bindings, 'lean_version': '4.33.1', 'mathlib_commit': mathlib_pin, 'name_resolution_scope': 'root, explicit source namespace ancestry, explicit opens and conservative relative-open prefix combinations; existing imported constants and namespaces both excluded'}
    output_path.write_text(json.dumps(receipt, indent=2)+'\n')
    if code:
        print((stdout+stderr)[-4000:], file=sys.stderr)
        raise AssemblyError(f'selective imported-name query failed with exit {code}')
    return receipt


def apply(input_path: Path, output_path: Path, receipt_path: Path, *, min_length: int, exclusions: set[str]) -> dict:
    source = input_path.read_text()
    receipt = json.loads(receipt_path.read_text())
    if receipt.get('status') != 'complete selective imported-name query' or receipt.get('input_sha256') != sha(source.encode()):
        raise AssemblyError('selective imported-name receipt is incomplete or belongs to a different source')
    if min_length < receipt['minimum_original_length']:
        raise AssemblyError('shortening requests unchecked original declaration atoms')
    if receipt['query_prefixes'] != prefixes_for(source):
        raise AssemblyError('selective imported-name namespace scope differs from source')
    for binding in receipt['import_bindings']:
        if sha(Path(binding['path']).read_bytes()) != binding['sha256']:
            raise AssemblyError('queried imported artifact has changed')
    output, result = shorten(source, set(receipt['reserved_atoms']), min_length=min_length, exclusions=exclusions, replacement_pool=receipt['replacement_pool'])
    checked = set(receipt['query_atoms'])
    for row in result['renamed_declarations']:
        if row['old_atom'] not in checked or row['new_atom'] not in checked:
            raise AssemblyError('rename atom was not included in the selective query')
    result['selective_query_receipt'] = str(receipt_path.resolve())
    result['selective_query_receipt_sha256'] = sha(receipt_path.read_bytes())
    output_path.write_text(output)
    output_path.with_suffix('.names.json').write_text(json.dumps(result, indent=2)+'\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    query_parser = sub.add_parser('query')
    query_parser.add_argument('input', type=Path)
    query_parser.add_argument('receipt', type=Path)
    query_parser.add_argument('--min-length', type=int, default=8)
    query_parser.add_argument('--import', dest='imports', action='append', default=None)
    query_parser.add_argument('--lean-path', type=Path, action='append', default=[])
    query_parser.add_argument('--timeout', type=int, default=90)
    apply_parser = sub.add_parser('apply')
    apply_parser.add_argument('input', type=Path)
    apply_parser.add_argument('output', type=Path)
    apply_parser.add_argument('--query-receipt', type=Path, required=True)
    apply_parser.add_argument('--min-length', type=int, default=8)
    apply_parser.add_argument('--exclude', action='append', default=[])
    args = parser.parse_args()
    try:
        if args.command == 'query':
            result = query(args.input, args.receipt, min_length=args.min_length, imports=args.imports or ['Mathlib'], extra_paths=args.lean_path, timeout=args.timeout)
            print(json.dumps({k: result[k] for k in ['status', 'seconds', 'query_cross_product_size']} | {'original_atom_count': len(result['original_atoms']), 'replacement_pool_size': len(result['replacement_pool']), 'matched_count': len(result['matched_constants_or_namespaces'])}))
        else:
            result = apply(args.input, args.output, args.query_receipt, min_length=args.min_length, exclusions=set(args.exclude))
            print(json.dumps({k: result[k] for k in ['status', 'input_bytes', 'output_bytes', 'bytes_saved', 'headroom_bytes', 'output_sha256']} | {'renamed_count': len(result['renamed_declarations']), 'skipped_count': len(result['skipped_declarations'])}))
    except (OSError, UnicodeError, AssemblyError) as error:
        print(f'selective-name error: {error}', file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
