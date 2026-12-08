#!/usr/bin/env python3
"""Run the frozen client's exact token gates without staging or compiling Lean.

This is a source preflight, not an official proof verdict.  It extracts the
authoritative strip_comments function and BANNED regex list from the selected
local lint.py and records that file's SHA-256.  File naming, exact target type,
statement guard and axiom audits remain the official checker's responsibility.
"""

import argparse
import ast
import json
from pathlib import Path
import re
import sys

from flat_assemble import sha


def preflight(path: Path, linter: Path, required_import: str | None = None):
    tree = ast.parse(linter.read_text())
    strip = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'strip_comments')
    banned_node = next(n for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in n.targets))
    banned = ast.literal_eval(banned_node.value)
    errors = []
    namespace = {'errors': errors}
    exec(compile(ast.Module(body=[strip], type_ignores=[]), str(linter), 'exec'), namespace)
    raw = path.read_bytes()
    if len(raw) > 524288:
        errors.append('file larger than 512 KiB')
    try:
        source = raw.decode('utf-8')
    except UnicodeDecodeError:
        source = ''
        errors.append('file is not UTF-8')
    code = namespace['strip_comments'](source)
    if '"' in code:
        errors.append('no double-quote characters (string literals) allowed')
    if '\x00' in code:
        errors.append('NUL byte')
    for pattern in banned:
        match = re.search(pattern, code)
        if match:
            errors.append(f'forbidden: {match.group(0)!r}')
    for match in re.finditer(r'@\[([^\]]*)\]', code):
        if match.group(1).strip() not in ('simp', 'local simp'):
            errors.append(f'attribute @[{match.group(1)}] not allowed (only @[simp], @[local simp])')
    for match in re.finditer(r'\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?', code):
        name, value, has_in = match.group(2) or '', match.group(3) or '', match.group(4)
        if name not in ('maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize') or not value.isdigit() or not has_in:
            errors.append(f'set_option {name} {value} not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)')
    lines = [line for line in code.splitlines() if line.strip()]
    imports = [line.strip() for line in lines if re.match(r'\s*import\b', line)]
    if required_import and (not imports or imports[0] != 'import ' + required_import):
        errors.append('first line must be: import ' + required_import)
    for line in imports[1:]:
        if not re.fullmatch(r'import Mathlib(\.[A-Za-z0-9_]+)*', line):
            errors.append(f'only Mathlib imports may follow the first import: {line!r}')
    body_started = False
    for line in lines:
        if re.match(r'\s*import\b', line):
            if body_started:
                errors.append('imports must come first')
                break
        else:
            body_started = True
    return {'status': 'passed frozen-client source token preflight' if not errors else 'failed frozen-client source token preflight', 'ok': not errors, 'source': str(path.resolve()), 'source_bytes': len(raw), 'source_sha256': sha(raw), 'linter': str(linter.resolve()), 'linter_sha256': sha(linter.read_bytes()), 'banned_regex_count': len(banned), 'required_import': required_import, 'imports': imports, 'errors': errors, 'scope': 'Source token, option, attribute, size, UTF-8 and import preflight only; no exact-target or kernel/axiom verdict.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--lint-source', type=Path, default=Path(__file__).resolve().parents[2] / 'erdos64-round7/client-snapshot/tools/lint.py')
    parser.add_argument('--required-import')
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    receipt = preflight(args.input, args.lint_source, args.required_import)
    (args.receipt or args.input.with_suffix('.preflight.json')).write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt))
    raise SystemExit(0 if receipt['ok'] else 1)


if __name__ == '__main__':
    main()
