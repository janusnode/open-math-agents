#!/usr/bin/env python3
"""Compact source-position snapshots of a running JSON Lean profile check."""

from bisect import bisect_right
from pathlib import Path
import json
import re
import sys
import time

from flat_assemble import scoped_declarations

run = Path(sys.argv[1]).resolve()
receipt = json.loads((run / 'NATIVE-PROFILE-RECEIPT.json').read_text())
source = (run / 'H2.lean').read_text()
declarations = scoped_declarations(source)
decl_lines = [d['line'] for d in declarations]
mapping = {d['new_atom']: d['full_name'] for d in json.loads((run / 'H2Mangled.names.json').read_text())['renamed_declarations']}
messages = []
for line in Path(receipt['stdout']).read_text(errors='replace').splitlines():
    try:
        message = json.loads(line)
        if isinstance(message, dict):
            messages.append(message)
    except json.JSONDecodeError:
        continue


def describe(message):
    line = (message.get('pos') or {}).get('line', 0)
    index = bisect_right(decl_lines, line)-1
    declaration = declarations[index] if index >= 0 else {}
    atom = declaration.get('name', '').split('.')[-1]
    return {'line': line, 'declaration': mapping.get(atom, declaration.get('full_name')), 'message': message.get('data', '').strip()}


profiles = []
for message in messages:
    matches = re.findall(r'took ([0-9.]+)(ms|s)', message.get('data', ''))
    if matches:
        durations = [float(value)/(1000 if unit == 'ms' else 1) for value, unit in matches]
        description = describe(message)
        if len(matches) > 1:
            description['message'] = description['message'].splitlines()[0] + f' (+{len(matches)-1} further profile entries)'
        profiles.append(dict(description, seconds=sum(durations), maximum_entry_seconds=max(durations), profile_entries=len(matches)))
errors = [describe(message) for message in messages if message.get('severity') == 'error']
result = {'status': receipt['status'], 'source_bytes': receipt['source_bytes'], 'source_sha256': receipt['source_sha256'], 'native_pid': receipt.get('native_pid'), 'elapsed_seconds': receipt.get('seconds', time.time()-(run / 'NATIVE-PROFILE-RECEIPT.json').stat().st_mtime), 'stdout_bytes': Path(receipt['stdout']).stat().st_size, 'json_messages': len(messages), 'error_count': len(errors), 'errors': errors[-8:], 'latest_profiles': profiles[-6:], 'slowest_profiles': sorted(profiles, key=lambda p: -p['seconds'])[:8]}
print(json.dumps(result))
