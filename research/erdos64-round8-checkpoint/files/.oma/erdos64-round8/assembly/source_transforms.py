#!/usr/bin/env python3
"""Optional, separately receipted compact-source transformations.

All transformed candidates require a fresh strict kernel check.  The input is
never modified.  Supported transformations are intentionally narrow: the six
known generated CompactInputs aliases per stage and numeric global Lean options.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

from flat_assemble import AssemblyError, DECL, lex, scoped_declarations, sha


ALLOWED_OPTIONS = {'maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize'}
OPTION = re.compile(r'^set_option\s+(\S+)\s+(\S+)(\s+in)?\s*$')
DECL_HEAD = re.compile(r'^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(def|theorem|lemma|abbrev|structure|inductive|class|instance)\b')


def scope_global_options(source: str, *, proofs_only: bool = False, ground_only: bool = False) -> tuple[str, dict]:
    """Replace global numeric options by equivalent declaration-local wrappers.

    Options are tracked per original module before assembly, or within balanced
    namespace/section scopes.  Existing local option wrappers retain precedence.
    A declaration receives only options that were active at its original site.
    """
    if any(t.kind == 'comment' for t in lex(source)):
        raise AssemblyError('global option conversion requires comment-free source')
    scoped_declarations(source)  # Fail closed on unrecognized/unbalanced scopes.
    active = {}
    stack = []
    output = []
    pending = []
    rows = []
    applied = []
    omitted = []
    source_lines = source.splitlines(True)
    tactic_lines = set()
    if proofs_only or ground_only:
        command_line = re.compile(r'^(?:@\[|set_option\b|open\b|namespace\b|section\b|end\b|variable\b|include\b|omit\b|(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class|instance)\b)')
        for index, line in enumerate(source_lines):
            if not DECL_HEAD.match(line):
                continue
            end = index + 1
            while end < len(source_lines) and not command_line.match(source_lines[end]):
                end += 1
            block = ''.join(source_lines[index:end])
            if (re.search(r'\bdecide\b', block) if ground_only else re.search(r'\bby\b', block)) or DECL_HEAD.match(line).group(1) == 'instance':
                tactic_lines.add(index + 1)
    for line_number, line in enumerate(source_lines, 1):
        if line and not line[0].isspace():
            option = OPTION.fullmatch(line.rstrip('\n'))
            if option:
                name, value, local = option.groups()
                if name not in ALLOWED_OPTIONS or not value.isdigit():
                    raise AssemblyError(f'unsupported option {name} {value} on line {line_number}')
                if local:
                    pending.append(line)
                    continue
                if pending:
                    raise AssemblyError(f'global option inside pending local wrapper on line {line_number}')
                active[name] = value
                rows.append({'line': line_number, 'name': name, 'value': value})
                continue
            if re.fullmatch(r'@\[(?:local\s+)?simp\]\s*\n?', line):
                pending.append(line)
                continue
            declaration = DECL.match(line)
            declaration_head = DECL_HEAD.match(line)
            simple_command = re.match(r'^(open|variable|include|omit)\b', line)
            if declaration_head or simple_command:
                should_wrap = active and (not (proofs_only or ground_only) or line_number in tactic_lines)
                if should_wrap:
                    output.extend(f'set_option {name} {value} in\n' for name, value in active.items())
                    label = declaration.group(2) if declaration else ('<anonymous ' + declaration_head.group(1) + '>') if declaration_head else '<' + simple_command.group(1) + '>'
                    applied.append({'line': line_number, 'declaration': label, 'options': dict(active)})
                elif active:
                    omitted.append({'line': line_number, 'declaration': declaration.group(2) if declaration else '<direct command>', 'options': dict(active)})
                output.extend(pending)
                pending = []
                output.append(line)
                continue
            if re.fullmatch(r'namespace\s+[\w.]+\s*\n?|(?:noncomputable\s+)?section(?:\s+\w+)?\s*\n?', line):
                if pending:
                    raise AssemblyError(f'local option wrapper before scope command on line {line_number}')
                stack.append(dict(active))
            elif re.fullmatch(r'end(?:\s+[\w.]+)?\s*\n?', line):
                if pending:
                    raise AssemblyError(f'local option wrapper before end on line {line_number}')
                if not stack:
                    raise AssemblyError(f'end without scope on line {line_number}')
                active = stack.pop()
        if pending:
            if line.strip():
                # A wrapper may span line breaks but cannot be attached to an
                # unsupported command, where its intended scope is uncertain.
                raise AssemblyError(f'local option wrapper precedes unsupported command on line {line_number}')
            pending.append(line)
        else:
            output.append(line)
    if pending or stack:
        raise AssemblyError('unfinished local option wrapper or scope')
    result = ''.join(output)
    for match in re.finditer(r'(?m)^set_option[^\n]*$', result):
        if not match.group().endswith(' in'):
            raise AssemblyError('global option remains after conversion')
    return result, {'mode': 'finite decide checks and instances only; defaults for structural proofs and direct terms' if ground_only else 'tactic proofs and instances only; defaults for direct data/alias terms' if proofs_only else 'all declaration and simple-command sites', 'global_options_removed': rows, 'declarations_wrapped': applied, 'direct_term_sites_using_default_options': omitted, 'input_bytes': len(source.encode()), 'output_bytes': len(result.encode()), 'byte_delta': len(result.encode())-len(source.encode())}


def token_values(source: str) -> list[str]:
    return [t.text for t in lex(source) if t.kind != 'space']


def inline_compact_aliases(source: str, *, require_stages: int | None = 22) -> tuple[str, dict]:
    """Inline only the six exact aliases emitted by packed/generate_bundles.py."""
    if any(t.kind == 'comment' for t in lex(source)):
        raise AssemblyError('alias conversion requires comment-free source')
    stages = {}
    for match in re.finditer(r'(?m)^theorem raw(\d+)_hints_valid\s*:\s*HintBundleValid\s+(\d+)\s+rawPatch\1\.target\.edges\s+raw\1Hints\s*:=', source):
        stages[int(match.group(1))] = int(match.group(2))
    if require_stages is not None and set(stages) != set(range(require_stages)):
        raise AssemblyError(f'expected CompactInputs stages 0..{require_stages-1}, found {sorted(stages)}')
    if not stages:
        raise AssemblyError('no supported CompactInputs stages found')
    all_declarations = scoped_declarations(source)
    by_atom = {}
    for declaration in all_declarations:
        by_atom.setdefault(declaration['name'].split('.')[-1], []).append(declaration)
    command_start = re.compile(r'(?m)^(?:set_option|@\[|private\b|protected\b|noncomputable\b|def\b|theorem\b|lemma\b|abbrev\b|structure\b|inductive\b|class\b|instance\b|namespace\b|section\b|end\b|open\b|variable\b|#)')
    mapping = {}
    removals = []
    removed_rows = []
    for i, n in sorted(stages.items()):
        specs = {
            f'raw{i}FastNeighbors': (f'abbrev raw{i}FastNeighbors : Fin {n} → Finset (Fin {n})', f'packedNeighbors raw{i}Hints.neighbors'),
            f'raw{i}FastOracle': (f'abbrev raw{i}FastOracle : Fin {n} → Fin {n} → Option (List (Fin {n}))', f'hintOracle (packedHop raw{i}Hints.hops)'),
            f'raw{i}CompactLengthOracle': (f'abbrev raw{i}CompactLengthOracle : Fin {n} → Fin {n} → Option ℕ', f'packedRanks raw{i}Hints.ranks'),
            f'raw{i}_fast_neighbors_valid': (f'theorem raw{i}_fast_neighbors_valid : neighborHintsValid (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastNeighbors', f'raw{i}_hints_valid.1'),
            f'raw{i}_fast_oracle_valid': (f'theorem raw{i}_fast_oracle_valid : OracleValid (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastOracle', f'bundle_oracle_valid raw{i}_hints_valid'),
            f'raw{i}_compact_length_summary': (f'theorem raw{i}_compact_length_summary : LengthSummaryValid raw{i}FastOracle raw{i}CompactLengthOracle', f'bundle_length_summary raw{i}_hints_valid'),
        }
        for atom, (expected_header, expected_body) in specs.items():
            declarations = by_atom.get(atom, [])
            if len(declarations) != 1 or declarations[0]['full_name'] != f'FullTurnCertificate.{atom}':
                raise AssemblyError(f'alias declaration {atom} is missing or ambiguous')
            start = declarations[0]['start']
            next_command = command_start.search(source, start+1)
            end = next_command.start() if next_command else len(source)
            block = source[start:end]
            if ':=' not in block:
                raise AssemblyError(f'alias declaration {atom} has no direct value')
            header, body = block.split(':=', 1)
            if token_values(header) != token_values(expected_header) or token_values(body) != token_values(expected_body):
                raise AssemblyError(f'alias declaration {atom} differs from the exact supported generated form')
            mapping[atom] = '(' + expected_body + ')'
            removals.append((start, end, ''))
            removed_rows.append({'declaration': atom, 'body': expected_body, 'removed_bytes': len(block.encode())})
    # Remove aliases before substitutions so proof bodies are neither duplicated
    # nor interpreted as references that survive the transformation.
    result = source
    for start, end, replacement in sorted(removals, reverse=True):
        result = result[:start] + replacement + result[end:]
    tokens = [t for t in lex(result) if t.kind != 'space']
    edits = []
    counts = {name: 0 for name in mapping}
    for index, token in enumerate(tokens):
        if token.kind != 'name' or token.text not in mapping:
            continue
        if index and tokens[index-1].text == '.':
            raise AssemblyError(f'qualified or projection occurrence of alias {token.text} on line {token.line}')
        # Every known consumer is an ordinary term occurrence.  Refuse an
        # apparent binder instead of accidentally renaming a local variable.
        if index and tokens[index-1].text in {'let', 'have', 'fun', 'intro', 'intros', 'rintro', 'rename_i', '∀', '∃'}:
            raise AssemblyError(f'possible local binder named {token.text} on line {token.line}')
        edits.append((token.start, token.end, mapping[token.text]))
        counts[token.text] += 1
    for start, end, replacement in reversed(edits):
        result = result[:start] + replacement + result[end:]
    if any(t.kind == 'name' and t.text in mapping for t in lex(result)):
        raise AssemblyError('alias atom remains after inlining')
    return result, {'aliases_removed': removed_rows, 'reference_replacements': counts, 'alias_mapping': mapping, 'stages': sorted(stages), 'input_bytes': len(source.encode()), 'output_bytes': len(result.encode()), 'bytes_saved': len(source.encode())-len(result.encode())}


def inline_rank_aliases(source: str, *, require_stages: int | None = 22) -> tuple[str, dict]:
    """Inline only the four exact aliases emitted by packed RankInputs stages."""
    if any(t.kind == 'comment' for t in lex(source)):
        raise AssemblyError('alias conversion requires comment-free source')
    stages = {}
    for match in re.finditer(r'(?m)^theorem raw(\d+)_ranks_valid\s*:\s*RankBundleValid\s+(\d+)\s+rawPatch\1\.target\.edges\s+raw\1Ranks\s*:=', source):
        stages[int(match.group(1))] = int(match.group(2))
    if require_stages is not None and set(stages) != set(range(require_stages)):
        raise AssemblyError(f'expected RankInputs stages 0..{require_stages-1}, found {sorted(stages)}')
    if not stages:
        raise AssemblyError('no supported RankInputs stages found')
    declarations = scoped_declarations(source)
    by_atom = {}
    for declaration in declarations:
        by_atom.setdefault(declaration['name'].split('.')[-1], []).append(declaration)
    command_start = re.compile(r'(?m)^(?:set_option|@\[|private\b|protected\b|noncomputable\b|def\b|theorem\b|lemma\b|abbrev\b|structure\b|inductive\b|class\b|instance\b|namespace\b|section\b|end\b|open\b|variable\b|#)')
    mapping = {}
    removals = []
    rows = []
    for i, n in sorted(stages.items()):
        specs = {
            f'raw{i}FastOracle': (f'abbrev raw{i}FastOracle : Fin {n} → Fin {n} → Option (List (Fin {n}))', f'rankBundleOracle raw{i}Ranks'),
            f'raw{i}CompactLengthOracle': (f'abbrev raw{i}CompactLengthOracle : Fin {n} → Fin {n} → Option ℕ', f'packedRanks raw{i}Ranks.ranks'),
            f'raw{i}_fast_oracle_valid': (f'theorem raw{i}_fast_oracle_valid : OracleValid (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastOracle', f'rankBundle_oracle_valid raw{i}_ranks_valid'),
            f'raw{i}_compact_length_summary': (f'theorem raw{i}_compact_length_summary : LengthSummaryValid raw{i}FastOracle raw{i}CompactLengthOracle', f'rankBundle_length_summary raw{i}_ranks_valid'),
        }
        for atom, (expected_header, expected_body) in specs.items():
            found = by_atom.get(atom, [])
            if len(found) != 1 or found[0]['full_name'] != f'FullTurnCertificate.{atom}':
                raise AssemblyError(f'alias declaration {atom} is missing or ambiguous')
            start = found[0]['start']
            next_command = command_start.search(source, start + 1)
            end = next_command.start() if next_command else len(source)
            block = source[start:end]
            if ':=' not in block:
                raise AssemblyError(f'alias declaration {atom} has no direct value')
            header, body = block.split(':=', 1)
            if token_values(header) != token_values(expected_header) or token_values(body) != token_values(expected_body):
                raise AssemblyError(f'alias declaration {atom} differs from the exact supported generated form')
            mapping[atom] = '(' + expected_body + ')'
            removals.append((start, end, ''))
            rows.append({'declaration': atom, 'body': expected_body, 'removed_bytes': len(block.encode())})
    result = source
    for start, end, replacement in sorted(removals, reverse=True):
        result = result[:start] + replacement + result[end:]
    tokens = [t for t in lex(result) if t.kind != 'space']
    edits = []
    counts = {name: 0 for name in mapping}
    for index, token in enumerate(tokens):
        if token.kind != 'name' or token.text not in mapping:
            continue
        if index and tokens[index-1].text == '.':
            raise AssemblyError(f'qualified or projection occurrence of alias {token.text} on line {token.line}')
        if index and tokens[index-1].text in {'let', 'have', 'fun', 'intro', 'intros', 'rintro', 'rename_i', '∀', '∃'}:
            raise AssemblyError(f'possible local binder named {token.text} on line {token.line}')
        edits.append((token.start, token.end, mapping[token.text]))
        counts[token.text] += 1
    for start, end, replacement in reversed(edits):
        result = result[:start] + replacement + result[end:]
    if any(t.kind == 'name' and t.text in mapping for t in lex(result)):
        raise AssemblyError('alias atom remains after inlining')
    return result, {'aliases_removed': rows, 'reference_replacements': counts, 'alias_mapping': mapping, 'stages': sorted(stages), 'input_bytes': len(source.encode()), 'output_bytes': len(result.encode()), 'bytes_saved': len(source.encode())-len(result.encode())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--inline-compact-aliases', action='store_true')
    parser.add_argument('--inline-rank-aliases', action='store_true')
    parser.add_argument('--scope-global-options', action='store_true')
    parser.add_argument('--scope-proof-options', action='store_true')
    parser.add_argument('--allow-partial-stages', action='store_true')
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    try:
        source = args.input.read_text()
        result = source
        steps = []
        if args.inline_compact_aliases:
            result, receipt = inline_compact_aliases(result, require_stages=None if args.allow_partial_stages else 22)
            steps.append({'step': 'inline exact CompactInputs aliases', **receipt})
        if args.inline_rank_aliases:
            result, receipt = inline_rank_aliases(result, require_stages=None if args.allow_partial_stages else 22)
            steps.append({'step': 'inline exact RankInputs aliases', **receipt})
        if args.scope_global_options or args.scope_proof_options:
            result, receipt = scope_global_options(result, proofs_only=args.scope_proof_options)
            steps.append({'step': 'scope global numeric options to each declaration', **receipt})
        if not steps:
            raise AssemblyError('no source transformation requested')
        receipt = {'status': 'transformed source candidate; fresh strict kernel check required', 'input_bytes': len(source.encode()), 'input_sha256': sha(source.encode()), 'output_bytes': len(result.encode()), 'output_sha256': sha(result.encode()), 'headroom_bytes': 524288-len(result.encode()), 'steps': steps}
        args.output.write_text(result)
        (args.receipt or args.output.with_suffix('.transforms.json')).write_text(json.dumps(receipt, indent=2)+'\n')
        print(json.dumps({k: receipt[k] for k in ['status', 'input_bytes', 'output_bytes', 'output_sha256', 'headroom_bytes']}))
    except (OSError, UnicodeError, AssemblyError) as error:
        print(f'source-transform error: {error}', file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
