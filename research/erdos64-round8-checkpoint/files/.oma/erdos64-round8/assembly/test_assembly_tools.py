#!/usr/bin/env python3
"""Focused fidelity and fail-closed checks for the source assembly tooling."""

from pathlib import Path
import tempfile
import unittest

from flat_assemble import AssemblyError, assemble, clean_part, lex, private_names, scoped_declarations, uncomment
from shorten_identifiers import shorten
from source_transforms import inline_compact_aliases, scope_global_options


HERE = Path(__file__).resolve().parent


class AssemblyTests(unittest.TestCase):
    def test_nested_comments_literals_and_names(self):
        source = 'def «/-» := 2 /- outer /- nested -/ end -/\ndef text := "-- /- \\\"" -- tail\ndef c := \'-\'\ndef x\' := 4\n'
        result = uncomment(source)
        self.assertIn('«/-»', result)
        self.assertIn('"-- /- \\\""', result)
        self.assertNotIn('nested', result)
        self.assertIn("def x' := 4", result)
        self.assertEqual(source.count('\n'), result.count('\n'))

    def test_unterminated_and_unsupported_literal_syntax(self):
        for source in ['/-', '"bad', 'def x := r#"raw"#', 'def x := s!"interpolated"']:
            with self.assertRaises(AssemblyError):
                lex(source)

    def test_private_names_track_namespace_and_attributes(self):
        source = 'namespace A\n@[simp] private theorem forward_length : True := trivial\nend A\nnamespace B\nprivate theorem forward_length : True := trivial\nend B\n'
        self.assertEqual(private_names(source), ['A.forward_length', 'B.forward_length'])

    def test_import_order_is_not_guessed(self):
        with self.assertRaises(AssemblyError):
            clean_part('import Later\ndef x := 1\n', {'Earlier', 'Later'}, {'Mathlib'}, set(), True)

    def test_private_collision_refuses_by_default_and_renames_on_request(self):
        with tempfile.TemporaryDirectory(dir=HERE / 'checks') as temp:
            parts = []
            for module in ['A', 'B']:
                path = Path(temp) / (module + '.lean')
                path.write_text('import Mathlib\nnamespace Scope\nprivate theorem helper : True := trivial\ntheorem use' + module + ' : True := helper\nend Scope\n')
                parts.append({'module': module, 'path': str(path)})
            with self.assertRaises(AssemblyError):
                assemble(parts, ['Mathlib'])
            result, receipt = assemble(parts, ['Mathlib'], fix_private=True)
            self.assertIn('private theorem r8p1_helper', result)
            self.assertIn(':= r8p1_helper', result)
            self.assertEqual(len(receipt['private_renamings']), 1)

    def test_global_options_keep_local_override_order(self):
        source = 'namespace A\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option maxHeartbeats 50 in\ntheorem t : True := trivial\ninstance : Inhabited Unit := ⟨()⟩\nend A\ntheorem outside : True := trivial\n'
        output, receipt = scope_global_options(source)
        self.assertIn('set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50 in\ntheorem t', output)
        self.assertIn('set_option maxRecDepth 100000 in\ninstance', output)
        self.assertTrue(output.endswith('end A\ntheorem outside : True := trivial\n'))
        self.assertEqual(len(receipt['global_options_removed']), 2)

    def test_long_name_shortening_avoids_imports_and_binders(self):
        source = 'namespace A\ndef thisIsAnExtremelyLongCustomName := 4\ndef thisIsAnotherVeryLongImportedName := 5\ndef thisIsALongNameWithLocalShadow := 6\ntheorem usesLongNames : thisIsAnExtremelyLongCustomName = 4 := rfl\ndef localShadow := fun thisIsALongNameWithLocalShadow => thisIsALongNameWithLocalShadow\nend A\n'
        output, receipt = shorten(source, {'thisIsAnotherVeryLongImportedName', 'r0'}, min_length=20)
        self.assertNotIn('thisIsAnExtremelyLongCustomName', output)
        self.assertIn('thisIsAnotherVeryLongImportedName', output)
        self.assertIn('thisIsALongNameWithLocalShadow', output)
        self.assertEqual(receipt['renamed_declarations'][0]['new_atom'], 'r1')
        self.assertEqual(len(source.encode()) - len(output.encode()), receipt['bytes_saved'])

    def test_compact_alias_inlining_requires_exact_generated_body(self):
        packed = HERE.parent / 'packed/CompactInputs0.lean'
        source = uncomment(packed.read_text())
        source = source[:source.index('#print')] + 'end FullTurnCertificate\n'
        source += 'namespace FullTurnCertificate\ndef consumer := raw0_fast_oracle_valid\nend FullTurnCertificate\n'
        output, receipt = inline_compact_aliases(source, require_stages=None)
        self.assertNotIn('raw0_fast_oracle_valid', output)
        self.assertIn('def consumer := (bundle_oracle_valid raw0_hints_valid)', output)
        self.assertEqual(len(receipt['aliases_removed']), 6)
        with self.assertRaises(AssemblyError):
            inline_compact_aliases(source.replace(':= raw0_hints_valid.1', ':= raw0_hints_valid.2'), require_stages=None)


if __name__ == '__main__':
    (HERE / 'checks').mkdir(exist_ok=True)
    unittest.main()
