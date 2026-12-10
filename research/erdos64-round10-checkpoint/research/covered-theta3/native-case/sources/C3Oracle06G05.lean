import C3OracleData06
namespace C3Meta06
open SimpleGraph OddContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good40 : RowGood 40 := by decide
#print axioms row_good40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good41 : RowGood 41 := by decide
#print axioms row_good41
end C3Meta06
