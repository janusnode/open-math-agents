import C3OracleData09
namespace C3Meta09
open SimpleGraph OddContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good40 : RowGood 40 := by decide
#print axioms row_good40
end C3Meta09
