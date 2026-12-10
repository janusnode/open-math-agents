import C3OracleData02
namespace C3Meta02
open SimpleGraph OddContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good32 : RowGood 32 := by decide
#print axioms row_good32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good33 : RowGood 33 := by decide
#print axioms row_good33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good34 : RowGood 34 := by decide
#print axioms row_good34
end C3Meta02
