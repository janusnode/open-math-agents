import Frame121Part0
import Frame121Part1
import Frame121Part2
import Frame121Part3
import Frame121Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done121 : Done false seed121 := by
  refine ⟨128,24760302519866746323247106561,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab121X0,val121X0.down⟩
  · exact ⟨tab121X1,val121X1.down⟩
  · exact ⟨tab121X2,val121X2.down⟩
  · exact ⟨tab121X3,val121X3.down⟩
  · exact ⟨tab121X4,val121X4.down⟩
  · exact ⟨tab121X5,val121X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab121X7,val121X7.down⟩
  · exact ⟨tab121X8,val121X8.down⟩
  · exact ⟨tab121X9,val121X9.down⟩
  · exact ⟨tab121X10,val121X10.down⟩
  · exact ⟨tab121X11,val121X11.down⟩
  · exact ⟨tab121X12,val121X12.down⟩
  · exact ⟨tab121X13,val121X13.down⟩
  · exact ⟨tab121X14,val121X14.down⟩
  · exact ⟨tab121X15,val121X15.down⟩
  · exact ⟨tab121X16,val121X16.down⟩
  · exact ⟨tab121X17,val121X17.down⟩
  · exact ⟨tab121X18,val121X18.down⟩
  · exact ⟨tab121X19,val121X19.down⟩
  · exact ⟨tab121X20,val121X20.down⟩
  · exact ⟨tab121X21,val121X21.down⟩
  · exact ⟨tab121X22,val121X22.down⟩
end Twenty.Framed.Check
