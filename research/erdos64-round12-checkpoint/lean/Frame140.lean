import Frame140Part0
import Frame140Part1
import Frame140Part2
import Frame140Part3
import Frame140Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done140 : Done true seed140 := by
  refine ⟨128,33464549533652760337292789249,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab140X0,val140X0.down⟩
  · exact ⟨tab140X1,val140X1.down⟩
  · exact ⟨tab140X2,val140X2.down⟩
  · exact ⟨tab140X3,val140X3.down⟩
  · exact ⟨tab140X4,val140X4.down⟩
  · exact ⟨tab140X5,val140X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab140X7,val140X7.down⟩
  · exact ⟨tab140X8,val140X8.down⟩
  · exact ⟨tab140X9,val140X9.down⟩
  · exact ⟨tab140X10,val140X10.down⟩
  · exact ⟨tab140X11,val140X11.down⟩
  · exact ⟨tab140X12,val140X12.down⟩
  · exact ⟨tab140X13,val140X13.down⟩
  · exact ⟨tab140X14,val140X14.down⟩
  · exact ⟨tab140X15,val140X15.down⟩
  · exact ⟨tab140X16,val140X16.down⟩
  · exact ⟨tab140X17,val140X17.down⟩
  · exact ⟨tab140X18,val140X18.down⟩
  · exact ⟨tab140X19,val140X19.down⟩
  · exact ⟨tab140X20,val140X20.down⟩
  · exact ⟨tab140X21,val140X21.down⟩
  · exact ⟨tab140X22,val140X22.down⟩
end Twenty.Framed.Check
