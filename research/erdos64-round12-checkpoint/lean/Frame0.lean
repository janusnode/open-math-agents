import Frame0Part0
import Frame0Part1
import Frame0Part2
import Frame0Part3
import Frame0Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done0 : Done false seed0 := by
  refine ⟨128,33425863907416085004445353473,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab0X0,val0X0.down⟩
  · exact ⟨tab0X1,val0X1.down⟩
  · exact ⟨tab0X2,val0X2.down⟩
  · exact ⟨tab0X3,val0X3.down⟩
  · exact ⟨tab0X4,val0X4.down⟩
  · exact ⟨tab0X5,val0X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab0X7,val0X7.down⟩
  · exact ⟨tab0X8,val0X8.down⟩
  · exact ⟨tab0X9,val0X9.down⟩
  · exact ⟨tab0X10,val0X10.down⟩
  · exact ⟨tab0X11,val0X11.down⟩
  · exact ⟨tab0X12,val0X12.down⟩
  · exact ⟨tab0X13,val0X13.down⟩
  · exact ⟨tab0X14,val0X14.down⟩
  · exact ⟨tab0X15,val0X15.down⟩
  · exact ⟨tab0X16,val0X16.down⟩
  · exact ⟨tab0X17,val0X17.down⟩
  · exact ⟨tab0X18,val0X18.down⟩
  · exact ⟨tab0X19,val0X19.down⟩
  · exact ⟨tab0X20,val0X20.down⟩
  · exact ⟨tab0X21,val0X21.down⟩
  · exact ⟨tab0X22,val0X22.down⟩
end Twenty.Framed.Check
