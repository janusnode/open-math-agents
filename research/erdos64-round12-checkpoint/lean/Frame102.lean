import Frame102Part0
import Frame102Part1
import Frame102Part2
import Frame102Part3
import Frame102Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done102 : Done false seed102 := by
  refine ⟨128,33425863907416085004445353473,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab102X0,val102X0.down⟩
  · exact ⟨tab102X1,val102X1.down⟩
  · exact ⟨tab102X2,val102X2.down⟩
  · exact ⟨tab102X3,val102X3.down⟩
  · exact ⟨tab102X4,val102X4.down⟩
  · exact ⟨tab102X5,val102X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab102X7,val102X7.down⟩
  · exact ⟨tab102X8,val102X8.down⟩
  · exact ⟨tab102X9,val102X9.down⟩
  · exact ⟨tab102X10,val102X10.down⟩
  · exact ⟨tab102X11,val102X11.down⟩
  · exact ⟨tab102X12,val102X12.down⟩
  · exact ⟨tab102X13,val102X13.down⟩
  · exact ⟨tab102X14,val102X14.down⟩
  · exact ⟨tab102X15,val102X15.down⟩
  · exact ⟨tab102X16,val102X16.down⟩
  · exact ⟨tab102X17,val102X17.down⟩
  · exact ⟨tab102X18,val102X18.down⟩
  · exact ⟨tab102X19,val102X19.down⟩
  · exact ⟨tab102X20,val102X20.down⟩
  · exact ⟨tab102X21,val102X21.down⟩
  · exact ⟨tab102X22,val102X22.down⟩
end Twenty.Framed.Check
