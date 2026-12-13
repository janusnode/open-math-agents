import Frame126Part0
import Frame126Part1
import Frame126Part2
import Frame126Part3
import Frame126Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done126 : Done true seed126 := by
  refine ⟨128,33425864387032556863750211099,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab126X0,val126X0.down⟩
  · exact ⟨tab126X1,val126X1.down⟩
  · exact ⟨tab126X2,val126X2.down⟩
  · exact ⟨tab126X3,val126X3.down⟩
  · exact ⟨tab126X4,val126X4.down⟩
  · exact ⟨tab126X5,val126X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab126X7,val126X7.down⟩
  · exact ⟨tab126X8,val126X8.down⟩
  · exact ⟨tab126X9,val126X9.down⟩
  · exact ⟨tab126X10,val126X10.down⟩
  · exact ⟨tab126X11,val126X11.down⟩
  · exact ⟨tab126X12,val126X12.down⟩
  · exact ⟨tab126X13,val126X13.down⟩
  · exact ⟨tab126X14,val126X14.down⟩
  · exact ⟨tab126X15,val126X15.down⟩
  · exact ⟨tab126X16,val126X16.down⟩
  · exact ⟨tab126X17,val126X17.down⟩
  · exact ⟨tab126X18,val126X18.down⟩
  · exact ⟨tab126X19,val126X19.down⟩
  · exact ⟨tab126X20,val126X20.down⟩
  · exact ⟨tab126X21,val126X21.down⟩
  · exact ⟨tab126X22,val126X22.down⟩
end Twenty.Framed.Check
