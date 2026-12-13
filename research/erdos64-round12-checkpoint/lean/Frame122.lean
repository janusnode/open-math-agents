import Frame122Part0
import Frame122Part1
import Frame122Part2
import Frame122Part3
import Frame122Part4
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
theorem done122 : Done false seed122 := by
  refine ⟨128,24798988736390224815545453089,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  fin_cases j
  · exact ⟨tab122X0,val122X0.down⟩
  · exact ⟨tab122X1,val122X1.down⟩
  · exact ⟨tab122X2,val122X2.down⟩
  · exact ⟨tab122X3,val122X3.down⟩
  · exact ⟨tab122X4,val122X4.down⟩
  · exact ⟨tab122X5,val122X5.down⟩
  · exact (hj rfl).elim
  · exact ⟨tab122X7,val122X7.down⟩
  · exact ⟨tab122X8,val122X8.down⟩
  · exact ⟨tab122X9,val122X9.down⟩
  · exact ⟨tab122X10,val122X10.down⟩
  · exact ⟨tab122X11,val122X11.down⟩
  · exact ⟨tab122X12,val122X12.down⟩
  · exact ⟨tab122X13,val122X13.down⟩
  · exact ⟨tab122X14,val122X14.down⟩
  · exact ⟨tab122X15,val122X15.down⟩
  · exact ⟨tab122X16,val122X16.down⟩
  · exact ⟨tab122X17,val122X17.down⟩
  · exact ⟨tab122X18,val122X18.down⟩
  · exact ⟨tab122X19,val122X19.down⟩
  · exact ⟨tab122X20,val122X20.down⟩
  · exact ⟨tab122X21,val122X21.down⟩
  · exact ⟨tab122X22,val122X22.down⟩
end Twenty.Framed.Check
