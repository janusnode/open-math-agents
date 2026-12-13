import TwentyTwoBase
/-!
# A dichotomy for cyclic binary words of length 22

If no two equal middle pairs have distinct bits on both sides, and
an eight-letter block always determines its successor, then the word
is constant or alternating. We forbid the prefix 001 by a binary tree
of depth 19 checked in the Lean kernel. Every internal node asks about
the next bit and verifies both branches. The two kinds of leaves
exhibit indices violating one of the hypotheses. The search code
selecting the branches and indices is outside the trusted proof.
-/
open Fin.NatCast
namespace TwentyTwo.Word
abbrev W := Fin 22 → Bool
structure Regular (w : W) : Prop where
  mid : ∀ i j : Fin 22, w (i+1)=w (j+1) → w (i+2)=w (j+2) →
    w i=w j ∨ w (i+3)=w (j+3)
  long : ∀ i j : Fin 22, (∀ k : ℕ, k < 8 → w (i+↑k)=w (j+↑k)) →
    w (i+8)=w (j+8)

def Fits (s : List Bool) (w : W) : Prop := ∀ i : ℕ, i < s.length → s[i]?.getD false=w ↑i

lemma Fits.extend {s : List Bool} {w : W} (h : Fits s w) :
    Fits (s ++ [w ↑s.length]) w := by
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases e : i=s.length
  · subst i
    simp
  rw [List.getElem?_append_left (by omega : i < s.length)]
  exact h i (by omega)

def readBit (s : List Bool) (i : ℕ) := s[i%22]?.getD false
def avail (s : List Bool) (i : ℕ) := decide (i < s.length ∨ 22 ≤ s.length)

lemma Fits.get {s : List Bool} {w : W} (h : Fits s w) {n i : ℕ}
    (hn : avail s n) (hi : i ≤ n) : readBit s i=w ↑i := by
  have hv := of_decide_eq_true hn
  have hl : i%22 < s.length := by omega
  have he : (↑(i%22) : Fin 22) = ↑i := by
    apply Fin.ext
    simp [Fin.val_natCast]
  exact (h _ hl).trans (congrArg w he)

def conflict (s : List Bool) (i j : ℕ) (b : Bool) : Bool :=
  if b then
    avail s (i+8) && avail s (j+8) &&
    (List.range 8).all (fun k => readBit s (i+k) == readBit s (j+k)) &&
    !(readBit s (i+8) == readBit s (j+8))
  else
    avail s (i+3) && avail s (j+3) &&
    (readBit s (i+1) == readBit s (j+1)) && (readBit s (i+2) == readBit s (j+2)) &&
    !(readBit s i == readBit s j) && !(readBit s (i+3) == readBit s (j+3))

theorem Regular.safe {w : W} {s : List Bool} (hw : Regular w) (h : Fits s w)
    (i j : ℕ) (b : Bool) (hc : conflict s i j b) : False := by
  cases b <;> simp only [conflict,Bool.false_eq_true,if_false,if_true,Bool.and_eq_true,
    beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,List.all_eq_true,List.mem_range] at hc
  · obtain ⟨⟨⟨⟨⟨u,v⟩,e⟩,f⟩,l⟩,r⟩ := hc
    rw [h.get u (by omega),h.get v (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_one] at e
    rw [h.get u (by omega),h.get v (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at f
    rw [h.get u (by omega),h.get v (by omega)] at l
    rw [h.get u (by omega),h.get v (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at r
    exact r ((hw.mid _ _ e f).resolve_left l)
  · obtain ⟨⟨⟨u,v⟩,e⟩,r⟩ := hc
    rw [h.get u (by omega),h.get v (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at r
    apply r
    apply hw.long
    intro k hk
    specialize e k hk
    rwa [h.get u (by omega),h.get v (by omega),Nat.cast_add,Nat.cast_add] at e

def test : ℕ → List Bool → ℕ → Bool
  | 0, _, _ => false
  | n+1, s, q =>
    if q % 4 = 1 then
      let z := 2^((q/4)%65536)
      test n (s++[false]) ((q/262144)%z) && test n (s++[true]) ((q/262144)/z)
    else conflict s (q/4/22) (q/4%22) (q%4==2)

theorem Regular.fails {w : W} {s : List Bool} {n q : ℕ} (hw : Regular w) (h : Fits s w)
    (ht : test n s q) : False := by
  induction n generalizing s q with
  | zero => simp [test] at ht
  | succ n ih =>
    rw [test] at ht
    split at ht
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ht
      have h' := h.extend
      cases e : w ↑s.length
      · rw [e] at h'
        exact ih h' l
      · rw [e] at h'
        exact ih h' r
    · exact hw.safe h _ _ _ ht

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem no001 {w : W} (hw : Regular w) (e0 : w 0=false) (e1 : w 1=false)
    (e2 : w 2=true) : False := by
  have h : Fits [false,false,true] w := by
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  exact hw.fails (n:=20) (q:=0x525000043380010cc00043280010c800043180010c400043080010c000043f0001df0000ef40007780003bb0001dd0000ee40007700003bb2e80012f8a200029c6d2dea34800076740012801ebe000332e000940229c00019910004a01aec8000cc47f00014ca50c000b78a66d000148011b00001da80019006e740006662b40005b4b56d5000096f2000a40105005d6800012cb0d4000290027403a101b76600012e81a2691a66a1aa6b1ae6c1b600052004c8021200bc803d2012c80592019c80752020c819020876e00015f9720005311fc00053e9967ce680016c4000771c0012802e34000097d0003a01568061340003319150002dc152d92aa4b800148012a0080d100025ef0004a01248056b34000979c8f000290026404dd02596480012c59184691c4792048924499284a92c4c80014801320084802f200f4804b201648067201d4808320244809f202b4820aa115ce00023c3a00012fcb90002988fe000298da42995800094008980000ed2400148039ba00033315a0002dcf9cd0002d88000ec30004200b6d400014cb0a00004a004c80732033ed0000cc6454000b6658e96ac00029f50004a007e802d3c00033e8001d00a6694000a79c9a0004a004a80982065ef0001596e8bf6532b00012801133600097680021006f40221930004b940010806aa01dcea46454000b74c997853b9a0005bea000940105005b68651000250026402b900ca78262b40005bac4fb9a0005b882a000128013200bc803d3d9a57c560002500236ee000a4016d007565850000250026405c1018a79c9a0004a004a816a205dcd1128000940095043c41f25c4f97200053dc8c8a80016fb296fe49554000940095004063a000a68651000250026402c100cb78265f891b9a0005bea000940109005d7580021f4000e8055a018af39340009400950210408add088fe00029f44c568000b7f1b7734000b710540002500264017d007a7b38be2b000128011b0c0010802ba00e2cb0a00004a004c80b62030eee76ba3cde9feaa0004a0048801f38a0009401d1008e6fc00128062201bce813000094009502e440bf98b24800128012a0b4e82e0b188e4824928964c269389e5028948a6542b8001280122007e802d200ea8048201568063201c2807e2022e80992029a80b42030680cf21f008c45310c41461c4091cd0002de20008400f9da0008401c5d200084028dca000840355c200084041dd4b34f37be39a0005b3a000940101005a66000640229e8814d7db0c000a4009500417c40012803ab2c2f8000a4009d00c8405f1e0e2048e680016e4000c801e3e9eec40002900256e260800148013a00f0806fbd9777c734000b74a000a40105005d6865f800148013a016080dcbfc5e0001480132041681d8b725d1765e17a5f17e601826118a00052004c8021200bc803d2012c80592019c80752020c8091209fe8318399259ee881239a0005bea0009400fd990004a00e6fa00074029900bd7838f17a4153000052004cc7c0014802e200eeca8002500aa7f890000290026403f101e37630e2af49f4c000148012b0c0010802ca00e2f64dbe39a0005b92000940101005b68649800148013a015c80a4bc91b784852d4b80014801320084d240014803c20128c54910002900274039d025a7408e00029002640ab104b962c8c2348e23c902449224c9425496264000a40099004240179007a4025900b24033900ea404190122404f9015a418fd0c987139259a7912a6d80004a004ad2c0014802d34700052011cf44091cd0002d9d0004a007ec10004200e4cb0cc0004a004c8062202f8f07103d52dac00094008d003e664001280393e8001d00a37f8c80004a004a807a20534ec612aec893ed80004a0048c30004200aee180025008c4029de4000e806c3a062000250025404a503ed7428c3881239a0005bd1000520080fa476c0002500236e269000250026401d500e07b21be39a0005bc40010801fa00b2d0cce0004a004c8055a036af27ef091cd0002dc90004a007eed0004200e6804631532800128013201bc815ebb97ee8c57a65b60001280123e600094016500747b400128054a0188f398c000940095011540ff1a230000128012a089a8431b74bc5f30184c46332194cc67341a4d46d000250024400fd005a401d50090402ad00c64038500fc4045d01324053501684060d0a1245b4dd66a00025d20004ba000097380012e600025ca0004b9000097180012e200025c20004b8000096f80012de00025ba0004bb3097200053f24d19369ceafc000840089003c7680021ef0004a011880533940010f39b8001080122022280953d8c87f00014c46b7d33e734000b7d40012e380025005e401e5f4000e80562018cf9339430002d94e28020000128012b0c0010802ca00e6fc2eefe625f8001080122007ed240014803ba0124c54e4000840095018640685d03600021002440b99030162ccc00084009104aa4130da724b34f227da00001280123e6000940161ef0004a0116f58002500be7d1c4091cd0002d9d0004a007ec10004200e4fd2251a0000128012300734000b7107c00042004a802f2015ad0cec00084009500ff4066dfe38000210024407b102d47c187132fe4b4000025002371c0012802ca00e8fa000740295f679127d000009400918600084015dfc695b77e000420048802035a3c00021002540249011362a7200042004a80b2a0468e81b0001080122050a82c1bd8a397b3c868039a0005bc400108020a00b6e180025008e738002100c340371f269fbf192a9bf000210024400fdda0008401d1008d7e1497f29e800004a004addc0014802e200f0cb0e800084009500ca40605e7370002100244074902d8688d0000840091032942355ad2b0000a6ac000a6a8000a6a4000a6a0000a69c000a698000a694000a690000a68c000a688000a7c531fc00053111d4c7fb9a0005b79000520084802e3de00096587400042004a8065201c8dd9ad29eac220000128012b8e00094016d00756f8e2a0800004a0046c30004350003200de8045b15390002100254058d017f740d800084009102e340bf1828c3881239a0005b79000520080dd40014803ab7e4493a0000128012b84734000b7107c00042004a802f2015cd0cec000840095010140681bd3c89234000025002571c0012802cb8048e680016f100042007cd68f00008400950091404518a9c800108012a02ce8198b766986c024734000b69a000a40101f10004a00ee804937c40c97d7e000420044801ebb40010803832c3a0002100254030d017f79cdc00084009101d1414b1d58ddb4a0b7a3b9a0005b900032007a802bb30003201128051ba00054034d00ed780011011c419c9e8640004200468582a2806de60626466686a6c6e70727476787a7c41000250023400f50057401c5008b4029500bf4036500f340435012740505015b405d5018f406a51c284cc8d) h (by decide +kernel)

end TwentyTwo.Word
#print axioms TwentyTwo.Word.no001
