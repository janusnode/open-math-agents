import DialStar
/-!
# Symmetries of rotation systems

A dart is an edge with a chosen direction. The two possible turns are
inverses of one another. Changing the convention interchanges all signs,
and reversing a circuit also interchanges them. This allows the search
to start at a least nonperiodic sign word.
-/
open SimpleGraph
namespace TwentyTwo.Dial.Turn
variable {V F : Type} {G : SimpleGraph V} {π : F → V} {R T : Op F} {H : Phase → Op F}
  {x y z : Text} {u : Word}

lemma invert (R : Op F) (a : Bool) : turn R⁻¹ a = turn R (!a) := by
  cases a <;> simp [turn]

theorem FrameInv (S : Frame G .dart π R T H) : Frame G .dart π R⁻¹ T H := by
  refine ⟨⟨?_,S.cross,S.unit,S.mult,S.move,?_⟩,fun x => S.fixed_turn x true,
    S.const,S.adj,?_,?_,?_⟩
  · have h := congrArg Inv.inv S.cube
    simpa [mul_assoc] using h
  · intro h s
    simpa only [invert,show bit .dart h=false by rfl,Bool.xor_false] using S.roll h (!s)
  · intro x s
    rw [invert]
    exact S.diff _ _
  · intro x y e
    obtain ⟨h,k,p|⟨s,p⟩⟩ := S.phase x y e
    · exact ⟨h,k,.inl p⟩
    exact ⟨h,k,.inr ⟨!s,by rw [invert,Bool.not_not];exact p⟩⟩
  · intro x y
    obtain ⟨g,h,r,t,q⟩ := S.trans x y
    refine ⟨g,h,fun a => ?_,t,q⟩
    have z := r (a ⬝ᵣ R⁻¹)
    rw [← act_mul,inv_mul_cancel,act_one] at z
    rw [z,← act_mul,mul_inv_cancel,act_one]

lemma draw_inv (R T : Op F) (x : Text) :
    draw R⁻¹ T (x.map Bool.not) = draw R T x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.map_cons,draw,invert,Bool.not_not,ih,draw]

lemma maskD (x : Text) : mask .dart zero x=⟨x,zero⟩ := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [mask,show swap .dart zero=zero by rfl,ih]
    simp [bit]

lemma reverseD (x : Text) : turnback .dart zero x = ⟨x.map Bool.not,zero⟩ := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [turnback,show alt .dart zero=zero by rfl,ih]
    simp [bit]

abbrev Signed (x : Text) : Word := ⟨x,zero⟩
abbrev Relation (A : Arena .dart u) (x : Text) := Closed A.R A.T A.H (Signed x)

variable {A : Arena .dart u}
lemma Relation.rotated (c : Relation A x) (i : ℕ) : Relation A (x.rotate i) := by
  have h := A.S.rot_ok c (i%x.length)
  simp only [rot,maskD] at h
  rwa [List.rotate_eq_drop_append_take_mod]

lemma Relation.reversed (c : Relation A x) : Relation A (x.reverse.map Bool.not) := by
  have h := A.S.reflect_ok c
  simpa only [reflect,Signed,reverseD,show twist .dart=zero by rfl,comb_zero] using h

def Fresh (x : Text) : Prop :=
  x.length=22 ∧ x.rotate 2≠x ∧ Nonempty (Arena .dart (Signed x))

lemma Fresh.flip (p : Fresh x) : Fresh (x.map Bool.not) := by
  obtain ⟨n,e,⟨a⟩⟩ := p
  refine ⟨by simp [n],?_,⟨⟨a.V,a.F,a.G,a.π,a.R⁻¹,a.T,a.H,a.x,FrameInv a.S,
    a.hg,a.odd,a.no32,a.no64,a.no128,?_⟩⟩⟩
  · intro h
    apply e
    rw [← List.map_rotate] at h
    simpa [List.map_map,Function.comp_def] using congrArg (List.map Bool.not) h
  change draw a.R⁻¹ a.T (x.map Bool.not) * a.H zero = 1
  rw [draw_inv]
  exact a.start

lemma Fresh.turn (p : Fresh x) (i : ℕ) : Fresh (x.rotate i) := by
  obtain ⟨n,e,⟨a⟩⟩ := p
  refine ⟨by simp [n],?_,⟨{a with start:=Relation.rotated (A:=a) a.start i}⟩⟩
  rw [List.rotate_rotate,add_comm,← List.rotate_rotate,Ne,List.rotate_eq_rotate]
  exact e

lemma Fresh.reverse (p : Fresh x) : Fresh x.reverse := by
  obtain ⟨n,e,⟨a⟩⟩ := p.flip
  refine ⟨by simpa using p.1,?_,?_⟩
  · intro h
    apply p.2.1
    rw [List.rotate_reverse,p.1] at h
    have r : x.rotate 20=x := List.reverse_injective h
    have q := congrArg (fun t : Text => t.rotate 2) r
    simp only [List.rotate_rotate,show 20+2=x.length from p.1.symm,List.rotate_length] at q
    exact q.symm
  have k := Relation.reversed (A:=a) a.start
  have l : ((x.map Bool.not).reverse.map Bool.not)=x.reverse := by
    simp [← List.map_reverse,List.map_map,Function.comp_def]
  rw [l] at k
  exact ⟨{a with start:=k}⟩
end TwentyTwo.Dial.Turn
