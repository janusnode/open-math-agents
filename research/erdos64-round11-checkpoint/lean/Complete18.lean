import Any18Dyadic
import G18Close

/- Last matching case for girth eighteen. By @janusnode.
Once the matching has coupled local actions, either every nonmatching
run has length two, or there is an M N M window. In the former case
the four-face perimeter construction gives 64. In the latter case we
can continue to a fresh opposite face at each window. The first return
cuts out a ring, with arbitrary closing overlap. -/

section
/-
# An induced ring of 18-cycle supports

Each octadecagon meets the next on the oriented edge 2–3 = 0–1.
The cycles take distinct exits at each endpoint. The earliest return
between nonconsecutive supports therefore cuts out an induced ring
with no hypothesis on the last intersection.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V}

structure Face (G : SimpleGraph V) where
  c : Ring V
  ok : Good G c

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 18) : A.c i ∈ A.car := ⟨i,rfl⟩

lemma rot_range (a : Ring V) (i : Fin 18) : Set.range (atIndex a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-i,by simp [atIndex]⟩

lemma flip_range (a : Ring V) : Set.range (flip a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by simp [flip]⟩

/-- The c2–c3 port becomes the next c0–c1 port, with a new exit at c3. -/
structure Next (A B : Face G) : Prop where
  h0 : A.c 2 = B.c 0
  h1 : A.c 3 = B.c 1
  h2 : A.c 4 ≠ B.c 2

  h17 : A.c 1 ≠ B.c 17


lemma Next.only {A B : Face G} (h : Next A B) (hg : Girth G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 2 ∨ x = A.c 3 := by
  have hcar : x ∈ Set.range (atIndex A.c 2) := by rw [rot_range];exact ha
  obtain ⟨i,rfl⟩ := hcar
  obtain ⟨j,hj⟩ := hb
  rcases (A.ok.atIndex 2).separate B.ok hg h.h0 h.h1 h.h2 h.h17 i j hj.symm with h|h
  · subst i; exact Or.inl rfl
  · subst i; exact Or.inr rfl

lemma Next.only' {A B : Face G} (h : Next A B) (hg : Girth G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = B.c 0 ∨ x = B.c 1 := by
  rw [← h.h0,← h.h1]
  exact h.only hg ha hb

/-- The final index is m+1. Its support meets the first one, and all
strictly shorter non-neighbor pairs are disjoint. -/
structure Chord (f : ℕ → Face G) (m : ℕ) : Prop where
  pos : 1 ≤ m
  follows : ∀ i, Next (f i) (f (i+1))
  meet : ∃ x, x ∈ (f 0).car ∧ x ∈ (f (m+1)).car
  disjoint : ∀ i j, i+2 ≤ j → j ≤ i+m → ∀ x, x ∈ (f i).car → x ∉ (f j).car

lemma chord_exists [Fintype V] (stream : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1))) : ∃ (f : ℕ → Face G) (m : ℕ), Chord f m := by
  obtain ⟨F,hF⟩ := stream
  let P (n : ℕ) := 2 ≤ n ∧ ∃ i x, x ∈ (F i).car ∧ x ∈ (F (i+n)).car
  have hp : ∃ n, P n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => (F (2*i)).c 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → (F (2*s)).c 0 = (F (2*t)).c 0 → ∃ n, P n := by
      intro s t h e
      refine ⟨2*t-2*s,by omega,2*s,_,(F _).mem 0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
      exact (F _).mem 0
    rcases hij.lt_or_gt with h|h
    · exact aux i j h he
    · exact aux j i h he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨fun j => F (i+j), Nat.find hp-1,by omega,fun j => hF (i+j),?_ ,?_⟩
  · refine ⟨x,hx,?_⟩
    rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · intro j k hj hk y hy hy'
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

end Eighteen.Any

end

section
/-
# Gluing half-open simple paths

Every route owns its initial vertex and omits its terminal vertex from its
support. A circular list of routes with disjoint supports therefore yields
a simple cycle, whether or not a junction traverses a matching edge.
-/
open SimpleGraph Function Finset
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V}

structure Route (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  pos : 1 ≤ n
  step : ∀ i, i < n → G.Adj (v i) (v (i+1))
  inj : ∀ i j, i < n → j < n → v i = v j → i = j

def Route.sees (P : Route G) (x : V) : Prop := ∃ i, i < P.n ∧ P.v i = x
def Route.last (P : Route G) := P.v P.n

lemma Route.first (P : Route G) : P.sees (P.v 0) := ⟨0,P.pos,rfl⟩

lemma two_routes (A B : Route G) (h : A.last = B.v 0)
    (apart : ∀ x, A.sees x → ¬ B.sees x) :
    ∃ P : Route G, P.n = A.n+B.n ∧ P.v 0 = A.v 0 ∧ P.v 1 = A.v 1 ∧
      P.last = B.last ∧ ∀ x, P.sees x ↔ A.sees x ∨ B.sees x := by
  let v := fun i => if i < A.n then A.v i else B.v (i-A.n)
  have ha (i : ℕ) (hi : i ≤ A.n) : v i = A.v i := by
    rcases hi.eq_or_lt with rfl|hlt
    · simp [v,← h,Route.last]
    · simp [v,hlt]
  have hb (i : ℕ) (hi : A.n ≤ i) : v i = B.v (i-A.n) :=
    if_neg (not_lt.mpr hi)
  have hA := A.pos
  have hB := B.pos
  have hs (i : ℕ) (hi : i < A.n+B.n) : G.Adj (v i) (v (i+1)) := by
    by_cases h' : i < A.n
    · rw [ha i h'.le,ha _ h']
      exact A.step i h'
    rw [hb i (by omega),hb _ (by omega),show i+1-A.n=i-A.n+1 by omega]
    exact B.step _ (by omega)
  have hmix (i j : ℕ) (hi : i < A.n) (hj : A.n ≤ j) (he : j < A.n+B.n) : v i ≠ v j := by
    rw [ha _ hi.le,hb _ hj]
    exact fun eq => apart (A.v i) ⟨i,hi,rfl⟩ ⟨j-A.n,by omega,eq.symm⟩
  have hinj (i j : ℕ) (hi : i < A.n+B.n) (hj : j < A.n+B.n) (he : v i = v j) : i = j := by
    by_cases h1 : i < A.n <;> by_cases h2 : j < A.n
    · rw [ha _ h1.le,ha _ h2.le] at he
      exact A.inj i j h1 h2 he
    · exact (hmix i j h1 (by omega) hj he).elim
    · exact (hmix j i h2 (by omega) hi he.symm).elim
    · rw [hb i (by omega),hb j (by omega)] at he
      have := B.inj _ _ (by omega) (by omega) he
      omega
  let P : Route G := ⟨A.n+B.n,v,by omega,hs,hinj⟩
  refine ⟨P,rfl,ha 0 (by omega),ha 1 hA,?_,?_⟩
  · change v (A.n+B.n) = B.v B.n
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · intro x
    change (∃ i, i < A.n+B.n ∧ v i = x) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases he : i < A.n
      · exact Or.inl ⟨i,he,(ha i he.le).symm⟩
      · exact Or.inr ⟨i-A.n,by omega,(hb i (by omega)).symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,ha i hi.le⟩
      · exact ⟨A.n+i,by omega,by rw [hb _ (by omega),Nat.add_sub_cancel_left]⟩

lemma join_routes (f : ℕ → Route G) (n : ℕ)
    (next : ∀ i, i < n → (f i).last = (f (i+1)).v 0)
    (apart : ∀ i j, i < j → j ≤ n → ∀ x, (f i).sees x → ¬ (f j).sees x) :
    ∃ P : Route G, P.n = ∑ i ∈ range (n+1), (f i).n ∧ P.v 0 = (f 0).v 0 ∧
      P.v 1 = (f 0).v 1 ∧ P.last = (f n).last ∧
      ∀ x, P.sees x ↔ ∃ i, i ≤ n ∧ (f i).sees x := by
  induction n with
  | zero => exact ⟨f 0,by simp,rfl,rfl,rfl,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨A,hn,h0,h1,he,hv⟩ := ih (fun i hi => next i (by omega))
      (fun i j hij hj => apart i j hij (by omega))
    have hd (x : V) (hx : A.sees x) : ¬ (f (n+1)).sees x := by
      obtain ⟨i,hi,hx⟩ := (hv x).mp hx
      exact apart i _ (by omega) le_rfl x hx
    obtain ⟨P,hP,hP0,hP1,hPe,hPv⟩ :=
      two_routes A (f (n+1)) (he.trans (next n (Nat.lt_succ_self n))) hd
    refine ⟨P,by rw [sum_range_succ,hP,hn],hP0.trans h0,hP1.trans h1,hPe,?_⟩
    intro x
    rw [hPv,hv]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl|hl
      · exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

lemma Route.wrap (P : Route G) (h : P.last = P.v 0) {n : ℕ} [NeZero n]
    (eq : P.n = n) (hn : 2 ≤ n) :
    ∃ c : Fin n → V, Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
      c 0 = P.v 0 ∧ c 1 = P.v 1 ∧ ∀ x, P.sees x → x ∈ Set.range c := by
  refine ⟨fun i => P.v i.val,?_,?_,rfl,?_,?_⟩
  · intro i j he
    exact Fin.ext (P.inj i.val j.val (by omega) (by omega) he)
  · intro i
    have hi := P.step i.val (by omega)
    change G.Adj (P.v i.val) (P.v (i+1).val)
    rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    by_cases hc : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt hc]
    · rw [show i.val+1 = n by omega,Nat.mod_self]
      rw [show i.val+1 = P.n by omega] at hi
      exact (show P.v P.n = P.v 0 from h) ▸ hi
  · exact congrArg P.v (show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn)
  · rintro x ⟨i,hi,rfl⟩
    exact ⟨⟨i,by omega⟩,rfl⟩

lemma Route.cycle (P : Route G) (h : P.last = P.v 0) (hn : 3 ≤ P.n) :
    cycleGraph P.n ⊑ G := by
  let : NeZero P.n := ⟨by omega⟩
  obtain ⟨c,hi,hs,_⟩ := P.wrap h rfl (by omega)
  exact makeCycle c hi hs

end Eighteen.Any

end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V} 

structure Tile (G : SimpleGraph V)  where
  face : Face G
  gap : Fin 8
  d : Fin 9
  e : Fin 9
  single : d=0 ∨ e=0
  valid : 2*gap.val + d.val + e.val ≤ 14

def Tile.width (A : Tile G) : Fin 9 := if A.d=0 then A.e else A.d

def Tile.entry (A : Tile G) (x : Bool) := A.face.c (if x then 0 else ↑(1+A.d.val : ℕ))
def Tile.exit (A : Tile G) (x : Bool) :=
  A.face.c ↑(2+A.d.val+A.gap.val+(if x then 1+A.e.val else 0) : ℕ)

def turnBit (p x : Bool) := if p then !x else x

structure Join (A B : Tile G) (p : Bool) : Prop where
  align : ∀ x, A.exit x = B.entry (turnBit p x)
  only : ∀ i : Fin 18, B.face.c i ∈ A.face.car → i.val ≤ 1+B.d.val

def basic (A : Face G) : Tile G := ⟨A,0,0,0,Or.inl rfl,by decide⟩

structure Circuit (G : SimpleGraph V)  (m : ℕ) where
  F : ℕ → Tile G
  w : Fin 9
  p : Bool
  q : Bool
  t : Bool
  pos : 1 ≤ m
  left : Join (F 0) (F 1) p
  right : Join (F m) (F (m+1)) q
  close : Join (F (m+1)) (F 0) t
  inner : ∀ i, 1 ≤ i → i < m → Join (F i) (F (i+1)) true
  gap : ∀ i, 1 ≤ i → i ≤ m → (F i).gap = 0 ∧ (F i).d=0 ∧ (F i).e=0
  first : (F 0).d=w ∧ (F 0).e=0
  last : (F (m+1)).d=0 ∧ (F (m+1)).e=w
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → j ≤ m+1 →
    ∀ x, x ∈ (F i).face.car → x ∉ (F j).face.car

lemma Tile.width_zero (A : Tile G) (h : A.e=0) : A.width=A.d := by
  unfold width
  split <;> simp_all

end Eighteen.Any

end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V}

def flipAt (c : Ring V) (k : Fin 18) : Ring V := fun i => c (k-i)

lemma flipAt_eq (c : Ring V) (k : Fin 18) : flipAt c k = flip (atIndex c k) := by
  funext i
  simp [flipAt,flip,atIndex,sub_eq_neg_add]

def orientAt (c : Ring V) (k : Fin 18) (r : Bool) : Ring V :=
  if r then flipAt c k else c

lemma orientAt_good {c : Ring V} (hc : Good G c) (k : Fin 18) (r : Bool) :
    Good G (orientAt c k r) := by
  cases r
  · exact hc
  · simpa [orientAt,flipAt_eq] using (hc.atIndex k).flip

lemma orientAt_car (c : Ring V) (k : Fin 18) (r : Bool) :
    Set.range (orientAt c k r) = Set.range c := by
  cases r
  · rfl
  · simpa [orientAt,flipAt_eq] using
      (flip_range _).trans (rot_range c k)


lemma chordless (hg : Girth G) (A : Face G) {i j : Fin 18} (h : G.Adj (A.c i) (A.c j)) :
    i+1=j ∨ j+1=i := by
  by_contra! hn
  have hj : j≠i := fun e => h.ne (congrArg _ e.symm)
  have hd : 0 < (j-i).val ∧ (j-i).val + 1 < 18 :=
    (by decide : ∀ i j : Fin 18, j≠i → j+1≠i → 0 < (j-i).val ∧ (j-i).val+1 < 18) i j hj hn.2
  let q := fun k : ℕ => if k=0 then A.c i else A.c j
  have hq : Path G q 1 := by
    constructor
    · intro k hk
      rw [show k=0 by omega]
      exact h
    · intro k hk
      omega
  have h0 : atIndex A.c i ↑(0:ℕ)=q 0 := by simp [atIndex,q]
  have h1 : atIndex A.c i ↑(1:ℕ)≠q 1 := by
    change A.c ((↑(1:ℕ):Fin 18)+i)≠A.c j
    rw [Nat.cast_one,add_comm]
    exact A.ok.inj.ne hn.1
  have he := Path.fork hg ((A.ok.atIndex i).path (j-i).val) hq h0 h1 hd.1 (by decide) hd.2
  exact he (by simp [atIndex,q])
def lengthIdx (w : Fin 9) : Fin 18 := ↑(1+w.val : ℕ)
def endIdx (w : Fin 9) (g : Fin 8) (x : Bool) : Fin 18 :=
  ↑(2+w.val+g.val+(if x then 1+(0:Fin 9).val else 0):ℕ)


set_option maxHeartbeats 2000000 in
private lemma findGap : ∀ (w : Fin 9) (i j : Fin 18),
    1+w.val < i.val → 1+w.val < j.val → i+1=j ∨ j+1=i →
    ∃ (r : Bool) (g : Fin 8), 2*g.val+w.val ≤ 14 ∧
      let a := orientAt id (lengthIdx w) r (endIdx w g false)
      let b := orientAt id (lengthIdx w) r (endIdx w g true)
      (a=i ∧ b=j ∨ a=j ∧ b=i) := by decide +kernel

lemma frame (hg : Girth G) (A : Face G) (w : Fin 9) {u v : V} (hu : u ∈ A.car)
    (hv : v ∈ A.car) (huv : G.Adj u v)
    (hout : ∀ i : Fin 18, i.val ≤ 1+w.val → A.c i ≠ u ∧ A.c i ≠ v) :
    ∃ L : Tile G, L.d=w ∧ L.e=0 ∧ L.face.car=A.car ∧
      (L.exit false=u ∧ L.exit true=v ∨ L.exit false=v ∧ L.exit true=u) ∧
      (L.entry false=A.c 0 ∧ L.entry true=A.c (lengthIdx w) ∨
       L.entry false=A.c (lengthIdx w) ∧ L.entry true=A.c 0) ∧
      ∀ i : Fin 18, L.face.c i ∈ Set.range (fun j : {j : Fin 18 // j.val ≤ 1+w.val} => A.c j) →
        i.val ≤ 1+L.d.val := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨r,g,hg,he⟩ := findGap w i j (lt_of_not_ge fun hi => (hout i hi).1 rfl)
    (lt_of_not_ge fun hj => (hout j hj).2 rfl) (chordless hg A huv)
  let B : Face G := ⟨_,orientAt_good A.ok (lengthIdx w) r⟩
  let L : Tile G := ⟨B,g,w,0,Or.inr rfl,by simpa⟩
  have h (j) : B.c j = A.c (orientAt id (lengthIdx w) r j) := by cases r <;> rfl
  refine ⟨L,rfl,rfl,orientAt_car _ _ _,?_,?_,?_⟩
  · change B.c (endIdx w g false) = _ ∧ B.c (endIdx w g true) = _ ∨
      B.c (endIdx w g false) = _ ∧ B.c (endIdx w g true) = _
    rw [h,h]
    rcases he with ⟨ea,eb⟩|⟨ea,eb⟩
    · exact Or.inl ⟨congrArg _ ea,congrArg _ eb⟩
    · exact Or.inr ⟨congrArg _ ea,congrArg _ eb⟩
  · change B.c (lengthIdx w) = _ ∧ B.c 0 = _ ∨ B.c (lengthIdx w) = _ ∧ B.c 0 = _
    rw [h,h]
    cases r <;> simp [orientAt,flipAt]
  · rintro j ⟨⟨k,hk⟩,he⟩
    change A.c k=B.c j at he
    rw [h] at he
    have he' := A.ok.inj he
    subst k
    exact (by decide : ∀ w r j, (orientAt id (lengthIdx w) r j).val ≤ 1+w.val →
      j.val ≤ 1+w.val) w r j hk

lemma reverse_left (A : Tile G) (he : A.e=0) :
    ∃ B : Tile G, B.d=0 ∧ B.e=A.d ∧ B.face.car=A.face.car ∧
    (∀ x, B.exit x=A.entry x) ∧ ∀ x, B.entry x=A.exit x := by
  let k := endIdx A.d A.gap true
  let C : Face G := ⟨_,orientAt_good A.face.ok k true⟩
  have h := A.valid
  let B : Tile G := ⟨C,A.gap,0,A.d,Or.inl rfl,by simp;omega⟩
  refine ⟨B,rfl,rfl,orientAt_car A.face.c k true,?_,?_⟩
  · intro x
    apply congrArg A.face.c
    exact (by decide : ∀ d g (x : Bool), endIdx d g true -
      ↑(2+(0:Fin 9).val+g.val+(if x then 1+d.val else 0) : ℕ) =
      (if x then 0 else lengthIdx d)) A.d A.gap x
  · intro x
    unfold Tile.exit
    rw [he]
    apply congrArg A.face.c
    exact (by decide : ∀ d g (x : Bool), endIdx d g true - (if x then 0 else lengthIdx 0) =
      endIdx d g x) A.d A.gap x

end Eighteen.Any

end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]


omit [Fintype V] [DecidableRel G.Adj] in
lemma first_entrance (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ i : Fin 18, A.c i ∈ B.car ∧ A.c (i-1) ∉ B.car := by
  by_contra! h
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hm
  have go (n : ℕ) : A.c (i-↑n) ∈ B.car := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub]
      exact h _ ih
  apply hne
  rintro _ ⟨j,rfl⟩
  simpa using go (i-j).val

lemma start_common (hd : ∀ x, G.degree x=3) (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ C D : Face G, C.car=A.car ∧ D.car=B.car ∧ C.c 0=D.c 0 ∧ C.c 1=D.c 1 ∧
      C.c 17≠D.c 17 := by
  obtain ⟨i,⟨j,hj⟩,hout⟩ := first_entrance A B hne hm
  let C : Face G := ⟨_, A.ok.atIndex i⟩
  let D : Face G := ⟨_, B.ok.atIndex j⟩
  have hC : C.car=A.car := rot_range _ _
  have hD : D.car=B.car := rot_range _ _
  have h0 : C.c 0 = D.c 0 := by simpa [C,D,atIndex] using hj.symm
  have ne (k : Fin 18) : C.c 17 ≠ D.c k := by
    intro he
    apply hout
    rw [← hD]
    exact ⟨k, by simpa [C,atIndex,show (17:Fin 18)= -1 by decide,sub_eq_neg_add] using he.symm⟩
  have adj : G.Adj (C.c 0) (D.c 1) := by rw [h0];exact D.ok.step 0
  have adj' : G.Adj (C.c 0) (D.c 17) := by rw [h0];exact (D.ok.step 17).symm
  rcases three hd adj adj' (C.ok.step 17).symm (C.ok.step 0)
      (D.ok.inj.ne (by decide)) (ne 1).symm (ne 17).symm with h1|h1|h1
  · exact ⟨C,D,hC,hD,h0,h1,ne 17⟩
  · exact ⟨C,⟨_,D.ok.flip⟩,hC,(flip_range _).trans hD,h0,h1,ne 1⟩
  · exact (C.ok.inj.ne (by decide : (1:Fin 18) ≠ 17) h1).elim

lemma overlap (hd : ∀ x, G.degree x=3) (hg : Girth G) (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ (C D : Face G) (w : Fin 9), C.car=A.car ∧ D.car=B.car ∧
      (∀ i : Fin 18, i.val ≤ 1+w.val → C.c i = D.c i) ∧
      ∀ i : Fin 18, C.c i ∈ D.car → i.val ≤ 1+w.val := by
  obtain ⟨C,D,hC,hD,h0,h1,h17⟩ := start_common hd A B hne hm
  have h : ∃ i : ℕ, C.c ↑i ≠ D.c ↑i := by
    refine ⟨10,?_⟩
    exact C.ok.flip.apart D.ok.flip hg h0 h17 8 8 (by decide) (by decide) (by decide)
  let k := Nat.find h
  have he : C.c ↑k ≠ D.c ↑k := Nat.find_spec h
  have hk : 2 ≤ k := by
    by_contra! hn
    rcases (show k=0 ∨ k=1 by omega) with e|e
    · rw [e] at he;exact he h0
    · rw [e] at he;exact he h1
  have hl : k ≤ 10 := Nat.find_min' h
    (C.ok.flip.apart D.ok.flip hg h0 h17 8 8 (by decide) (by decide) (by decide))
  let j : Fin 18 := ⟨k-1,by omega⟩
  have hit (i : Fin 18) (hi : i.val ≤ j.val) : C.c i=D.c i := by
    by_contra hn
    exact Nat.find_min h (m:=i.val) (by change _ < k; unfold j at hi; simp at hi; omega) (by simpa)
  have hj : j+1=(k : Fin 18) := by
    change (⟨k-1,_⟩ : Fin 18)+1=_
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,show (1:Fin 18).val=1 by rfl]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ho : 0 < j.val := by unfold j; simp; omega
  have hj' : j.val ≤ 9 := by unfold j;simp;omega
  let w : Fin 9 := ⟨j.val-1,by omega⟩
  have hw : 1+w.val=j.val := by unfold w;simp;omega
  refine ⟨C,D,w,hC,hD,by rw [hw];exact hit,?_⟩
  rintro i ⟨l,e⟩
  rw [hw]
  by_contra! hi
  have hll : j.val < l.val := by
    by_contra! h
    exact hi.not_ge ((C.ok.inj ((hit l h).trans e)) ▸ h)
  by_cases hh : i.val+l.val > 18
  · obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i l : Fin 18, i.val+l.val > 18 →
        -i ≠ 0 ∧ -l ≠ 0 ∧ (-i).val+(-l).val < 18) i l hh
    exact C.ok.flip.apart D.ok.flip hg h0 h17 _ _ h1 h2 h3 (by simpa [flip] using e.symm)
  · have h1 : atIndex C.c j 1 ≠ atIndex D.c j 1 := by simpa [atIndex,add_comm 1 j,hj]
    obtain ⟨h2,h3,h4⟩ := (by decide +kernel : ∀ i l j : Fin 18, j.val < i.val →
      j.val < l.val → ¬i.val+l.val>18 → 0 < j.val →
      i-j≠0 ∧ l-j≠0 ∧ (i-j).val+(l-j).val<18) i l j hi hll hh ho
    apply (C.ok.atIndex j).apart (D.ok.atIndex j) hg
      (by simpa [atIndex] using hit j le_rfl) h1 _ _ h2 h3 h4
    simpa [atIndex] using e.symm

end Eighteen.Any

end

section
/-
# Arcs within a general octadecagon

Start at one endpoint of the entrance path and follow a complementary
arc. If the chosen terminal endpoint differs from the next start,
go along the entire common exit path.
-/
open SimpleGraph Function Any18Dyadic
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V}


private def idx (d : Fin 9) (x : Bool) (i : ℕ) : Fin 18 :=
  if x then -(i : Fin 18) else (i : Fin 18)+↑(1+d.val : ℕ)

private lemma idx_inj (d : Fin 9) (x : Bool) {i j : ℕ} (hi : i < 18) (hj : j < 18)
    (eq : idx d x i = idx d x j) : i = j := by
  have he : (i : Fin 18) = (j : Fin 18) := by
    cases x <;> simpa [idx] using eq
  have := congrArg Fin.val he
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

private def size (d e : Fin 9) (g : Fin 8) (x y s : Bool) : ℕ :=
  ear (if d=0 then e else d) g x + (1+e.val)*seam s x y

set_option maxHeartbeats 2000000 in
private lemma checked : ∀ d e : Fin 9, d=0 ∨ e=0 → ∀ g : Fin 8, 2*g.val+d.val+e.val ≤ 14 →
    ∀ x y s : Bool, 1 ≤ size d e g x y s ∧ size d e g x y s < 18 ∧
      idx d x (size d e g x y s) =
        ↑(2+d.val+g.val+(if turnBit s y then 1+e.val else 0) : ℕ) ∧
      ∀ i : Fin 18, i.val < size d e g x y s → (idx d x i.val).val ≤ 1+d.val → i.val=0 := by
  decide +kernel

def Tile.trace (A : Tile G) (x y s : Bool) : Route G where
  n := ear A.width A.gap x + (1+A.e.val)*seam s x y
  v i := A.face.c (idx A.d x i)
  pos := (checked _ _ A.single _ A.valid x y s).1
  step i _ := by
    cases x
    · simpa [idx,atIndex] using (A.face.ok.atIndex ↑(1+A.d.val : ℕ)).step (i : Fin 18)
    · simpa [idx,flip] using A.face.ok.flip.step (i : Fin 18)
  inj i j hi hj he := by
    have hh := (checked _ _ A.single _ A.valid x y s).2.1
    exact idx_inj A.d x (hi.trans hh) (hj.trans hh) (A.face.ok.inj he)

lemma Tile.trace_mem (A : Tile G) {x y s : Bool} {v : V} (h : (A.trace x y s).sees v) :
    v ∈ A.face.car := by
  obtain ⟨i,_,rfl⟩ := h
  exact A.face.mem _

lemma Tile.trace_zero (A : Tile G) (x y s : Bool) : (A.trace x y s).v 0 = A.entry x := by
  cases x <;> simp [Tile.trace,Tile.entry,idx]


lemma Tile.trace_end (A : Tile G) (x y s : Bool) : ¬ (A.trace x y s).sees (A.trace x y s).last := by
  rintro ⟨i,hi,he⟩
  have hb := (checked _ _ A.single _ A.valid x y s).2.1
  exact hi.ne (idx_inj A.d x (hi.trans hb) hb (A.face.ok.inj he))

variable {A B : Tile G} {s : Bool}

lemma Join.endpoint (h : Join A B s) (x y : Bool) :
    (A.trace x y s).last = B.entry y := by
  change A.face.c (idx A.d x (size A.d A.e A.gap x y s)) = _
  rw [(checked _ _ A.single _ A.valid x y s).2.2.1]
  change A.exit (turnBit s y) = _
  rw [h.align, (by decide : ∀ p i, turnBit p (turnBit p i) = i) s y]

lemma Join.apart (h : Join A B s) (x y z t : Bool) {v : V}
    (ha : (A.trace x y s).sees v) (hb : (B.trace y z t).sees v) : False := by
  obtain ⟨i,hi,rfl⟩ := hb
  have hc := checked _ _ B.single _ B.valid y z t
  have he : i=0 := hc.2.2.2 ⟨i,hi.trans hc.2.1⟩ hi
    (h.only (idx B.d y i) (A.trace_mem ha))
  subst i
  rw [B.trace_zero,← h.endpoint x y] at ha
  exact A.trace_end x y s ha

end Eighteen.Any

end

section
/-
# From an induced ring to a mixed simple cycle

Every list of independent arc choices is realized. The intervening
shared-path crossings are determined by the signs of the joins.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any
open Any18Dyadic

private def readBit (xs : List Bool) (i : ℕ) (b : Bool) : Bool := (xs[i]?).getD b

private def innerTerm (xs : List Bool) (B q : Bool) (i : ℕ) : ℕ :=
  arc 0 (readBit xs i B) +
    seam (if i+1 = xs.length then q else true) (readBit xs i B) (readBit xs (i+1) B)

private lemma sum_spine (B q x : Bool) (xs : List Bool) :
    (∑ i ∈ range (x::xs).length, innerTerm (x::xs) B q i) =
      arc 0 x + spine B q x xs := by
  induction xs generalizing x with
  | nil =>
    rw [List.length_cons,List.length_nil,sum_range_one]
    rfl
  | cons y ys ih =>
    rw [List.length_cons, sum_range_succ']
    have hh (i : ℕ) : innerTerm (x::y::ys) B q (i+1) = innerTerm (y::ys) B q i := by
      simp only [innerTerm,readBit,List.length_cons,List.getElem?_cons_succ,Nat.succ.injEq]
    simp_rw [hh]
    rw [ih y,spine]
    have h0 : innerTerm (x::y::ys) B q 0 = arc 0 x + seam true x y := by
      unfold innerTerm
      rw [if_neg (show 0+1 ≠ (x::y::ys).length by simp)]
      rfl
    rw [h0]
    omega

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

namespace Circuit
def next (m i : ℕ) := if i = m+1 then 0 else i+1

def sign (R : Circuit G m) (i : ℕ) :=
  if i = 0 then R.p else if i = m+1 then R.t else if i = m then R.q else true

lemma along (R : Circuit G m) (i : ℕ) (hi : i ≤ m+1) :
    Join (R.F i) (R.F (next m i)) (R.sign i) := by
  have hm := R.pos
  by_cases h : i = 0
  · subst i
    simpa [next,sign] using R.left
  by_cases he : i = m+1
  · subst i
    simpa [next,sign] using R.close
  by_cases he' : i = m
  · subst i
    simpa [next,sign,h] using R.right
  simpa [next,sign,h,he,he'] using R.inner i (by omega) (by omega)

def choice (A B : Bool) (xs : List Bool) : ℕ → Bool
  | 0 => A
  | i+1 => readBit xs i B

def piece (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) :=
  (R.F i).trace (f i) (f (next m i)) (R.sign i)

lemma total (R : Circuit G m) (A B : Bool) {xs : List Bool} (hl : xs.length=m) :
    (∑ i ∈ range (m+2), (R.piece (choice A B xs) i).n) =
      Any18Dyadic.cost R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs := by
  have hm := R.pos
  have hB : choice A B xs (m+1) = B := by
    rw [choice,readBit,List.getElem?_eq_none (by omega)]
    rfl
  have hR : (R.piece (choice A B xs) (m+1)).n =
      ear R.w (R.F (m+1)).gap B + (1+R.w.val)*seam R.t B A := by
    simp [piece,Tile.trace,hB,next,sign,show choice A B xs 0 = A from rfl,Tile.width,R.last.1,R.last.2]
  have hmid (i : ℕ) (hi : i ∈ range m) :
      (R.piece (choice A B xs) (i+1)).n = innerTerm xs B R.q i := by
    rw [mem_range] at hi
    unfold piece
    simp only [Tile.trace]
    obtain ⟨hg,hd,he⟩ := R.gap _ (by omega) hi
    rw [hg,(R.F (i+1)).width_zero he,hd,he]
    have h0 (x : Bool) : ear 0 0 x = arc 0 x := by cases x <;> rfl
    rw [h0, show (1+(0:Fin 9).val) = 1 from rfl,one_mul]
    simp only [innerTerm,hl,sign,next,show i+1 ≠ m+1 by omega,Nat.succ_ne_zero,if_false,choice]
  rw [sum_range_succ,sum_range_succ',hR,sum_congr rfl hmid]
  cases xs with
  | nil => simp at hl; omega
  | cons x ys =>
    have hs := sum_spine B R.q x ys
    rw [hl] at hs
    rw [hs,Any18Dyadic.cost]
    have hL : (R.piece (choice A B (x::ys)) 0).n = ear R.w (R.F 0).gap A + seam R.p A x := by
      simp [piece,Tile.trace,next,sign,choice,readBit,(R.F 0).width_zero R.first.2,R.first.1,R.first.2]
    rw [hL]
    omega

lemma piece_connect (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) (hi : i ≤ m+1) :
    (R.piece f i).last = (R.piece f (next m i)).v 0 := by
  unfold piece
  rw [Tile.trace_zero]
  exact (R.along i hi).endpoint _ _

lemma piece_apart (R : Circuit G m) (f : ℕ → Bool) (i j : ℕ) (hij : i < j) (hj : j ≤ m+1)
    (x : V) (hx : (R.piece f i).sees x) (hx' : (R.piece f j).sees x) : False := by
  by_cases he : j = i+1
  · have hh : next m i = j := by simp [next,show i ≠ m+1 by omega,he]
    unfold piece at hx hx'
    rw [← hh] at hx'
    exact (R.along i (by omega)).apart _ _ _ _ hx hx'
  by_cases h : j ≤ i+m
  · exact R.far i j (by omega) h hj x ((R.F i).trace_mem hx) ((R.F j).trace_mem hx')
  have hi : next m j = i := by simp [next,show j = m+1 by omega,show i = 0 by omega]
  unfold piece at hx hx'
  rw [← hi] at hx
  exact (R.along j hj).apart _ _ _ _ hx' hx

lemma route (R : Circuit G m) (f : ℕ → Bool) :
    ∃ P : Route G, P.n = ∑ i ∈ range (m+2), (R.piece f i).n ∧
      3 ≤ P.n ∧ P.last = P.v 0 := by
  have hm := R.pos
  have hn (i : ℕ) (hi : i < m+1) : (R.piece f i).last = (R.piece f (i+1)).v 0 := by
    simpa [next,hi.ne] using R.piece_connect f i hi.le
  obtain ⟨P,hP,h0,_,hl,_⟩ := join_routes (R.piece f) (m+1) hn (R.piece_apart f)
  have low : m+2 ≤ P.n := by
    rw [hP]
    calc
      _ = ∑ _i ∈ range (m+2), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (R.piece f i).pos
  have h_end := R.piece_connect f (m+1) le_rfl
  rw [show next m (m+1) = 0 by simp [next]] at h_end
  exact ⟨P,hP,by omega,hl.trans (h_end.trans h0.symm)⟩

end Circuit
end Eighteen.Any

end

section
/-
# Ring of octadecagons with an arbitrary closing contact

The closing contact is an entire common path. Its edge-length
is between one and nine. Both end frames are oriented to take a short arc
of length at most half of the remaining perimeter.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Any

variable {V : Type} {G : SimpleGraph V}

lemma join_of_pair (A B : Tile G) (hd : B.d=0)
    (x y : V)
    (ha : A.exit false = x ∧ A.exit true = y ∨ A.exit false = y ∧ A.exit true = x)
    (hb : B.entry false = x ∧ B.entry true = y ∨ B.entry false = y ∧ B.entry true = x)
    (ho : ∀ z, z ∈ A.face.car → z ∈ B.face.car → z=x ∨ z=y) : ∃ p, Join A B p := by
  have hm : ∃ p, ∀ t, A.exit t = B.entry (turnBit p t) := by
    rcases ha with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases hb with ⟨h2,h3⟩|⟨h2,h3⟩
    · exact ⟨false,fun t => by cases t <;> simp [turnBit,h0,h1,h2,h3]⟩
    · exact ⟨true,fun t => by cases t <;> simp [turnBit,h0,h1,h2,h3]⟩
    · exact ⟨true,fun t => by cases t <;> simp [turnBit,h0,h1,h2,h3]⟩
    · exact ⟨false,fun t => by cases t <;> simp [turnBit,h0,h1,h2,h3]⟩
  obtain ⟨p,hp⟩ := hm
  refine ⟨p,hp,?_⟩
  intro i hi
  have h := ho _ hi (B.face.mem i)
  have ht : B.face.c i = B.entry true ∨ B.face.c i = B.entry false := by
    rcases hb with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v];exact h.symm
    · rw [u,v];exact h
  unfold Tile.entry at ht
  rw [hd] at ht ⊢
  change B.face.c i = B.face.c 0 ∨ B.face.c i = B.face.c 1 at ht
  rcases ht with h|h <;> rw [B.face.ok.inj h] <;> decide

lemma Next.as_join {A B : Face G} (h : Next A B) (hg : Girth G) :
    Join (basic A) (basic B) true := by
  constructor
  · rintro (_|_)
    · exact h.h0
    · exact h.h1
  · intro i hi
    rcases h.only' hg hi (B.mem i) with e|e <;> rw [B.ok.inj e] <;> change _ ≤ 1 <;> decide

variable {f : ℕ → Face G} {m : ℕ}

lemma Chord.no_triple (h : Chord f m) (hg : Girth G)
    {x : V} (hx : x ∈ (f 0).car) (hx' : x ∈ (f (m+1)).car) :
    x ∉ (f 1).car ∧ x ∉ (f m).car := by
  have hm := h.pos
  by_cases he : m = 1
  · subst m
    have hh : x ∉ (f 1).car := by
      intro h1
      rcases (h.follows 0).only' hg hx h1 with h0|h0 <;>
        rcases (h.follows 1).only hg h1 hx' with h2|h2 <;>
          exact (f 1).ok.inj.ne (by decide) (h0.symm.trans h2)
    exact ⟨hh,hh⟩
  exact ⟨fun h1 => h.disjoint 1 (m+1) (by omega) (by omega) x h1 hx',
    h.disjoint 0 m (by omega) (by omega) x hx⟩


lemma circuit_exists [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (stream : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1))) :
    ∃ m, Nonempty (Circuit G m) := by
  obtain ⟨f,m,h⟩ := chord_exists stream
  have hm := h.pos
  have hu : (f 1).c 0 ∈ (f 0).car := by
    rw [← (h.follows 0).h0]
    exact (f 0).mem 2
  have hu' : (f 1).c 1 ∈ (f 0).car := by
    rw [← (h.follows 0).h1]
    exact (f 0).mem 3
  have hv : (f m).c 2 ∈ (f (m+1)).car := by
    rw [(h.follows m).h0]
    exact (f _).mem _
  have hv' : (f m).c 3 ∈ (f (m+1)).car := by
    rw [(h.follows m).h1]
    exact (f _).mem _
  have hne : ¬(f 0).car ⊆ (f (m+1)).car := by
    intro hh
    exact (h.no_triple hg hu (hh hu)).1 ((f 1).mem 0)
  obtain ⟨C,D,w,hC,hD,he,ho⟩ := overlap hd hg (f 0) (f (m+1)) hne h.meet
  have hE : C.c 0=D.c 0 := he 0 (by simp)
  have hF : C.c (lengthIdx w)=D.c (lengthIdx w) :=
    he _ ((by decide : ∀ w, (lengthIdx w).val ≤ 1+w.val) w)
  obtain ⟨L,hLd,hLe,hL,hLu,hLa,hLo⟩ :=
    frame hg C w (hC.symm ▸ hu : (f 1).c 0 ∈ C.car) (hC.symm ▸ hu' : (f 1).c 1 ∈ C.car)
      ((f 1).ok.step 0) (by
      intro i hi
      have hh := h.no_triple hg (x := C.c i) (by rw [← hC];exact C.mem i)
        (by rw [← hD,he i hi];exact D.mem i)
      exact ⟨fun e => hh.1 (by rw [e];exact (f 1).mem 0),
        fun e => hh.1 (by rw [e];exact (f 1).mem 1)⟩)
  obtain ⟨T,hTd,hTe,hT,hTv,hTa,_⟩ :=
    frame hg D w (hD.symm ▸ hv : (f m).c 2 ∈ D.car) (hD.symm ▸ hv' : (f m).c 3 ∈ D.car)
      ((f m).ok.step 2) (by
      intro i hi
      have hh := h.no_triple hg (x := D.c i) (by rw [← hC,← he i hi];exact C.mem i)
        (by rw [← hD];exact D.mem i)
      exact ⟨fun e => hh.2 (by rw [e];exact (f m).mem 2),
        fun e => hh.2 (by rw [e];exact (f m).mem 3)⟩)
  obtain ⟨R,hRd,hRe,hR,hRx,hRi⟩ := reverse_left T hTe
  have hL := hL.trans hC
  have hR := hR.trans (hT.trans hD)
  obtain ⟨p,hp⟩ := join_of_pair L (basic (f 1)) rfl _ _ hLu
    (Or.inr ⟨rfl,rfl⟩) (by rw [hL];exact fun _ => (h.follows 0).only' hg)
  obtain ⟨q,hq⟩ := join_of_pair (basic (f m)) R hRd ((f m).c 2) ((f m).c 3)
    (Or.inl ⟨rfl,rfl⟩) (by rw [hRi,hRi];exact hTv)
    (by rw [hR];exact fun _ => (h.follows m).only hg)
  have halign : ∃ t, ∀ x, R.exit x = L.entry (turnBit t x) := by
    rw [hE,hF] at hLa
    rcases hLa with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hTa with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨false,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨true,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨true,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨false,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
  obtain ⟨t,halign⟩ := halign
  have ht : Join R L t := by
    refine ⟨halign,?_⟩
    intro i hi
    rw [hR,← hD] at hi
    obtain ⟨j,hj⟩ := (show L.face.c i ∈ C.car by rw [hC,← hL];exact L.face.mem i)
    exact hLo i ⟨⟨j,ho j (by rwa [hj])⟩,hj⟩
  let F := fun i => if i = 0 then L else if i = m+1 then R else basic (f i)
  have f0 : F 0 = L := by simp [F]
  have fm : F (m+1) = R := by simp [F]
  have fi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : F i = basic (f i) := by
    simp [F,show i ≠ 0 by omega,show i ≠ m+1 by omega]
  have fc (i : ℕ) (hi : i ≤ m+1) : (F i).face.car = (f i).car := by
    by_cases h0 : i = 0
    · rw [h0,f0,hL]
    by_cases he : i = m+1
    · rw [he,fm,hR]
    rw [fi i (by omega) (by omega)]; rfl
  refine ⟨m,⟨F,w,p,q,t,hm,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [f0,fi 1 le_rfl hm]
    exact hp
  · rw [fm,fi m hm le_rfl]
    exact hq
  · rw [f0,fm]
    exact ht
  · intro i hi hi'
    rw [fi i hi hi'.le,fi (i+1) (by omega) hi']
    exact (h.follows i).as_join hg
  · intro i hi hi'
    rw [fi i hi hi']
    exact ⟨rfl,rfl,rfl⟩
  · rw [f0];exact ⟨hLd,hLe⟩
  · rw [fm];exact ⟨hRd,hRe.trans hTd⟩
  · intro i j hij hij' hj
    rw [fc i (by omega),fc j hj]
    exact h.disjoint i j hij hij'

end Eighteen.Any

end

section
/-
# Dyadic cycles from a stream of octadecagons

Let a finite cubic graph have girth at least eighteen and no odd cycles.
Suppose it admits an infinite sequence of oriented 18-cycles such that
the edge 2–3 on each becomes edge 0–1 on the next and the two cycles
diverge at both ends of that edge. Then the graph has a cycle of length
a power of two. No symmetry or matching hypothesis is required.
-/
open SimpleGraph
open scoped Classical
namespace Eighteen.Any
variable {V : Type} {G : SimpleGraph V}

theorem Circuit.realize {m : ℕ} (R : Circuit G m) (hg : Girth G)
    (A B : Bool) {xs : List Bool} (hl : xs.length = m) :
    let n := Any18Dyadic.cost R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs
    18 ≤ n ∧ cycleGraph n ⊑ G := by
  obtain ⟨P,hP,h3,he⟩ := R.route (Circuit.choice A B xs)
  have hc := P.cycle he h3
  have ht : 18 ≤ P.n := by
    by_contra! h
    exact hg P.n h3 h hc
  have hcost := hP.trans (R.total A B hl)
  dsimp only
  rw [← hcost]
  exact ⟨ht,hc⟩

/-- The first intersection in the induced ring suffices, of whatever size. -/
theorem dyadic [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (stream : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1)))
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,⟨R⟩⟩ := circuit_exists hd hg stream
  let n := Any18Dyadic.base m R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
  have he : n % 2 = 0 := by
    have h : 18 ≤ n ∧ cycleGraph n ⊑ G :=
      R.realize hg false false (List.length_replicate (a := false) (n := m))
    by_contra hn
    have hh := h.1
    exact odd (n/2) (by omega) ((show n = 2*(n/2)+1 by omega) ▸ h.2)
  obtain ⟨A,B,xs,hlen,h⟩ :=
    Any18Dyadic.select R.pos R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
      (by have h := (R.F 0).valid; rw [R.first.1,R.first.2] at h; exact h)
      (by have h := (R.F (m+1)).valid; rw [R.last.1,R.last.2] at h; exact h) he
  obtain ⟨hl,hc⟩ := R.realize hg A B hlen
  rcases h with hshort|⟨k,hk,hpow⟩
  · exact (hl.not_gt hshort).elim
  · exact ⟨k,hk,hpow ▸ hc⟩

end Eighteen.Any

end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen.Tripod
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem paired (S : Rules G M) (I : Ports.Coupled G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) : cycleGraph 64 ⊑ G := by
  have two : ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ M x ∧ v ≠ M x ∧ u ≠ v := by
    obtain ⟨u,hu,ne⟩ : ∃ u, G.Adj x u ∧ u ≠ M x := by
      by_contra! hn
      have s : G.neighborFinset x ⊆ {M x} := by
        intro v hv
        exact mem_singleton.mpr (hn v ((G.mem_neighborFinset x v).mp hv))
      have := card_le_card s
      rw [card_neighborFinset_eq_degree,S.hd,card_singleton] at this
      omega
    obtain ⟨v,hv,uv,mv⟩ := fourth S.hd hu (S.ma x) ne
    exact ⟨u,v,hu,hv,ne,mv.symm,uv⟩
  obtain ⟨u,v,hu,hv,nu,nv,uv⟩ := two
  obtain ⟨c',hc'⟩ := full x v u hv hu uv.symm
  obtain ⟨g',p',q',r'⟩ := mt.mp hc'
  let c := rot c' 17
  have gc : Good G c := g'.rot 17
  have n0 : c 0 ≠ M (c 1) := by change c' 17 ≠ M (c' 0); rwa [r',p']
  have n1 : c 2 ≠ M (c 1) := by change c' 1 ≠ M (c' 0); rwa [q',p']
  have m : c 3=M (c 2) := (S.pat c gc 1 n1).mpr n0
  have n3 : c 4 ≠ M (c 3) := by rw [m,S.inv]; exact gc.inj.ne (by decide)
  have n4 : c 5 ≠ M (c 4) := fun h => (S.pat c gc 3 n3).mp h (S.flip_match m)
  obtain ⟨a',ea⟩ := full _ _ _ (S.ma _) (gc.step 0).symm n0.symm
  obtain ⟨gA,tA,uA,vA⟩ := mt.mp ea
  let a := rot a' 17
  have ga : Good G a := gA.rot 17
  have pa : a 0=c 0 := vA
  have qa : a 1=c 1 := tA
  have ma : a 2=M (c 1) := uA
  have fa : G.Adj (M (c 1)) (a 3) := by rw [← ma];exact ga.step 2
  have na : a 3 ≠ c 1 := by rw [← qa];exact ga.inj.ne (by decide)
  obtain ⟨g,hx,h0⟩ := S.nt _ _ _ _ (gc.step 0).symm n0 (gc.step 1) n1
  change g (c 1)=c 1 at hx
  change g (c 0)=c 2 at h0
  have h3 : a 3 ≠ g (a 3) := by
    intro h
    have p1 : g (M (c 1)) = M (c 1) := by rw [← S.equiv,hx]
    have p2 : g (c 0)=c 0 := I (M (c 1)) (a 3) (c 0) fa
      (by rw [S.inv];exact na) (by rw [S.inv];exact (gc.step 0).symm) n0 g p1 h.symm
    exact gc.inj.ne (by decide : (0:Fin 18)≠2) (p2.symm.trans h0)
  let b := g ∘ rev a
  have gb : Good G b := ga.rev.map g
  have pb : b 0=c 1 := (congrArg g qa).trans hx
  have qb : b 1=c 2 := (congrArg g pa).trans h0
  have mb : b 17=M (c 1) := (congrArg g ma).trans ((S.equiv g _).symm.trans (congrArg M hx))
  have ab := crossed S.hg ga gb (qa.trans pb.symm) (ma.trans mb.symm)
    h3
    (by rw [pa,qb];exact gc.inj.ne (by decide))
  obtain ⟨d',ed⟩ := full _ _ _ (S.ma _) (gc.step 3).symm (S.flip_non n3).symm
  obtain ⟨gD,tD,uD,vD⟩ := mt.mp ed
  let d := rot d' 17
  have gd : Good G d := gD.rot 17
  have pd : d 0=c 3 := vD
  have qd : d 1=c 4 := tD
  have md : d 2=M (c 4) := uD
  refine wings S gc ga gb gd m pa qb pd qd (ma.trans mb.symm) ?_ ?_ ?_ ab
  · exact midEdge S gc ga pa qa (S.flip_non n0)
      ⟨fun e => (n1 e).elim,fun e => (e (by rw [qa,ma])).elim⟩
  · apply Link.unrot
    apply midEdge S (gc.rot 1) (gb.rot 0) pb qb n1
    change c 3 = M (c 2) ↔ b 2 ≠ M (b 1)
    exact ⟨fun _ e => (S.pat b gb 0 (by change b 1 ≠ _;rwa [pb,qb])).mp e
      (by change b 17 = _;rwa [pb]),fun _ => m⟩
  · apply Link.unrot
    apply midEdge S (gc.rot 3) (gd.rot 0) pd qd n3
    change c 5 = M (c 4) ↔ d 2 ≠ M (d 1)
    exact ⟨fun e => (n4 e).elim,fun e => (e (by rw [qd,md])).elim⟩
end Eighteen.Tripod

end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen.Tripod
open Ports
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

/- In an M N M window one may switch at the last M and enter another
copy of the same window. An M N N through the middle N rules out the
one bad orientation by comparing the two shared turns. -/
theorem stream (S : Action G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (m0 : a 1=M (a 0)) (m2 : a 3=M (a 2))
    (gc : Good G c) (nc : c 1 ≠ M (c 0)) (nc' : c 2 ≠ M (c 1))
    (mc : c 17=M (c 0)) :
    ∃ f : ℕ → Eighteen.Any.Face G, ∀ i, Eighteen.Any.Next (f i) (f (i+1)) := by
  let T := {A : Eighteen.Any.Face G // A.c 1=M (A.c 0) ∧ A.c 3=M (A.c 2)}
  have next (A : T) : ∃ B : T, Eighteen.Any.Next A.val B.val := by
    let d := A.val.c
    have gd : Good G d := A.val.ok
    have s : d 1=M (d 0) := A.property.1
    have t : d 3=M (d 2) := A.property.2
    obtain ⟨z,hz,hz2,hz4⟩ := fourth S.hd (gd.step 2).symm (gd.step 3) (gd.inj.ne (by decide))
    change G.Adj (d 3) z at hz
    change d 4 ≠ z at hz4
    obtain ⟨g,g1,g2⟩ := S.nt _ _ _ _ (ga.step 1)
      (by rw [m0,S.inv];exact ga.inj.ne (by decide)) hz (by rw [← S.flip_match t]; exact hz2.symm)
    change g (a 2)=z at g2
    let b := g ∘ a
    have gb : Good G b := ga.map g
    have b1 : b 1=d 3 := g1
    have b0 : b 0=d 2 := by
      change g (a 0)=_
      rw [S.flip_match m0,← S.equiv,g1,← S.flip_match t]
    have b2 : d 4 ≠ b 2 := by change _ ≠ g (a 2); rwa [g2]
    refine ⟨⟨⟨b,gb⟩,show b 1=M (b 0) by rw [b0,b1,t],show g (a 3) = M (g (a 2)) by rw [m2,S.equiv]⟩,
      b0.symm,b1.symm,b2,?_⟩
    change d 1 ≠ b 17
    intro e
    have eb : d 0=b 16 :=
      ((gd.rot 1).hover (gb.rot 17) S.hg h32 e b0.symm b1.symm).resolve_left b2
    obtain ⟨f,f0,f1⟩ := S.nt _ _ _ _ (gc.step 0) nc (gd.step 1).symm
      (by change d 1 ≠ M (d 2); rw [← t];exact gd.inj.ne (by decide))
    change f (c 0)=d 2 at f0
    change f (c 1)=d 1 at f1
    have f17 : f (c 17)=d 3 := by rw [mc,← S.equiv,f0,t]
    have f2 : d 0 ≠ f (c 2) := by
      intro he
      exact nc' (f.injective (by rw [← S.equiv,f1,← he,s,S.inv]))
    have u : d 4 = f (c 16) := by
      have l := (gd.rot 3).flip.hover ((gc.rot 17).map f) S.hg h32 f17.symm f0.symm f1.symm
      exact l.resolve_left f2
    have l := (gb.rot 1).flip.hover ((gc.rot 17).map f) S.hg h32
      (b1.trans f17.symm) (b0.trans f0.symm) (e.symm.trans f1.symm)
    exact b2 (u.trans (l.resolve_left (show b 16 ≠ f (c 2) by rwa [← eb])).symm)
  choose step h using next
  let F : ℕ → T := Nat.rec ⟨⟨a,ga⟩,m0,m2⟩ (fun _ v => step v)
  exact ⟨fun i => (F i).val,fun i => h (F i)⟩

end Eighteen.Tripod

end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen.Tripod
open Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem final_stream (S : Action G M) (I : Coupled G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (x : V) (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ f : ℕ → Eighteen.Any.Face G, ∀ i, Eighteen.Any.Next (f i) (f (i+1)) := by
  have h32 : ¬ cycleGraph 32 ⊑ G := fun h => no ⟨5,by decide,h⟩
  have prev (a : Ring V) (ga : Good G a) (h : a 1 ≠ M (a 0)) (h' : a 2 ≠ M (a 1)) :
      a 17=M (a 0) := by
    by_contra he
    apply no
    have g := ga.atIndex 17
    exact S.pure g (S.nnn_clear h32 g (S.flip_non he) h h') odd
  by_cases mnm : ∃ a, Good G a ∧ a 17 = M (a 0) ∧ a 2=M (a 1)
  · obtain ⟨a,ga,h1,h2⟩ := mnm
    obtain ⟨c,gc,n,n'⟩ := S.nn_at full x
    exact stream S h32 (ga.rot 17) (S.flip_match h1) h2 gc n n' (prev _ gc n n')
  have pat (a : Ring V) (ga : Good G a) (i : Fin 18) (hi : a (i+1) ≠ M (a i)) :
      a (i+2) = M (a (i+1)) ↔ a (i-1) ≠ M (a i) := by
    have u := ga.rot i
    have n : rot a i 1 ≠ M (rot a i 0) := by simpa [rot]
    have step : rot a i 2 = M (rot a i 1) ↔ rot a i 17 ≠ M (rot a i 0) :=
      ⟨fun e f => mnm ⟨_,u,f,e⟩,fun e => by by_contra h;exact e (prev _ u n h)⟩
    simpa only [rot,add_zero,show (17 : Fin 18)= -1 by decide,← sub_eq_add_neg] using step
  exact (no ⟨6,by decide,paired ⟨S,odd,pat⟩ I full x⟩).elim
end Eighteen.Tripod

end

open SimpleGraph in
theorem cubic_transitive_eighteen :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ m : ℕ, 3 ≤ m → m < 18 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 18 ⊑ G →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  intro V G _ _ hd ht hg odd copy
  by_contra no
  obtain ⟨full,_,M,S,I⟩ := cubic_transitive_eighteen_reduction G hd ht hg odd copy no
  obtain ⟨C⟩ := copy
  have stream := Eighteen.Tripod.final_stream S I full odd (C 0) no
  exact no (Eighteen.Any.dyadic hd hg stream odd)

#print axioms Eighteen.Any.dyadic
#print axioms Eighteen.Tripod.final_stream
#print axioms cubic_transitive_eighteen
