import TwinParity
/-!
# The intersection of two alternating faces

Starting just after a private edge, the first disagreement stops
the common arc. Girth prevents a second contact. This is the aligned
version of the general 20-cycle overlap argument in Any20Overlap.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V}
variable {p q : Pin}

lemma Pin.bounds (p : Pin) : 2 ≤ p.size ∧ p.size ≤ 10 := by
  unfold Pin.size Pin.width
  omega

private lemma segment (ga : Good G a) (gb : Good G b) (hg : Girth G)
    {n : ℕ} (small : 2 ≤ n) (big : n ≤ 10) (e : ∀ i : Pos, i.val<n → a i=b i)
    (left : a 19≠b 19) (right : a ↑n ≠ b ↑n) {i j : Pos} (he : a i=b j) :
    i.val<n := by
  by_contra! hi
  have hj : n ≤ j.val := by
    by_contra! lo
    exact hi.not_gt ((ga.inj (he.trans (e _ lo).symm)).symm ▸ lo)
  by_cases h : i.val+j.val>20
  · obtain ⟨x,y,z⟩ := (by decide : ∀ i j : Pos, i.val+j.val>20 →
      -i≠0 ∧ -j≠0 ∧ (-i).val+(-j).val<20) i j h
    exact ga.flip.apart gb.flip hg (e 0 (by omega)) left _ _ x y z
      (by simpa [flip] using he)
  · let l : Pos := ⟨n-1,by omega⟩
    have e1 : atIndex a l 1 ≠ atIndex b l 1 := by
      have u : 1+l=(n:Pos) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,show (1:Pos).val=1 by rfl]
        simp [l,Nat.add_sub_of_le (by omega : 1≤n)]
      simpa only [atIndex,u] using right
    have hl : l.val=n-1 := rfl
    obtain ⟨x,y,z⟩ := (by decide +kernel : ∀ i j k : Pos, k.val < i.val →
      k.val < j.val → ¬i.val+j.val>20 → 0<k.val →
      i-k≠0 ∧ j-k≠0 ∧ (i-k).val+(j-k).val<20) i j l (by omega) (by omega) h (by omega)
    apply (ga.atIndex l).apart (gb.atIndex l) hg
      (by simpa [atIndex] using e l (by omega)) e1 _ _ x y z
    simpa [atIndex] using he

lemma strict (ga : Good G a) (gb : Good G b) (hg : Girth G)
    (e : ∀ i : Pos, i.val < p.size → a (i+pos p.r)=b (i+pos p.s))
    (left : a (19+pos p.r) ≠ b (19+pos p.s))
    (right : a (↑p.size+pos p.r) ≠ b (↑p.size+pos p.s)) : Bond a b p := by
  refine ⟨e,fun i j he => ?_⟩
  apply segment (ga.atIndex (pos p.r)) (gb.atIndex (pos p.s)) hg
    p.bounds.1 p.bounds.2 e left right (j:=j-pos p.s)
  simpa [atIndex] using he

lemma Bond.privateLeft (h : Bond a b p) (i : Pos) : a (19+pos p.r)≠b i := by
  intro e
  have z := h.only _ _ e
  rw [add_sub_cancel_right] at z
  have : (19:Pos).val < p.size := z
  have := p.bounds
  omega

lemma Bond.privateRight (h : Bond a b p) (i : Pos) : a (↑p.size+pos p.r)≠b i := by
  intro e
  have z := h.only _ _ e
  rw [add_sub_cancel_right,Fin.val_natCast,Nat.mod_eq_of_lt
    (show p.size<20 by have := p.bounds;omega)] at z
  omega

lemma Bond.unique (h : Bond a b p) (u : Bond a b q)
    (gb : Injective b) : p=q := by
  have start {c d : Ring V} {v w : Pin} (e : Bond c d v) (f : Bond c d w) : v.r=w.r := by
    have l := f.only _ _ e.zero
    have r := e.only _ _ f.zero
    have m := v.bounds
    have n := w.bounds
    exact (by decide : ∀ i j : Slot, (pos i-pos j).val<10 → (pos j-pos i).val<10 → i=j)
      v.r w.r (by omega) (by omega)
  have hr := start h u
  have hs : p.s=q.s := start (h.sym gb) (u.sym gb)
  have le {v w : Pin} (e : Bond a b v) (f : Bond a b w) (hr : v.r=w.r) : v.size≤w.size := by
    by_contra! lt
    have hi : ((w.size:ℕ):Pos).val < v.size := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (show w.size<20 by have := w.bounds;omega)]
      exact lt
    have z := e.eq _ hi
    rw [hr] at z
    exact f.privateRight _ z
  have hw : p.w=q.w := by
    have k := le h u hr
    have z := le u h hr.symm
    unfold Pin.size Pin.width at k z
    omega
  cases p;cases q
  simp_all only

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma existsBond {x : V} (ga : Face G M a) (gb : Face G M b)
    (aa : Based G x a) (ab : Based G x b) (hne : ¬ Set.range a ⊆ Set.range b)
    (hm : Meets a b) : ∃ p, Bond a b p := by
  classical
  obtain ⟨i,⟨j,e⟩,out⟩ := Any.first_entrance ⟨a,ga.good⟩ ⟨b,gb.good⟩ hne hm
  change b j=a i at e
  change a (i-1) ∉ Set.range b at out
  have par := aa.parity S ab ga.good gb.good e.symm
  have ei : i.val%2=0 := by
    by_contra bad
    have f : ∀ z : Pos, z.val%2≠0 → (z-1).val%2=0 := by decide
    have u := (ga.matching S (i-1)).mpr (f i bad)
    have v := (gb.matching S (j-1)).mpr (f j (by omega))
    rw [sub_add_cancel] at u v
    rw [e,u] at v
    have eq := congrArg M v
    rw [S.inv,S.inv] at eq
    exact out ⟨_,eq.symm⟩
  obtain ⟨r,rfl⟩ := even_pos ei
  obtain ⟨s,rfl⟩ := even_pos (show j.val%2=0 by omega)
  let A := atIndex a (pos r)
  let B := atIndex b (pos s)
  have ha : Face G M A := ga.shift S r
  have hb : Face G M B := gb.shift S s
  have z0 : A 0=B 0 := by simpa [A,B,atIndex] using e.symm
  have z1 : A 1=B 1 := by rw [ha.entry,hb.entry,z0]
  have z9 : A 19≠B 19 := by
    intro zz
    apply out
    exact ⟨19+pos s,by simpa [A,B,atIndex,show (19:Pos)= -1 by decide,sub_eq_neg_add] using zz.symm⟩
  have stop : A 11≠B 11 :=
    ha.good.flip.apart hb.good.flip S.hg z0 z9 9 9 (by decide) (by decide) (by decide)
  have h : ∃ n : ℕ, A ↑n≠B ↑n := ⟨11,stop⟩
  let n := Nat.find h
  have ne : A ↑n≠B ↑n := Nat.find_spec h
  have low : 2≤n := by
    by_contra! lo
    rcases (show n=0 ∨ n=1 by omega) with v|v
    · rw [v] at ne;exact ne z0
    · rw [v] at ne;exact ne z1
  have high : n ≤ 11 := Nat.find_min' h stop
  have seg (k : Pos) (klo : k.val<n) : A k=B k := by
    by_contra nope
    exact Nat.find_min h klo (by simpa)
  have even : n%2=0 := by
    by_contra bad
    let z : Pos := ⟨n-1,by omega⟩
    have zk : z.val=n-1 := rfl
    have eq : z+1=(n:Pos) := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_natCast,show (1:Pos).val=1 by rfl]
      simp [zk,Nat.sub_add_cancel (by omega : 1≤n)]
    apply ne
    rw [← eq,(ha.matching S z).mpr (by omega),(hb.matching S z).mpr (by omega),seg z (by omega)]
  let p : Pin := ⟨r,s,⟨n/2-1,by omega⟩⟩
  have size : p.size=n := by unfold p Pin.size Pin.width;dsimp;omega
  refine ⟨p,strict ga.good gb.good S.hg ?_ z9 ?_⟩
  · exact fun k lo => seg k (by omega)
  · rw [size]
    exact ne

end Twenty.Twin
