import ContactRun
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
variable {A B C P Q : Ring V} {i j : Fin 22} {x y d L N p q t : ℕ}

lemma segment (a : Good G P) (n : ℕ) (hn : 0<n) :
    ∃ T : Trail G, T.n=n ∧ T.front=P 0 ∧ T.next=P 1 ∧ T.prev=P (↑n-1) ∧ T.back=P ↑n := by
  refine ⟨⟨n,fun k => P ↑k,hn,a.path n⟩,rfl,?_,?_,?_,rfl⟩
  · simp [Trail.front]
  · simp [Trail.next]
  · simp [Trail.prev,castDiff (show 1≤n from hn)]

lemma triangle (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no : ¬cycleGraph 32 ⊑ G)
    (a : Good G A) (S T : Trail G) (st : S.Fits T)
    (sf : S.front=A i) (sn : S.next ∉ Set.range A)
    (tb : T.back=A j) (tp : T.prev ∉ Set.range A)
    (dist : j=i+↑d) (h : 0<d ∧ d<22) :
    valid (S.n+T.n+d) ∧ valid (S.n+T.n+(22-d)) := by
  have aux (R : Ring V) (n : ℕ) (big : 0<n) (g : Good G R)
      (l : R 0=A j) (r : R ↑n=A i) (sub : ∀ z, R z ∈ Set.range A) :
      valid (S.n+T.n+n) := by
    obtain ⟨U,un,uf,uo,up,ub⟩ := segment g n big
    rw [← un]
    apply tri hg odd no S T U st
    · refine ⟨by rw [tb,uf,l],fun eq => tp ?_⟩
      rw [eq,uo]
      exact sub _
    refine ⟨by rw [ub,r,sf],fun eq => sn ?_⟩
    rw [← eq,up]
    exact sub _
  constructor
  · exact aux _ d h.1 (a.atIndex j).flip (by simp [atIndex,TwentyTwo.flip])
      (by simp [atIndex,TwentyTwo.flip,dist,add_comm])
      (fun z => ⟨_,rfl⟩)
  · exact aux _ (22-d) (by omega) (a.atIndex j) (by simp [atIndex])
      (by simp [atIndex,dist,castDiff h.2.le,add_comm])
      (fun z => ⟨_,rfl⟩)

def endPt (P : Ring V) (L : ℕ) (b : Bool) := if b then P ↑L else P 0
def depth (L m : ℕ) (b : Bool) := if b then L-m else m
def near (P : Ring V) (m : ℕ) (b : Bool) := if b then P (↑m+1) else P (↑m-1)

lemma OuterArc.into (a : OuterArc G A P L) (m : ℕ) (hm : 0<m ∧ m<L) (r : Bool) :
    ∃ T : Trail G, T.n=depth L m r ∧ T.front=endPt P L r ∧ T.next ∉ Set.range A ∧
      T.prev=near P m r ∧ T.back=P ↑m := by
  have big := a.big
  cases r
  · obtain ⟨T,n,f,o,p,b⟩ := segment a.good m hm.1
    refine ⟨T,n,f,?_,p,b⟩
    rw [o]
    simpa using a.inner 1 (by decide) (by omega)
  · obtain ⟨T,n,f,o,p,b⟩ := segment a.backwards.good (L-m) (by omega)
    refine ⟨T,n,?_,?_,?_,?_⟩
    · simp [f,endPt,mirror,TwentyTwo.flip,atIndex]
    · rw [o]
      simpa using a.backwards.inner 1 (by decide) (by omega)
    · rw [p]
      simp only [near,if_true,mirror,TwentyTwo.flip,atIndex,castDiff hm.2.le]
      congr 1
      abel
    · rw [b,mir (by omega),show L-(L-m)=m by omega]

lemma OuterArc.fromPt (a : OuterArc G A P L) (m : ℕ) (hm : 0<m ∧ m<L) (r : Bool) :
    ∃ T : Trail G, T.n=depth L m r ∧ T.back=endPt P L r ∧ T.prev ∉ Set.range A ∧
      T.next=near P m r ∧ T.front=P ↑m := by
  have big := a.big
  cases r
  · obtain ⟨T,n,f,o,p,b⟩ := segment (a.good.atIndex ↑m).flip m hm.1
    refine ⟨T,n,?_,?_,?_,?_⟩
    · simp [b,endPt,TwentyTwo.flip,atIndex]
    · rw [p]
      have z := a.inner 1 (by decide) (by omega)
      simpa [TwentyTwo.flip,atIndex] using z
    · simp [o,near,TwentyTwo.flip,atIndex,sub_eq_neg_add]
    · simp [f,TwentyTwo.flip,atIndex]
  · obtain ⟨T,n,f,o,p,b⟩ := segment (a.good.atIndex ↑m) (L-m) (by omega)
    refine ⟨T,n,?_,?_,?_,?_⟩
    · simp [b,endPt,atIndex,castDiff hm.2.le]
    · rw [p]
      convert a.inner (L-1) (by omega) (by omega) using 2
      simp only [atIndex,castDiff hm.2.le,castDiff (show 1≤L by omega),Nat.cast_one]
      congr 1
      abel
    · simp [o,near,atIndex,add_comm]
    · simp [f,atIndex]

def pivot (p t : ℕ) (r : Bool) := if r then p+t else p

lemma Run.corner (w : Run P Q L N p q t) (a : OuterArc G A P L) (r s : Bool) :
    P ↑(pivot p t r) = Q ↑(pivot q t r) ∧
      near P (pivot p t r) r ≠ near Q (pivot q t r) s := by
  have bound := w.bounds
  have d (m : ℕ) : P (↑m-1) ≠ P (↑m+1) := (stepSplit a.good _).2.2
  constructor
  · cases r
    · simpa [pivot] using w.together 0 (by omega)
    · simpa [pivot] using w.together t le_rfl
  cases r <;> cases s
  · exact w.lo
  · have h := w.together 1 (by omega)
    change P (↑p-1) ≠ Q (↑q+1)
    rw [← show P (↑p+1) = Q (↑q+1) by simpa using h]
    exact d p
  · have h : P (↑(p+t)-1)=Q (↑(q+t)-1) := by
      simpa only [Nat.cast_add,castDiff (show 1 ≤ t by omega),Nat.cast_one,← add_sub_assoc]
        using w.together (t-1) (by omega)
    simp only [pivot,near,if_true,Bool.false_eq_true,if_false,← h]
    exact (d _).symm
  · simpa only [pivot,near,if_true,Nat.cast_add] using w.hi

lemma Run.test (w : Run P Q L N p q t) (a : OuterArc G A P L) (b : OuterArc G A Q N)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no : ¬cycleGraph 32 ⊑ G) (g : Good G A) (r s : Bool)
    (f : endPt P L r = A i) (e : endPt Q N s = A (i+↑d)) (hd : 0<d ∧ d<22) :
    let z := depth L (pivot p t r) r + depth N (pivot q t r) s
    valid (z+d) ∧ valid (z+(22-d)) := by
  have z := w.bounds
  obtain ⟨S,ns,fs,os,ps,bs⟩ := a.into (pivot p t r) (by unfold pivot; split <;> omega) r
  obtain ⟨T,nt,bt,pt,ot,ft⟩ := b.fromPt (pivot q t r) (by unfold pivot; split <;> omega) s
  obtain ⟨eq,ne⟩ := w.corner a r s
  have st : S.Fits T := ⟨by rw [bs,ft,eq],by rw [ps,ot];exact ne⟩
  simpa only [ns,nt] using triangle hg odd no g S T st (fs.trans f) os (bt.trans e) pt rfl hd
end TwentyTwo.Star
