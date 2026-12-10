import CoveredEnumeration
/-! Covered-theta3 contact core copied from checked Janus round9 generic
merge/enumeration proofs. Allowed overlap lengths are1,2,3,6, justified by
cubic girth12, no C16, and no clean theta5. No matching, transitivity, or
theta3 exclusion is assumed. Every changed statement is rechecked locally. -/
namespace CoveredContact
open SimpleGraph Function

section Roots
variable {U V : Type*} [DecidableEq U]

/-- The root records exact contact information for every old label in S. -/
def RootExact (f : U → V) (E : Fin 12 → V) (S : Finset U)
    (m : Fin 12 → Option U) : Prop :=
  Recorded S m ∧ ∀ i u, u ∈ S → (E i = f u ↔ m i = some u)

omit [DecidableEq U] in
lemma RootExact.forced {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m : Fin 12 → Option U} (h : RootExact f E S m) {i : Fin 12} {u : U}
    (hi : m i = some u) : E i = f u :=
  (h.2 i u (h.1 i u hi)).mpr hi

omit [DecidableEq U] in
lemma rootExact_fits {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m contact : Fin 12 → Option U} (hc : ExactContacts f E contact)
    (hroot : RootExact f E S m) : Fits contact S m := by
  refine ⟨hroot.1,?_⟩
  intro i u hu
  exact (hc i u).trans (hroot.2 i u hu)

lemma rootExact_of_forced [Fintype U] {f : U → V} {E : Fin 12 → V}
    (hE : Injective E) (m : Fin 12 → Option U)
    (hext : ∀ i u, m i = some u → E i = f u) :
    RootExact f E (assignmentSupport m) m := by
  constructor
  · intro i u hi
    simp only [assignmentSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨i,hi⟩
  · intro i u hu
    simp only [assignmentSupport,Finset.mem_filter,Finset.mem_univ,true_and] at hu
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := hu
      have hij : i=j := hE (hi.trans (hext j u hj).symm)
      simpa only [hij] using hj
    · exact hext i u

/-- Add a known absent old vertex to the root support. This handles an off-face
unused third neighbor without assuming that it is globally fresh. -/
lemma RootExact.insert_absent {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m : Fin 12 → Option U} (h : RootExact f E S m) (z : U)
    (hz : f z ∉ Set.range E) : RootExact f E (insert z S) m := by
  constructor
  · intro i u hi
    exact Finset.mem_insert_of_mem (h.1 i u hi)
  · intro i u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · constructor
      · intro hi
        exact False.elim (hz ⟨i,hi⟩)
      · intro hi
        exact False.elim (hz ⟨i,h.forced hi⟩)
    · exact h.2 i u hu
end Roots

/-- The unused ambient neighbor at a C12 vertex cannot occur elsewhere on that
shortest cycle. This is an induced-C12 consequence of the actual girth bound. -/
lemma unused_neighbor_not_on_cycle {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (E : (cycleGraph 12).Copy G) (i : Fin 12) (w : V)
    (hadj : G.Adj (E i) w) (hnext : w ≠ E (i+1)) (hprev : w ≠ E (i+11)) :
    w ∉ Set.range E := by
  rintro ⟨j,hj⟩
  have ha : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin E i j).mp (by
    rw [hj]
    exact hadj)
  have hfinite : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
  rcases hfinite i j ha with h | h
  · exact hnext (hj.symm.trans (congrArg E h))
  · exact hprev (hj.symm.trans (congrArg E h))

def faceFunctions {U : Type*} {H : SimpleGraph U}
    (faces : List ((cycleGraph 12).Copy H)) : List (Fin 12 → U) :=
  faces.map (fun A => fun i => A i)

lemma faceFunctions_injective {U : Type*} {H : SimpleGraph U}
    (faces : List ((cycleGraph 12).Copy H)) :
    ∀ A ∈ faceFunctions faces, Injective A := by
  intro A hA
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hA
  exact B.injective

lemma actual_faces_overlapPatterns {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (h5 : ¬ DodecagonTheta.CleanTheta G 5)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) :
    ∀ A ∈ faceFunctions faces, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  exact exactContacts_overlapPattern hdeg hmin h16 h5 f E hc B (hnew B hB)

/-- Every actual new shortest cycle appears in the odd-pattern enumeration.
Every pruning function must be separately proved necessary on fitting states. -/
theorem actual_contacts_enumerated {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (h5 : ¬ DodecagonTheta.CleanTheta G 5)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (prune : PartialState U → Bool)
    (hprune : ∀ contact, ExactContacts f E contact →
      ∀ T a, Fits contact T a → prune (T,a)=true) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact) ∈ enumerateStates prune S m (faceFunctions faces) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit := rootExact_fits hc hroot
  refine ⟨contact,hc,hfit,?_⟩
  exact enumerateContacts_complete contact prune (hprune contact hc)
    (faceFunctions faces) (faceFunctions_injective faces)
    (actual_faces_overlapPatterns hdeg hmin h16 h5 f E faces hnew hc) S m hfit hcover

/-- Unpruned version with only graph, face, and exact root hypotheses. -/
theorem actual_contacts_unpruned {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (h5 : ¬ DodecagonTheta.CleanTheta G 5)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact) ∈ enumerateStates (fun _ => true) S m (faceFunctions faces) :=
  actual_contacts_enumerated hdeg hmin h16 h5 f E faces hnew S m hroot hcover
    (fun _ => true) (fun _ _ _ _ _ => rfl)

/-- Forced contacts alone give the required exact root on their own support.
This is the usual caller when every old label lies on the stored C12 faces. -/
theorem actual_contacts_forced_root {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (h5 : ¬ DodecagonTheta.CleanTheta G 5)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (m : Fin 12 → Option U)
    (hext : ∀ i u, m i=some u → E i=f u)
    (hcover : supportAfter (assignmentSupport m) (faceFunctions faces)=Finset.univ) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact (assignmentSupport m) m ∧
      (Finset.univ,contact) ∈ enumerateStates (fun _ => true)
        (assignmentSupport m) m (faceFunctions faces) :=
  actual_contacts_unpruned hdeg hmin h16 h5 f E faces hnew
    (assignmentSupport m) m (rootExact_of_forced E.injective m hext) hcover

#print axioms actual_contacts_enumerated
#print axioms actual_contacts_forced_root
#print axioms unused_neighbor_not_on_cycle
end CoveredContact
