import DerivedRankHop
import FullTurnCertificateConsumer
namespace FullTurnCertificate
def rankBundleAdj (n : ℕ) (data : RankBundle) (u v : ℕ) : Bool :=
  if hu : u<n then
    (packedNeighborList data.neighbors ⟨u,hu⟩).any (fun w => decide (w.val=v))
  else false
theorem rankBundleAdj_sound {n : ℕ} {es : List (ℕ×ℕ)} {data : RankBundle}
    (hv : RankBundleValid n es data) {u v : ℕ}
    (h : rankBundleAdj n data u v=true) : Edge es u v := by
  unfold rankBundleAdj at h
  split at h
  next hu =>
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h
    have heq : w.val=v := of_decide_eq_true he
    have ha := hv.1 ⟨u,hu⟩ w hw
    change (⟨u,hu⟩ : Fin n)≠w ∧ Edge es u w.val at ha
    exact heq ▸ ha.2
  next _ => contradiction
def extensionAdj (oldAdj : ℕ → ℕ → Bool) (labels : Fin 12 → ℕ) (u v : ℕ) : Bool :=
  oldAdj u v || ((List.ofFn (fun i : Fin 12 => (labels i,labels (i+1)))).any
    (fun e => decide ((e.1=u ∧ e.2=v) ∨ (e.1=v ∧ e.2=u))))
theorem extensionAdj_sound {es : List (ℕ×ℕ)} {oldAdj : ℕ → ℕ → Bool}
    (hs : ∀u v,oldAdj u v=true → Edge es u v)
    (labels : Fin 12 → ℕ) {u v : ℕ} (h : extensionAdj oldAdj labels u v=true) :
    Edge (extensionEdges es labels) u v := by
  simp only [extensionAdj,Bool.or_eq_true] at h
  rcases h with h | h
  · rcases hs u v h with he | he
    · exact Or.inl (List.mem_append_left _ he)
    · exact Or.inr (List.mem_append_left _ he)
  · obtain ⟨e,he,hm⟩ := List.any_eq_true.mp h
    have hh : (e.1=u ∧ e.2=v) ∨ (e.1=v ∧ e.2=u) := of_decide_eq_true hm
    rcases e with ⟨a,b⟩
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (List.mem_append_right _ he)
    · exact Or.inr (List.mem_append_right _ he)
#print axioms rankBundleAdj_sound
#print axioms extensionAdj_sound
end FullTurnCertificate
