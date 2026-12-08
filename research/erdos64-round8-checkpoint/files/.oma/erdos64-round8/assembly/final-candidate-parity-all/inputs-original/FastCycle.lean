import FullTurnCertificateConsumer
namespace FullTurnCertificate
open SimpleGraph

def fastClosedChain (adj : ℕ → ℕ → Bool) (first : ℕ) : ℕ → List ℕ → Bool
  | u,[] => adj u first
  | u,v::rest => adj u v && fastClosedChain adj first v rest

theorem fastClosedChain_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) (first : ℕ) :
    ∀ (u : ℕ) (rest : List ℕ), fastClosedChain adj first u rest=true →
      (u::rest).IsChain (Edge es) ∧
        ∀ h : u::rest≠[], Edge es ((u::rest).getLast h) first := by
  intro u rest
  induction rest generalizing u with
  | nil =>
    intro h
    refine ⟨by simp,?_⟩
    intro hn
    exact adjSound u first h
  | cons v rest ih =>
    intro h
    have hh : adj u v=true ∧ fastClosedChain adj first v rest=true := by
      simpa only [fastClosedChain,Bool.and_eq_true] using h
    obtain ⟨htail,hclose⟩ := ih v hh.2
    refine ⟨List.isChain_cons_cons.mpr ⟨adjSound u v hh.1,htail⟩,?_⟩
    intro hn
    simpa only [List.getLast_cons_cons] using hclose (by simp)

theorem cycleValid_of_closed_chain {es : List (ℕ×ℕ)} {n : ℕ} {c : List ℕ}
    (hlen : c.length=n+3) (hnd : c.Nodup) (hpath : c.IsChain (Edge es))
    (hclose : ∀ h : c≠[], Edge es (c.getLast h) (c.head h)) : CycleValid es n c := by
  refine ⟨hlen,hnd,?_⟩
  intro i
  have hi : i.val<c.length := by have := i.isLt; omega
  have hjlt : (i+1 : Fin (n+3)).val<c.length := by have := (i+1).isLt; omega
  have val : (i+1 : Fin (n+3)).val=(i.val+1)%(n+3) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+3)]
  change Edge es (c.getD i.val 0) (c.getD (i+1).val 0)
  rw [List.getD_eq_getElem c 0 hi,List.getD_eq_getElem c 0 hjlt]
  by_cases inside : i.val+1<c.length
  · have eq : (i+1 : Fin (n+3)).val=i.val+1 :=
      val.trans (Nat.mod_eq_of_lt (by omega))
    simpa only [eq] using hpath.getElem i.val inside
  · have last : i.val=c.length-1 := by omega
    have start : (i+1 : Fin (n+3)).val=0 := by
      rw [val,show i.val+1=n+3 by omega,Nat.mod_self]
    have h := hclose (List.length_pos_iff.mp (by omega))
    simpa only [last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h

end FullTurnCertificate
