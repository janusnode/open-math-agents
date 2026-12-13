import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R2
import Mathlib

/- By @janusnode. The long-chain method is related to informal team
notes of @soyo174. The mixed turns build on an idea credited to Jonas Jakob
Gebendorfer. Two switches of disjoint return paths handle even girth. -/
/- # Dyadic cycles in cubic vertex-transitive graphs of girth at least 48

A binary frontier supplies flexible routes along shortest cycles. Only
paths to frontier star centers need clearance. A selected child endpoint
lies on the new cycle and thus avoids the old blocks automatically.
A possible late return to the new sector is charged to its closed
neighborhood. We count marked exterior exits via symmetric edge weights
whose row sums double at each nonbacktracking extension.

Two distant contacts and a path switch handle even girth regardless
of bipartiteness. In odd girth, a bounded parity correction suffices.
-/

section

namespace SignedFactor
abbrev Port (n : ℕ) := Fin (2*n)
variable {n : ℕ}
def distance (p q : Port n) : ℕ := min (q-p).val (p-q).val
def arcLength (p q : Port n) (long : Bool) : ℕ :=
  if long then 2*n-distance p q else distance p q
def turn (t : ℕ) : ℕ := if t%2=0 then 1 else 2
end SignedFactor

namespace SignedFactor
theorem distance_bound {n : ℕ} (p q : Port n) : distance p q ≤ n := by
  let : NeZero n := ⟨by have := p.isLt; omega⟩
  unfold distance
  rw [show p-q = -(q-p) by abel, Fin.val_neg]
  split
  · rw [‹q-p=0›, Fin.val_zero]; simp
  · omega
end SignedFactor

/- Variable-length arcs for a cycle of even length. -/
namespace SignedFactor
open SimpleGraph
open Fin.NatCast
variable {n : ℕ} [NeZero n]

theorem next_port (p : Port n) : (cycleGraph (2*n)).Adj p (p+1) := by
  have hn := NeZero.pos n
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n)]

theorem port_adj_iff (p q : Port n) :
    (cycleGraph (2*n)).Adj p q ↔ q = p+1 ∨ q = p-1 := by
  have h := NeZero.pos n
  constructor
  · intro e
    have eq : p-q = 1 ∨ q-p = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n)] using
        cycleGraph_adj'.mp e
    rcases eq with hp|hq
    · right
      rw [← hp, sub_sub_cancel]
    · left
      rw [← hq, add_sub_cancel]
  · rintro (rfl|rfl)
    · exact next_port p
    · have he := (next_port (p-1)).symm
      rw [show p-1+1 = p by abel] at he
      exact he

def forward (p q : Port n) : List (Port n) :=
  List.ofFn fun t : Fin ((q-p).val+1) => p + (t.val : Port n)

theorem forward_head (p q : Port n) : (forward p q).head? = some p := by
  rw [forward, List.ofFn_succ]
  simp

theorem forward_last (p q : Port n) : (forward p q).getLast? = some q := by
  rw [forward, List.ofFn_succ_last]
  simp

theorem forward_simple (p q : Port n) : (forward p q).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j heq
  have hi : i.val < 2*n := by have := (q-p).isLt; omega
  have hj : j.val < 2*n := by have := (q-p).isLt; omega
  have e : (i.val : Port n) = (j.val : Port n) := add_left_cancel heq
  exact Fin.ext (by simpa only [Fin.val_cast_of_lt hi, Fin.val_cast_of_lt hj] using congrArg Fin.val e)

theorem forward_chain (p q : Port n) :
    (forward p q).IsChain (cycleGraph (2*n)).Adj := by
  apply List.isChain_ofFn.mpr
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact next_port _

def arc (p q : Port n) (long : Bool) :=
  if ((q-p).val ≤ (p-q).val) ↔ (long = false) then forward p q
  else (forward q p).reverse

theorem arc_head (p q : Port n) (long : Bool) : (arc p q long).head? = some p := by
  unfold arc
  split <;> simp only [List.head?_reverse,forward_head,forward_last]

theorem arc_last (p q : Port n) (long : Bool) : (arc p q long).getLast? = some q := by
  unfold arc
  split <;> simp only [List.getLast?_reverse,forward_head,forward_last]

theorem arc_nonempty (p q : Port n) (long : Bool) : arc p q long ≠ [] := by
  intro e
  have h := arc_head p q long
  rw [e] at h
  contradiction

theorem arc_nodup (p q : Port n) (long : Bool) : (arc p q long).Nodup := by
  unfold arc
  split <;> simp only [List.nodup_reverse, forward_simple]

theorem arc_chain (p q : Port n) (long : Bool) :
    (arc p q long).IsChain (cycleGraph (2*n)).Adj := by
  unfold arc
  split
  · exact forward_chain _ _
  · apply List.isChain_reverse.mpr
    exact (forward_chain q p).imp (fun _ _ h => h.symm)

theorem arc_short (p q : Port n) :
    (arc p q false).length = distance p q + 1 := by
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,h,forward,distance]
  · simp [arc,h,forward,distance,min_eq_right (le_of_not_ge h)]

theorem arc_length (p q : Port n) (hne : p ≠ q) (long : Bool) :
    (arc p q long).length = arcLength p q long + 1 := by
  cases long
  · exact arc_short p q
  have hneq : q-p ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : (p-q).val = 2*n - (q-p).val := by
    rw [show p-q = -(q-p) by abel, Fin.val_neg, if_neg hneq]
  have hlim := (q-p).isLt
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,arcLength,h,forward,distance]
    omega
  · simp [arc,arcLength,h,forward,distance,min_eq_right (le_of_not_ge h)]
    omega

theorem arc_mem_entry (p q : Port n) (long : Bool) : p ∈ arc p q long :=
  List.mem_of_mem_head? (by rw [arc_head]; rfl)

end SignedFactor

/- Generalization of the circular list and independent arc construction in
janusnode PR245631. The port count is now an arbitrary positive even number. -/
namespace SignedFactor
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

end SignedFactor

/- Arithmetic for unique 2n-cycle factors. The original alternating-turn idea is
attributed to Jonas Jakob Gebendorfer for n=6. This general argument uses the
much longer ring forced separately by counting signed choices of each turn. -/
namespace LargeFactorArithmetic

theorem dyadic_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ k : ℕ, s ≤ 2^k ∧ 2^k < 2*s := by
  let k := Nat.clog 2 s
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : s ≤ 2^k := Nat.le_pow_clog (by decide) s
  have hp : 2^(k-1)<s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  calc
    2^k = 2^(k-1)*2 := by rw [show k=k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    _ < 2*s := by omega

end LargeFactorArithmetic

/- A block has room for two independently flippable arcs. Path lengths
in Routes count vertices, so disjoint paths joined by an edge add. -/
namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Route (G : SimpleGraph V) (S : Finset V) (x y : V) (l : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length+1=l ∧ ∀ z ∈ p.support, z ∈ S

def Near (G : SimpleGraph V) (S : Finset V) (x y : V) (d : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d ∧ ∀ z ∈ p.support, z ∈ S

structure Block (G : SimpleGraph V) (n : ℕ) where
  area : Finset V
  start : V
  stop : V
  size : area.card ≤ 6*n
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 2*n+4
  routes : ∀ x y : ℕ, x ≤ 1 → y ≤ 1 →
    Route G area start stop (base + 2*((n-2)*x + (n-1)*y))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1)+16*(d+2) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Supply (G : SimpleGraph V) (n d : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ 19*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem Route.join [DecidableEq V] {S T : Finset V} {x y z w : V} {l k : ℕ}
    (p : Route G S x y l) (q : Route G T z w k) (h : G.Adj y z)
    (hd : Disjoint S T) : Route G (S ∪ T) x w (l+k) := by
  obtain ⟨a,ha,la,sa⟩ := p
  obtain ⟨b,hb,lb,sb⟩ := q
  refine ⟨a.append (Walk.cons h b),?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons]
    refine List.nodup_append.mpr ⟨ha.support_nodup,hb.support_nodup,?_⟩
    rintro t ht _ ht' rfl
    exact Finset.disjoint_left.mp hd (sa t ht) (sb t ht')
  · rw [Walk.length_append,Walk.length_cons]; omega
  · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
    intro t ht
    exact Finset.mem_union.mpr ((List.mem_append.mp ht).imp (sa t) (sb t))

end FarCycles

section

/- Count ordered endpoint pairs, reserving one position on a path
of prescribed length. The graph may have arbitrary girth. -/
namespace FarCycles.Hit
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem union_bound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    (b : ℕ) (h : ∀ x ∈ S, (f x).card ≤ b) : (S.biUnion f).card ≤ S.card*b :=
  card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

variable [Fintype V] [DecidableRel G.Adj]

/-- Count one arm with a forbidden incoming edge. -/
theorem arm (hd : ∀ x, G.degree x = 3) (d : ℕ) (x b : V) (e : G.Adj x b) :
    ∃ S : Finset V, S.card ≤ 2^d ∧
      ∀ z (p : G.Walk x z), p.IsPath → p.snd ≠ b → p.length = d → z ∈ S := by
  classical
  induction d generalizing x b with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro z p _ _ hl
    cases p with
    | nil => simp
    | cons => simp at hl
  | succ d ih =>
    let U := (G.neighborFinset x).erase b
    have cu : U.card = 2 := by
      unfold U
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),
        card_neighborFinset_eq_degree, hd]
    have ex (y : V) (hy : y ∈ U) := ih y x
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy)).symm
    choose! f small reach using ex
    refine ⟨U.biUnion f,?_,?_⟩
    · have lim := union_bound U f (2^d) small
      rwa [cu,← pow_succ'] at lim
    intro z p hp back len
    cases p with
    | nil => simp at len
    | @cons _ y _ h q =>
      have hy : y ∈ U :=
        mem_erase.mpr ⟨by rw [Walk.snd_cons] at back; exact back,(G.mem_neighborFinset _ _).mpr h⟩
      have nh : q.snd ≠ x := by
        intro eq
        have hm : x ∈ q.support := eq ▸ q.getVert_mem_support 1
        exact (Walk.cons_isPath_iff _ _ |>.mp hp).2 hm
      exact mem_biUnion.mpr ⟨y,hy,reach y hy z q hp.of_cons nh
        (by rw [Walk.length_cons] at len; omega)⟩

end FarCycles.Hit
end

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def LongGirth (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → 2*n ≤ p.length

lemma LongGirth.unique (g : LongGirth G n) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length+q.length < 2*n) : p = q := by
  by_contra h
  obtain ⟨w,_,_,c,hc,hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := g w c hc
  omega

lemma LongGirth.extend (g : LongGirth G n) {u v w : V} (e : G.Adj v w)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length+1 < 2*n) (hne : w ≠ p.penultimate) :
    (p.concat e).IsPath := by
  classical
  apply hp.concat _ e
  intro hmem
  have hm : w ∈ p.reverse.support := by simpa using hmem
  have he : e.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk,SimpleGraph.Walk.isPath_def,G.ne_of_adj e]
  have ht := p.reverse.length_takeUntil_le_length hm
  have neq := g.unique (hp.reverse.takeUntil hm) he (by
    rw [Walk.length_reverse] at ht
    have he' : e.toWalk.length = 1 := rfl
    omega)
  apply hne
  rw [← Walk.snd_reverse, ← Walk.snd_takeUntil e.symm.ne p.reverse hm, neq]
  rfl

/- Two forward choices in the cubic graph. Adapted from the parent
girth split's two_other_neighbors. -/
open scoped Classical in
lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit; cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit; cases bit
    · exact ha.1
    · exact hb.1

variable [Fintype V] [DecidableRel G.Adj]

theorem frontier (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {u w : V} (e : G.Adj u w) (k : ℕ) (hk : k < n) :
    ∃ E : Finset V, E.card = 2^k ∧
      ∀ z ∈ E, ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧ p.length = k := by
  classical
  induction k with
  | zero =>
    refine ⟨{w},by simp,?_⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨Walk.nil,by simp [Walk.isPath_def,e.ne],rfl⟩
  | succ k ih =>
    obtain ⟨E,card,paths⟩ := ih (by omega)
    have ex (x : E) : ∃ p : G.Walk w x.val, (Walk.cons e p).IsPath ∧ p.length = k :=
      paths x.val x.property
    choose p hp len using ex
    have options (x : E) := two_other_neighbors hd (Walk.adj_penultimate
      (p := Walk.cons e (p x)) (Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_cons]; omega)))
    choose f adj back ne using options
    let a := fun z : E × Bool => f z.1 z.2
    let q := fun z : E × Bool => (p z.1).concat (adj z.1 z.2)
    have valid (z : E × Bool) : (Walk.cons e (q z)).IsPath := by
      unfold q
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega) (back _ _)
    have qlen (z : E × Bool) : (q z).length = k+1 := by
      unfold q
      rw [Walk.length_concat,len]
    have inject : Function.Injective a := by
      intro i j eq
      have pre (v : V) (r s : G.Walk w v) (hr : (Walk.cons e r).IsPath)
          (hs : (Walk.cons e s).IsPath) (lr : r.length=k+1) (ls : s.length=k+1) :
          r.penultimate = s.penultimate := congrArg Walk.penultimate
            (g.unique hr.of_cons hs.of_cons (by omega))
      have eq' : (q i).penultimate = (q j).penultimate := by
        have rr := pre (a j) ((q i).copy rfl eq) (q j)
          (by rw [Walk.cons_isPath_iff,Walk.isPath_copy,Walk.support_copy]
              exact (Walk.cons_isPath_iff _ _).mp (valid i))
          (valid j) (by rw [Walk.length_copy]; exact qlen i) (qlen j)
        have pc {v t : V} (r : G.Walk w v) (h : v=t) :
            (r.copy rfl h).penultimate = r.penultimate := by subst t; rfl
        exact (pc _ eq).symm.trans rr
      unfold q at eq'
      rw [Walk.penultimate_concat, Walk.penultimate_concat] at eq'
      have he : i.1 = j.1 := Subtype.ext eq'
      obtain ⟨x,b⟩ := i
      obtain ⟨y,c⟩ := j
      change x = y at he
      subst y
      change f x b = f x c at eq
      cases b <;> cases c
      · rfl
      · exact (ne x eq).elim
      · exact (ne x eq.symm).elim
      · rfl
    refine ⟨Finset.univ.image a,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_bool,card,pow_succ]
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨q i,valid i,qlen i⟩

end FarCycles


namespace FarCycles
open SimpleGraph SignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

lemma around (C : (cycleGraph (2*n)).Copy G) (i j : Port n) (b : Bool)
    (ne : b = true → i ≠ j) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = arcLength i j b ∧
      ∀ v ∈ p.support, v ∈ Set.range C := by
  let A := (arc i j b).map C
  have live : A ≠ [] := by simpa only [A,ne_eq,List.map_eq_nil_iff] using arc_nonempty i j b
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by simp only [A,List.getLast?_map,arc_last,Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj :=
    List.isChain_map_of_isChain C (fun _ _ h => C.toHom.map_rel h) (arc_chain i j b)
  let p := Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    simp only [p,Walk.support_ofSupport]
    exact (arc_nodup i j b).map C.injective
  · simp only [Walk.length_copy, p, Walk.length_ofSupport, A, List.length_map]
    cases b with
    | false => rw [arc_short,Nat.add_sub_cancel]; rfl
    | true => rw [arc_length _ _ (ne rfl),Nat.add_sub_cancel]
  · simp only [Walk.support_copy,p,Walk.support_ofSupport]
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨k,rfl⟩

lemma arc_shortest (C : (cycleGraph (2*n)).Copy G) (i j : Port n) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = distance i j ∧
      ∀ v ∈ p.support, v ∈ Set.range C :=
  around C i j false (by simp)

lemma exterior [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x = 3) (C : (cycleGraph (2*n)).Copy G) (i : Port n) :
    ∃ a, G.Adj (C i) a ∧ a ∉ Set.range C := by
  classical
  by_contra h
  have sub : G.neighborFinset (C i) ⊆ ({C (i+1),C (i-1)} : Finset V) := by
    intro a ha
    have e := (G.mem_neighborFinset _ _).mp ha
    have mem : a ∈ Set.range C := Classical.byContradiction fun nm => h ⟨a,e,nm⟩
    obtain ⟨j,rfl⟩ := mem
    have path : e.toWalk.IsPath := by simp [Adj.toWalk,Walk.isPath_def,e.ne]
    obtain ⟨p,hp,lp,_⟩ := arc_shortest C i j
    have el : e.toWalk.length = 1 := rfl
    have eq := g.unique path hp (by have := distance_bound i j; omega)
    have d : 1 = min (j-i).val (i-j).val := el.symm.trans ((congrArg Walk.length eq).trans lp)
    have edge : (cycleGraph (2*n)).Adj i j := cycleGraph_adj'.mpr (by omega)
    rcases (port_adj_iff i j).mp edge with rfl|rfl <;> simp
  have card := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree,hd] at card
  have lim := Finset.card_insert_le (C (i+1)) ({C (i-1)} : Finset V)
  rw [Finset.card_singleton] at lim
  omega

lemma exit_port (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    ∃ j : Port n, i ≠ j ∧ distance i j = t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨i+a,fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

lemma paste {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  have ex : y ∉ q.support.tail := by
    cases q with
    | nil => simp
    | cons => exact ((Walk.cons_isPath_iff _ _).mp hq).2
  rw [Walk.isPath_def,Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rintro v hv _ hv' rfl
  exact ex ((h v hv (List.mem_of_mem_tail hv')) ▸ hv')

lemma snd_first {x y z : V} (p : G.Walk x y) (q : G.Walk y z) (ne : x ≠ y) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => contradiction
  | cons => simp

end FarCycles



/-
Count pairs of a vertex and a shortest cycle through it. Marking an
entrance fixes a unique exit at prescribed offset, so rejecting a cycle
because of the exit costs one mark per bad vertex of the cycle.
-/
namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

abbrev Ring (G : SimpleGraph V) (n : ℕ) := (cycleGraph (2*n)).Copy G

theorem uniform [Fintype V] (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (C : Ring G n) :
    ∃ (A : V → Finset (Ring G n)) (K : ℕ), 0 < K ∧ (∀ x, (A x).card = K) ∧
      ∀ x D, D ∈ A x ↔ x ∈ Set.range D := by
  classical
  let ev : Ring G n → Port n → V := fun D => D
  let : Finite (Ring G n) := Finite.of_injective ev (fun _ _ h => Copy.ext (congrFun h))
  let : Fintype (Ring G n) := Fintype.ofFinite _
  let A := fun x : V => univ.filter fun D : Ring G n => x ∈ Set.range D
  have mem (x : V) (D : Ring G n) : D ∈ A x ↔ x ∈ Set.range D := by simp [A]
  have le (x y : V) : (A x).card ≤ (A y).card := by
    obtain ⟨g,hg⟩ := ht x y
    let f := fun D : Ring G n => g.toCopy.comp D
    have inj : Function.Injective f := by
      intro D E h
      exact Copy.ext (fun i => g.injective (congrArg (fun P : Ring G n => P i) h))
    have sub : (A x).image f ⊆ A y := by
      intro D h
      obtain ⟨E,hE,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := (mem _ _).mp hE
      exact (mem _ _).mpr ⟨i,(congrArg g hi).trans hg⟩
    simpa only [card_image_of_injective _ inj] using card_le_card sub
  exact ⟨A, (A (C 0)).card, card_pos.mpr ⟨C,(mem _ _).mpr ⟨0,rfl⟩⟩,
    fun x => le_antisymm (le x _) (le _ x), mem⟩

theorem reverse_count {α : Type} [DecidableEq α] (X Y : Finset α) (h : X.card=Y.card) :
    (X \ Y).card = (Y \ X).card := by
  have e := card_sdiff_add_card X Y
  rw [union_comm] at e
  have e' := card_sdiff_add_card Y X
  omega

end FarCycles.Star


/- Stars at the last two levels of a binary frontier. -/
namespace FarCycles.Star
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}

structure Fan (e : G.Adj u w) (d : ℕ) (I : Type) where
  point : I → Option Bool → V
  walk : ∀ i j, G.Walk w (point i j)
  valid : ∀ i j, (Walk.cons e (walk i j)).IsPath
  length : ∀ i j, (walk i j).length = match j with | none => d-1 | some _ => d
  parent : ∀ i j, (walk i (some j)).penultimate = point i none
  all : ∀ i v, G.Adj (point i none) v →
    v=(walk i none).penultimate ∨ v=point i (some true) ∨ v=point i (some false)
  inject : Function.Injective (Function.uncurry point)
  sub : ∀ i j z, z ∈ (walk i (some j)).support → z ≠ point i (some j) →
    z ∈ (walk i none).support

theorem same {x y : V} {p : G.Walk w x} {q : G.Walk w y} (g : LongGirth G n)
    (hp : p.IsPath) (hq : q.IsPath) (l : p.length+q.length < 2*n) (h : x=y) :
    p.length = q.length ∧ p.penultimate = q.penultimate := by
  subst y
  rw [g.unique hp hq l]
  exact ⟨rfl,rfl⟩

theorem cover [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    {v x y z : V} (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hyx : y≠x) (hzx : z≠x) (hyz : y≠z) :
    ∀ t, G.Adj v t → t=x ∨ t=y ∨ t=z := by
  classical
  have he : ({x,y,z} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro t h
      simp only [mem_insert,mem_singleton] at h
      rw [G.mem_neighborFinset]
      rcases h with rfl|rfl|rfl <;> assumption
    rw [card_neighborFinset_eq_degree,hd]
    simp [Ne.symm hyx,Ne.symm hzx,hyz]
  intro t ht
  have h := (G.mem_neighborFinset v t).mpr ht
  rw [← he] at h
  simpa using h

theorem stars [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n)
    (hd : ∀ x, G.degree x = 3) (e : G.Adj u w) (lo : 2 ≤ d) (hi : d < n) :
    ∃ E : Finset V, E.card = 2^(d-1) ∧ Nonempty (Fan e d E) := by
  classical
  obtain ⟨E,card,paths⟩ := frontier g hd e (d-1) (by omega)
  have ex (i : E) : ∃ p : G.Walk w i.val, (Walk.cons e p).IsPath ∧ p.length = d-1 :=
    paths i.val i.property
  choose p hp len using ex
  have live (i : E) : ¬ (p i).Nil := Walk.not_nil_iff_lt_length.mpr (by rw [len]; omega)
  have options (i : E) := two_other_neighbors hd (Walk.adj_penultimate (live i))
  choose f adj back ne using options
  let a : E → Option Bool → V := fun i o => Option.elim o i.val (f i)
  let q : ∀ i j, G.Walk w (a i j) := fun i j =>
    match j with
    | none => p i
    | some b => (p i).concat (adj i b)
  have valid (i : E) (j : Option Bool) : (Walk.cons e (q i j)).IsPath := by
    cases j with
    | none => exact hp _
    | some b =>
      change (Walk.cons e ((p i).concat (adj i b))).IsPath
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega)
        (by rw [Walk.penultimate_cons_of_not_nil _ _ (live i)]; exact back i b)
  have lq (i : E) (j : Option Bool) :
      (q i j).length = match j with | none => d-1 | some _ => d := by
    cases j with
    | none => exact len _
    | some b =>
      change ((p i).concat (adj i b)).length=d
      rw [Walk.length_concat,len]; omega
  have prev (i : E) (j : Bool) : (q i (some j)).penultimate = a i none :=
    Walk.penultimate_concat _ _
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    change a i b = a j c at h
    have bound (x : E) (y : Option Bool) : (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp
    obtain ⟨l,hp'⟩ := same g (valid i b).of_cons (valid j c).of_cons
      (by have := bound i b; have := bound j c; omega) h
    rw [lq,lq] at l
    cases b with
    | none =>
      cases c with
      | none => exact Prod.ext (Subtype.ext h) rfl
      | some c => simp only at l; omega
    | some b =>
      cases c with
      | none => simp only at l; omega
      | some c =>
        rw [prev,prev] at hp'
        obtain rfl : i=j := Subtype.ext hp'
        change f i b = f i c at h
        cases b <;> cases c
        · rfl
        · exact (ne i h).elim
        · exact (ne i h.symm).elim
        · rfl
  · intro i j z h ne
    change z ∈ ((p i).concat (adj i j)).support at h
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at h
    exact h.resolve_right ne

end FarCycles.Star

/- Each shortest cycle at a vertex chooses exactly one exterior edge.
In a transitive graph the corresponding edge weights are symmetric.
The nonbacktracking extension of such weights doubles every row sum. -/
namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem exterior_unique [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (D : Ring G n) {v : V} (hv : v ∈ Set.range D) :
    ∃ y ∈ G.neighborFinset v, y ∉ Set.range D ∧
      ∀ z ∈ G.neighborFinset v, z ≠ y → z ∈ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨y,hy,miss⟩ := exterior g hn hd D i
  have ne : i-1 ≠ i+1 := by
    simp only [ne_eq,sub_eq_iff_eq_add,add_assoc i,left_eq_add]
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n),
      Nat.mod_eq_of_lt (by omega : 1+1 < 2*n)] at he
    omega
  have left := D.toHom.map_rel ((port_adj_iff i (i-1)).mpr (Or.inr rfl))
  have right := D.toHom.map_rel (next_port i)
  have all := cover hd hy left right (fun h => miss ⟨_,h⟩) (fun h => miss ⟨_,h⟩)
    (D.injective.ne ne)
  refine ⟨y,(G.mem_neighborFinset _ _).mpr hy,miss,?_⟩
  intro z hz h
  rcases all z ((G.mem_neighborFinset _ _).mp hz) with eq|rfl|rfl
  · contradiction
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (w : V → V → ℕ) : Prop :=
  (∀ x y, G.Adj x y → w x y = w y x) ∧
  ∀ v, ∑ y ∈ G.neighborFinset v, w y v = K

theorem initial [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) :
    Balanced G K (fun y v => (A y \ A v).card) := by
  have sym (x y : V) : (A x \ A y).card = (A y \ A x).card :=
    reverse_count _ _ ((size _).trans (size _).symm)
  refine ⟨fun x y _ => sym x y,?_⟩
  intro v
  have row (D : Ring G n) (hD : D ∈ A v) :
      ∑ y ∈ G.neighborFinset v, (if D ∉ A y then 1 else 0 : ℕ) = 1 := by
    obtain ⟨y,hy,miss,rest⟩ := exterior_unique g hn hd D ((mem _ _).mp hD)
    rw [sum_eq_single_of_mem y hy]
    · exact if_pos (fun h => miss ((mem _ _).mp h))
    · exact fun z hz h => if_neg (not_not.mpr ((mem _ _).mpr (rest z hz h)))
  calc
    _ = ∑ y ∈ G.neighborFinset v, ∑ D ∈ A v, (if D ∉ A y then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro y _
      change (A y \ A v).card = _
      rw [sym, sum_boole]
      congr 1
      ext D
      simp
    _ = ∑ D ∈ A v, 1 := by
      rw [sum_comm]
      exact sum_congr rfl row
    _ = K := by simp [size]

theorem double (hd : ∀ x, G.degree x=3) {w : V → V → ℕ} (h : Balanced G K w) :
    Balanced G (K*2) (fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v) := by
  let u := fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v
  have eq (v b : V) (e : G.Adj v b) : u v b + w b v = K :=
    (sum_erase_add _ (fun y => w y v) ((G.mem_neighborFinset v b).mpr e)).trans (h.2 v)
  have sym (v b : V) (e : G.Adj v b) : u v b = u b v := by
    have h1 := eq v b e
    have h2 := eq b v e.symm
    rw [h.1 _ _ e] at h2
    omega
  refine ⟨sym,?_⟩
  intro v
  have sum : (∑ y ∈ G.neighborFinset v, u y v) + (∑ y ∈ G.neighborFinset v, w y v) =
      ∑ _ ∈ G.neighborFinset v, K := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have e := (G.mem_neighborFinset _ _).mp hb
    rw [sym _ _ e.symm,eq _ _ e]
  rw [h.2,sum_const,card_neighborFinset_eq_degree,hd,smul_eq_mul] at sum
  change ∑ y ∈ G.neighborFinset v, u y v = K*2
  omega

end FarCycles.Star

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

/-- Count possible starting marks, looking back across a specified
incoming edge at the end of the path. -/
theorem rear [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (k : ℕ) :
    ∃ w : V → V → ℕ, Balanced G (K*2^k) w ∧
      ∀ y v (e : G.Adj y v), ∃ S : Finset (V × Ring G n), S.card ≤ w y v ∧
        ∀ x (D : Ring G n) (q : G.Walk x y), (q.concat e).IsPath → q.length = k →
          x ∈ Set.range D → (q.concat e).snd ∉ Set.range D → (x,D) ∈ S := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨_,initial g hn hd A size mem,?_⟩
    intro y v e
    refine ⟨(A y \ A v).image (Prod.mk y),card_image_le,?_⟩
    intro x D q _ l here out
    cases q with
    | nil =>
      have miss : v ∉ Set.range D := out
      exact mem_image.mpr ⟨D,mem_sdiff.mpr ⟨(mem _ _).mpr here,fun h => miss ((mem _ _).mp h)⟩,rfl⟩
    | cons => simp at l
  | succ k ih =>
    obtain ⟨w,hw,reach⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨_,double hd hw,?_⟩
    intro y v e
    let U := (G.neighborFinset y).erase v
    have ex (a : V) (ha : a ∈ U) := reach a y
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase ha)).symm
    choose! f bound use using ex
    refine ⟨U.biUnion f,card_biUnion_le.trans (sum_le_sum bound),?_⟩
    intro x D q hp len here out
    have live : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    obtain ⟨hq,notin⟩ := (Walk.concat_isPath_iff e).mp hp
    have adj := q.adj_penultimate live
    have hm : q.penultimate ∈ U := mem_erase.mpr
      ⟨fun h => notin (h ▸ (show q.penultimate ∈ q.support from q.getVert_mem_support _)),
        (G.mem_neighborFinset _ _).mpr adj.symm⟩
    rw [Walk.concat_eq_append,snd_first _ _ (fun h => live (hq.nil_iff_eq.mpr h))] at out
    refine mem_biUnion.mpr ⟨q.penultimate,hm,use _ hm x D q.dropLast ?_ ?_ here ?_⟩
    · rwa [Walk.concat_dropLast]
    · rw [Walk.length_dropLast,len,Nat.add_sub_cancel]
    · rwa [Walk.concat_dropLast]

/-- Charge a fixed marked vertex v at a positive position i+1 of the
path. The initial edge must be exterior to the given cycle D. -/
theorem marked [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L i : ℕ) (hi : i ≤ L) (v : V) :
    ∃ S : Finset ((V × Ring G n) × V), S.card ≤ K*2^L ∧
      ∀ x z (D : Ring G n) (p : G.Walk x v) (r : G.Walk v z), (p.append r).IsPath →
      p.length = i+1 → r.length = L-i → x ∈ Set.range D → p.snd ∉ Set.range D →
        ((x,D),z) ∈ S := by
  obtain ⟨w,hw,back⟩ := rear g hn hd A size mem i
  let U := G.neighborFinset v
  have left (a : V) (ha : a ∈ U) := back a v ((G.mem_neighborFinset _ _).mp ha).symm
  have right (a : V) (ha : a ∈ U) := Hit.arm hd (L-i) v a ((G.mem_neighborFinset _ _).mp ha)
  choose! X smallX reachX using left
  choose! Z smallZ reachZ using right
  let f := fun a => X a ×ˢ Z a
  refine ⟨U.biUnion f,?_,?_⟩
  · have bnd (a : V) (ha : a ∈ U) : (f a).card ≤ w a v * 2^(L-i) := by
      unfold f
      rw [card_product]
      exact Nat.mul_le_mul (smallX _ ha) (smallZ _ ha)
    have lim := (card_biUnion_le (s:=U) (t:=f)).trans (sum_le_sum bnd)
    rw [← sum_mul,show (∑ a ∈ U, w a v) = K*2^i from hw.2 v,
      mul_assoc,← pow_add,Nat.add_sub_of_le hi] at lim
    exact lim
  intro x z D p r hp lp lr here out
  have live : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have adj := p.adj_penultimate live
  have h := (G.mem_neighborFinset _ _).mpr adj.symm
  have ne : r.snd ≠ p.penultimate := by
    intro eq
    have hm : p.penultimate ∈ r.support := eq ▸ r.getVert_mem_support 1
    exact hp.ne_of_mem_support_of_append adj.ne (p.getVert_mem_support _) hm rfl
  refine mem_biUnion.mpr ⟨_,h,mem_product.mpr ⟨reachX _ h x D p.dropLast ?_ ?_ here ?_,
    reachZ _ h z r hp.of_append_right ne lr⟩⟩
  · rw [Walk.concat_dropLast]; exact hp.of_append_left
  · rw [Walk.length_dropLast,lp,Nat.add_sub_cancel]
  · rwa [Walk.concat_dropLast]

end FarCycles.Star

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem blocked [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L : ℕ) (F : Finset V) :
    ∃ R : Finset ((V × Ring G n) × V), R.card ≤ F.card*(L+1)*K*2^L ∧
      ∀ x y z (D : Ring G n) (e : G.Adj x y) (p : G.Walk y z),
        (Walk.cons e p).IsPath → p.length=L → x ∈ Set.range D → y ∉ Set.range D →
        (∃ v ∈ p.support, v∈F) → ((x,D),z)∈R := by
  have ex (v : V) (i : ℕ) (hi : i ∈ range (L+1)) :=
    marked g hn hd A size mem L i (Nat.le_of_lt_succ (mem_range.mp hi)) v
  choose! f small reach using ex
  let all := fun v => (range (L+1)).biUnion (f v)
  have num (v : V) : (all v).card ≤ (L+1)*(K*2^L) := by
    have lim := Hit.union_bound _ _ _ (small v)
    rwa [card_range] at lim
  refine ⟨F.biUnion all,?_,?_⟩
  · exact (Hit.union_bound F all _ (fun v _ => num v)).trans_eq (by ring)
  rintro x y z D e p hp len here out ⟨v,hv,hF⟩
  obtain ⟨q,r,_,_,rfl⟩ := hp.of_cons.mem_support_iff_exists_append.mp hv
  rw [Walk.length_append] at len
  have hi : q.length ∈ range (L+1) := mem_range.mpr (by omega)
  refine mem_biUnion.mpr ⟨v,hF,mem_biUnion.mpr
    ⟨q.length,hi,reach v _ hi x z D (Walk.cons e q) r hp ?_ (by omega) here (by rwa [Walk.snd_cons])⟩⟩
  exact Walk.length_cons _ _

/-- A counting form of Markov's inequality for finite relations. -/
theorem rows {X : Type} (r : Finset (X × V)) (k : ℕ) :
    ∃ U : Finset X, U.card*k ≤ r.card ∧ ∀ x ∉ U,
      ∃ Z : Finset V, Z.card ≤ k ∧ ∀ z, (x,z) ∈ r → z ∈ Z := by
  let row := fun (x : X) => univ.filter fun z => (x,z) ∈ r
  have mem (x : X) (z : V) : z ∈ row x ↔ (x,z) ∈ r := by simp [row]
  let U := (r.image Prod.fst).filter fun x => k < (row x).card
  let P := U.sigma row
  have sub (p : P) : (p.val.1,p.val.2) ∈ r :=
    (mem _ _).mp (mem_sigma.mp p.property).2
  let f : P → r := fun p => ⟨_,sub p⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have eq : (x,y) = (x',y') := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have low : U.card*k ≤ P.card := by
    unfold P
    rw [card_sigma]
    simpa using (sum_le_sum (s := U) (f := fun _ => k) (g := fun x => (row x).card)
      fun _ hx => (mem_filter.mp hx).2.le)
  refine ⟨U,low.trans le,?_⟩
  intro x hx
  refine ⟨row x,le_of_not_gt ?_,fun z => (mem x z).mpr⟩
  intro h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt h)
  exact hx (mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),(mem _ _).mp hz,rfl⟩,h⟩)

theorem sparse [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (d : ℕ) (big : 2 ≤ d) (F : Finset V) :
    ∃ U : Finset (V × Ring G n), U.card ≤ F.card*(d+1)*2*K ∧
      ∀ (D : Ring G n) i, (D i,D) ∉ U → ∀ a ∉ Set.range D, Fresh G d (D i) a F := by
  obtain ⟨R,lim,hits⟩ := blocked g hn hd A size mem d F
  obtain ⟨U,cu,ready⟩ := rows R (2^(d-1))
  refine ⟨U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(d-1) by positivity)
    apply (cu.trans lim).trans
    rw [show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]]
    exact le_of_eq (by ring)
  intro D i live a ha
  obtain ⟨Z,sz,reach⟩ := ready _ live
  exact ⟨Z,sz,fun z p e hp len h => reach z (hits _ _ _ D e p hp len ⟨i,rfl⟩ ha h)⟩

end FarCycles.Star

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

theorem obstruction (A : V → Finset (Ring G n)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) (U : Finset (V × Ring G n)) (t : Port n) :
    ∃ B : Finset (V × Ring G n), B.card ≤ U.card+F.card*(2*n)*K ∧
      ∀ (D : Ring G n) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : Ring G n) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : Ring G n => univ.image fun i => (D i,D)
  let whole := fun x => (A x).biUnion allMarks

  have a (D : Ring G n) : (allMarks D).card ≤ 2*n := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  have w (x : V) : (whole x).card ≤ K*(2*n) := by
    rw [← size x]
    exact Hit.union_bound (A x) allMarks _ (fun D _ => a D)
  refine ⟨marks ∪ F.biUnion whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := Hit.union_bound F whole _ (fun v _ => w v)
    exact (card_union_le _ _).trans ((Nat.add_le_add cU cF).trans_eq (by ring))
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr
      ⟨D,live _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩)

end FarCycles.Star
namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
variable {V I : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

/-- Each star has three possible entrances, its center and its two
children. The entrance must have its incoming neighbor outside the cycle.
At least one unit of mass is available per star, in units of the number
of labelled cycles containing any one vertex. -/
theorem select [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (Ring G n)) {K : ℕ} (size : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (a b : I → Option Bool → V) (inj : Function.Injective (Function.uncurry a))
    (parent : ∀ i j, b i (some j) = a i none)
    (all : ∀ i v, G.Adj (a i none) v →
      v=b i none ∨ v=a i (some true) ∨ v=a i (some false))
    (F : Finset V) (U : Finset (V × Ring G n)) (t : Port n) (budget : U.card + F.card*(2*n)*K < Fintype.card I*K) :
    ∃ (i : I) (j : Option Bool) (D : Ring G n) (k : Port n),
      a i j = D k ∧ b i j ∉ Set.range D ∧ (D (k+t),D) ∉ U ∧ ∀ l, D l ∉ F := by
  classical
  obtain ⟨B,small,charge⟩ := obstruction A size mem F U t
  let use := fun z : I × Option Bool => A (a z.1 z.2) \ A (b z.1 z.2)
  have lower (i : I) : K ≤ ∑ j : Option Bool, (use (i,j)).card := by
    let X := A (a i none)
    have sub : X ⊆ use (i,none) ∪
        ((X \ A (a i (some true))) ∪ (X \ A (a i (some false)))) := by
      intro D hD
      obtain ⟨k,hk⟩ := (mem _ _).mp hD
      obtain ⟨v,hv,miss⟩ := exterior g hn hd D k
      have no : D ∉ A v := fun h => miss ((mem _ _).mp h)
      rw [hk] at hv
      rcases all i v hv with rfl|rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hD,no⟩))
    have sym (j : Bool) : (X \ A (a i (some j))).card = (use (i,some j)).card := by
      simp only [use,parent]
      exact reverse_count _ _ ((size _).trans (size _).symm)
    rw [Fintype.sum_option,Fintype.sum_bool]
    have lim := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [sym true,sym false,show X.card=K from size _] at lim
    exact lim
  by_contra noneGood
  have inside (z : I × Option Bool) (D : Ring G n) (h : D ∈ use z) :
      (a z.1 z.2,D) ∈ B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨k,hk⟩ := (mem _ _).mp h1
    rw [← hk]
    apply charge
    by_contra! bad
    exact noneGood ⟨z.1,z.2,D,k,hk.symm,fun hit => h2 ((mem _ _).mpr hit),bad⟩
  let f : (Σ z, ↥(use z)) → ↥B := fun p =>
    ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨z,⟨D,h⟩⟩ ⟨w,⟨E,k⟩⟩ eq
    have he : (a z.1 z.2,D) = (a w.1 w.2,E) := congrArg Subtype.val eq
    have hw : z=w := inj (Prod.mk.inj he).1
    have hD : D=E := (Prod.mk.inj he).2
    subst w E
    rfl
  have lim := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe,Fintype.sum_prod_type] at lim
  simp only [Fintype.card_coe] at lim
  have low : Fintype.card I * K ≤ B.card := by
    apply le_trans _ lim
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => lower i))
  exact not_lt_of_ge (low.trans small) budget

end FarCycles.Star

end

section

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (safe : Clear G d u w F) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + 2^(d-1)+16*(d+2) ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  obtain ⟨B,lim,blocked⟩ := safe
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    have he : (i.val,(none : Option Bool)) = (j.val,none) := T.inject hev
    exact Subtype.ext (Prod.mk.inj he).1
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have split : Y.card+X.card = Fintype.card I :=
    (card_sdiff_add_card_eq_card (subset_univ X)).trans card_univ
  refine ⟨X,by omega,?_⟩
  intro i hi j z hz ne badZ
  have center : z ∈ (T.walk i none).support := by
    cases j with
    | none => exact hz
    | some b => exact T.sub i b z hz ne
  exact (mem_filter.mp hi).2 (blocked _ _ e (T.valid i none)
    (by rw [T.length]; simp) ⟨z,center,badZ⟩)

variable [NeZero n]

/-- An incoming edge exterior to a shortest cycle ensures first contact.
Any earlier hit gives another short path from the contact along the cycle. -/
theorem first (g : LongGirth G n) (D : Ring G n) {x : V} (hx : x ∈ Set.range D)
    (p : G.Walk w x) (hp : p.IsPath) (lp : p.length < n)
    (out : p.penultimate ∉ Set.range D) :
    ∀ z ∈ p.support, z ∈ Set.range D → z = x := by
  classical
  obtain ⟨i,rfl⟩ := hx
  rintro _ hz ⟨j,rfl⟩
  by_contra ne
  have h : D j ∈ p.reverse.support := by simpa using hz
  obtain ⟨q,hq,lq,ins⟩ := arc_shortest D i j
  have ht := p.reverse.length_takeUntil_le_length h
  rw [Walk.length_reverse] at ht
  have eq := g.unique (hp.reverse.takeUntil h) hq (by have := distance_bound i j; omega)
  apply out
  rw [← Walk.snd_reverse,← Walk.snd_takeUntil ne p.reverse h,eq]
  exact ins _ (q.getVert_mem_support 1)

theorem shift (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    i ≠ i+(t : Port n) ∧ distance i (i+(t : Port n))=t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  change distance i (i+a) = t
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : Ring G n)
    (big : 23 ≤ n) (eq : d+2=n) (edge : G.Adj u w) (F : Finset V)
    (budget : F.card*((d+1)*2+2*n) + 16*(d+2) < 2^(d-1))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : Ring G n) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  have size : F.card*((d+1)*2+2*n) < Fintype.card X := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    omega
  obtain ⟨A,K,pos,sz,mem⟩ := uniform ht C
  obtain ⟨U,cu,ready⟩ := sparse g (by omega) hd A sz mem d (by omega) F
  have overall : U.card+F.card*(2*n)*K < Fintype.card X*K := by
    apply lt_of_le_of_lt (Nat.add_le_add_right cu _)
    exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right size pos)
  let a := fun (i : X) j => T.point i.val j
  let b := fun (i : X) j => (T.walk i.val j).penultimate
  have inj : Function.Injective (Function.uncurry a) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : (i.val,j)=(k.val,l) := T.inject h
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
  obtain ⟨i,j,D,k,he,out,good,avoid⟩ :=
    select g (by omega) hd A sz mem a b inj (fun i => T.parent i.val) (fun i => T.all i.val)
      F U (t : Port n) overall
  let p := T.walk i.val j
  have hp : p.IsPath := (T.valid i.val j).of_cons
  have lp : p.length ≤ d+1 := by
    unfold p
    rw [T.length]
    cases j <;> simp
  have fresh := first g D ⟨k,he.symm⟩ p hp (by omega) out
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D,k,k+(t : Port n),p.copy rfl he,?_,?_,?_,?_,avoid,ne,dt,ready D _ good⟩
  · rwa [Walk.isPath_copy]
  · rwa [Walk.length_copy]
  · rw [Walk.support_copy]
    intro z hz
    by_cases h : z=T.point i.val j
    · rw [h,show T.point i.val j = D k from he]
      exact avoid k
    exact free _ i.property j z hz h
  · rw [Walk.support_copy]
    exact fun z hz hm => (fresh z hz hm).trans he

end FarCycles.Star
end

section

/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace FarCycles
open SimpleGraph SignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+3) ∧
      p.snd ∈ Set.range C ∧ ∀ z ∈ p.support, z ∈ Set.range C ∨ z ∈ q.support := by
  classical
  rcases hv with ⟨k,rfl⟩ | mem
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j k
    refine ⟨p,hp,by have := distance_bound j k; omega,?_,fun z hz => Or.inl (ins z hz)⟩
    exact ins _ (p.getVert_mem_support 1)
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j i
    have vm : v ∈ q.reverse.support := by simpa using mem
    let r := q.reverse.takeUntil v vm
    have sub (z : V) (hz : z ∈ r.support) : z ∈ q.support := by
      simpa using q.reverse.support_takeUntil_subset_support vm hz
    have bound : r.length ≤ q.length := by
      simpa only [Walk.length_reverse] using q.reverse.length_takeUntil_le_length vm
    refine ⟨p.append r,paste hp (hq.reverse.takeUntil vm)
      (fun z h h' => touch z (sub z h') (ins z h)),?_,?_,?_⟩
    · rw [Walk.length_append]; have := (show distance j i = distance i j by simp [distance,min_comm]); omega
    · rw [snd_first p r (C.injective.ne ne)]
      exact ins _ (p.getVert_mem_support 1)
    · intro z hz
      exact ((Walk.mem_support_append_iff p r).mp hz).imp (ins z) (sub z)

/-- If an exit returns to its own sector at this greater depth,
the endpoint is in that sector or one step away. Charge its entire
closed neighborhood to the clearance allowance. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d+2=n) {w : V}
    (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 4*(d+2))
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  let nbr := fun v => insert v (G.neighborFinset v)
  have bnd (v : V) : (nbr v).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    rw [card_neighborFinset_eq_degree,hd]
  have one {v z : V} (p : G.Walk v z) (h : p.length ≤ 1) : z ∈ nbr v := by
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons e p =>
      cases p with
      | nil => exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e)
      | cons => simp at h
  have cap := Hit.union_bound A nbr _ (fun x _ => bnd x)
  refine ⟨B ∪ A.biUnion nbr,(Finset.card_union_le _ _).trans (by omega),?_⟩
  rintro z p e hp len ⟨v,hv,hT⟩
  rcases sub v hT with inside|bad
  · obtain ⟨r,hr,lr,snd,_⟩ := returns C ne dt q hq lq touch v inside
    let s := p.takeUntil v hv
    have ls : s.length ≤ p.length := p.length_takeUntil_le_length hv
    have hs : (Walk.cons e s).IsPath := (hp.of_cons.takeUntil hv).cons
      (fun h => ((Walk.cons_isPath_iff _ _).mp hp).2 (p.support_takeUntil_subset_support hv h))
    have long : 2*n ≤ (Walk.cons e s).length+r.length := by
      apply le_of_not_gt
      intro h
      have same := g.unique hs hr h
      rw [← same,Walk.snd_cons] at snd
      exact outside snd
    have split : s.length+(p.dropUntil v hv).length=p.length := by
      rw [← Walk.length_append]
      exact congrArg Walk.length (p.take_spec hv)
    rw [Walk.length_cons] at long
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,cover _ inside,one (p.dropUntil v hv) (by omega)⟩)
  · exact Finset.mem_union_left _ (miss _ p e hp len ⟨v,hv,bad⟩)

lemma variations {w : V} (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : i ≠ j)
    (q : G.Walk w (C i)) (hq : q.IsPath)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (A : Finset V) (subset : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (t : ℕ) (ht : distance i j = t) (x : ℕ) (hx : x ≤ 1) :
    Route G A w (C j) (q.length+t+1+2*((n-t)*x)) := by
  obtain ⟨p,hp,lp,ins⟩ := around C i j (decide (x=1)) (fun _ => ne)
  refine ⟨q.append p,paste hq hp (fun z hm h => touch z hm (ins z h)),?_,?_⟩
  · rw [Walk.length_append,lp,arcLength,ht]
    have := distance_bound i j
    interval_cases x <;> simp
    omega
  · intro z hz
    exact subset _ (((Walk.mem_support_append_iff q p).mp hz).symm.imp (ins _) id)

end FarCycles

namespace FarCycles
open SimpleGraph SignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

structure Sector (G : SimpleGraph V) (n d t : ℕ) (w : V) where
  area : Finset V
  stop : V
  size : area.card ≤ 3*n
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n)
  toStop : ∀ v ∈ area, Near G area v stop (2*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+4
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + 2*((n-t)*x))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : (cycleGraph (2*n)).Copy G)
    (big : 23 ≤ n) (eq : d+2=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card*((d+1)*2+2*n) + 16*(d+2) < 2^(d-1))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd ht C big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Near.weaken {S T : Finset V} {x y : V} {a b : ℕ}
    (p : Near G S x y a) (sub : S ⊆ T) (le : a ≤ b) : Near G T x y b := by
  obtain ⟨p,l,h⟩ := p
  exact ⟨p,l.trans le,fun z hz => sub (h z hz)⟩

lemma Near.cross [DecidableEq V] {S T : Finset V} {x y z w : V} {a b c : ℕ}
    (p : Near G S x y a) (q : Near G T z w b) (e : G.Adj y z)
    (le : a+b+1 ≤ c) : Near G (S ∪ T) x w c := by
  obtain ⟨p,lp,hp⟩ := p
  obtain ⟨q,lq,hq⟩ := q
  refine ⟨p.append (Walk.cons e q),by rw [Walk.length_append,Walk.length_cons]; omega,?_⟩
  rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  exact fun v hv => Finset.mem_union.mpr ((List.mem_append.mp hv).imp (hp v) (hq v))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

def Rich (G : SimpleGraph V) (n d cap : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : (cycleGraph (2*n)).Copy G)
    (big : 23 ≤ n) (eq : d+2=n) (cap : ℕ)
    (room : (cap*n*n+3*n)*((d+1)*2+2*n) + 16*(d+2) < 2^(d-1)) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n) : f*((d+1)*2+2*n) + 16*(d+2) < 2^(d-1) :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) room
  obtain ⟨S,a,h,hs,next⟩ := sector g hd ht C big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := sector g hd ht C big eq h (S.area ∪ F) (lim _ sz2)
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+2*((n-2)*x+(n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+2*((n-2)*x+(n-1)*y) =
      S.base+2*((n-2)*x)+(T.base+2*((n-1)*y)) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end FarCycles
end

section

namespace FarCycles

def reachCap (n : ℕ) := if n≤25 then 37 else 49
def span (n : ℕ) := if n≤25 then 3*n else 4*n
abbrev Plenty {V : Type} (G : SimpleGraph V) (n d : ℕ) := Rich G n d (reachCap n)

theorem plenty_room {n d : ℕ} (hn : 24 ≤ n) (eq : d+2=n) :
    (reachCap n*n*n+3*n)*((d+1)*2+2*n)+16*(d+2) < 2^(d-1) := by
  by_cases h : n ≤ 25
  · have l : 22 ≤ d := by omega
    have r : d ≤ 23 := by omega
    interval_cases d <;> rw [← eq] <;> norm_num [reachCap]
  let K (k : ℕ) := (49*k*k+3*k)*(4*k)+16*k
  have grow (k : ℕ) (hk : 26 ≤ k) : K k < 2^(k-3) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [K]
    | succ k hk ih =>
      have scale : K (k+1) ≤ K k * 2 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
        rw [hz]
        unfold K
        ring_nf
        omega
      rw [show k+1-3=k-3+1 by omega,pow_succ]
      exact scale.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))
  rw [reachCap,if_neg h,show d-1=n-3 by omega,eq]
  exact lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (by omega : (d+1)*2+2*n ≤ 4*n)) _) (grow n (by omega))

theorem cap_covers {n : ℕ} (hn : 24 ≤ n) :
    6*n*span n + (6*n*span n + 6*n) ≤ reachCap n*n*n := by
  unfold span reachCap
  split <;> nlinarith

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}
lemma trim_to {a b : V} (S : Set V) (hb : b ∈ S) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ x ∈ S, ∃ q : G.Walk a x, q.IsPath ∧ q.length ≤ p.length ∧
      q.support ⊆ p.support ∧ ∀ y ∈ q.support, y ∈ S → y = x := by
  induction p with
  | nil => exact ⟨_,hb,Walk.nil,hp,le_rfl,by simp,by simp⟩
  | @cons a v b h p ih =>
    by_cases ha : a ∈ S
    · exact ⟨_,ha,Walk.nil,Walk.IsPath.nil,Nat.zero_le _,by simp,by simp⟩
    obtain ⟨x,hx,q,hq,len,sub,only⟩ := ih hb hp.of_cons
    refine ⟨_,hx,Walk.cons h q,hq.cons (fun hm => ((Walk.cons_isPath_iff _ _).mp hp).2 (sub hm)),
      by simpa only [Walk.length_cons,Nat.add_le_add_iff_right] using len,
      List.cons_subset_cons _ sub,?_⟩
    intro y hy hys
    rcases List.mem_cons.mp hy with eq|mem
    · exact (ha (eq ▸ hys)).elim
    · exact only y mem hys

end FarCycles

section

/- Consecutive increments give a sharp central interval even with an
individual cap on each coefficient. This shortens the required prefix. -/
namespace FarCycles.Chain
variable {n r z : ℕ}

/-- At most r coins suffice throughout the lower part. -/
theorem lower_interval (hn : 3 ≤ n) (hlo : (n-2)*(n-3) ≤ z) (hhi : z ≤ (n-2)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = (n-2)*x + (n-1)*y := by
  let q := z / (n-2)
  let u := z % (n-2)
  have pos : 0 < n-2 := by omega
  have hu : u < n-2 := Nat.mod_lt z pos
  have he : u + (n-2)*q = z := Nat.mod_add_div z (n-2)
  have hq : n-3 ≤ q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [mul_comm]
  have hqr : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ pos
    omega
  refine ⟨q-u,by omega,u,by omega,?_⟩
  rw [show n-1=n-2+1 by omega,Nat.mul_sub,Nat.add_mul,Nat.one_mul]
  have h := Nat.mul_le_mul_left (n-2) (by omega : u ≤ q)
  omega

/-- Reflect the lower part at the upper endpoint. The gap between the
two parts consists precisely of sums of r coins. -/
theorem central (hn : 3 ≤ n) (hlo : (n-2)*(n-3) ≤ z)
    (hhi : z+(n-2)*(n-3) ≤ (n-2)*r+(n-1)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = (n-2)*x + (n-1)*y := by
  by_cases h : z ≤ (n-2)*r
  · exact lower_interval hn hlo h
  by_cases h' : z ≤ (n-1)*r
  · let y := z - (n-2)*r
    have he : (n-1)*r=(n-2)*r+r := by
      rw [show n-1=n-2+1 by omega, Nat.add_mul,Nat.one_mul]
    have hy : y ≤ r := by dsimp [y]; omega
    refine ⟨r-y,by omega,y,hy,?_⟩
    rw [show n-1=n-2+1 by omega,Nat.mul_sub,Nat.add_mul,Nat.one_mul]
    have hmul := Nat.mul_le_mul_left (n-2) hy
    have hsum : y+(n-2)*r=z := by dsimp [y]; omega
    omega
  let w := (n-2)*r + (n-1)*r - z
  have low : (n-2)*(n-3) ≤ w := by dsimp [w]; omega
  have high : w ≤ (n-2)*r := by dsimp [w]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := lower_interval hn low high
  refine ⟨r-x,by omega,r-y,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  have hmx := Nat.mul_le_mul_left (n-2) hx
  have hmy := Nat.mul_le_mul_left (n-1) hy
  dsimp [w] at hxy
  omega

end FarCycles.Chain
end

section

/-
A partial route counts the vertices visited after leaving its initial vertex.
When it returns to that vertex, its length is the length of the resulting cycle.
-/
namespace FarCycles
open SimpleGraph
namespace Chain
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def Part (G : SimpleGraph V) (S : Finset V) (a b : V) (m : ℕ) : Prop :=
  (a = b ∧ m = 0) ∨ ∃ t, G.Adj a t ∧ Route G S t b m

variable {S T : Finset V} {a b c e : V} {m l : ℕ}

theorem Part.extend [DecidableEq V] (p : Part G S a b m) (q : Route G T c e l)
    (h : G.Adj b c) (hd : Disjoint S T) : Part G (S ∪ T) a e (m+l) := by
  right
  rcases p with ⟨rfl,rfl⟩ | ⟨t,ht,pp⟩
  · rw [zero_add]
    obtain ⟨w,hw,lw,sw⟩ := q
    exact ⟨c,h,w,hw,lw,fun z hz => Finset.mem_union.mpr (Or.inr (sw z hz))⟩
  · exact ⟨t,ht,pp.join q h hd⟩

theorem Part.close (p : Part G S a a m) (hm : 3 ≤ m) : cycleGraph m ⊑ G := by
  rcases p with ⟨_,h⟩ | ⟨t,ht,w,hw,lw,_⟩
  · omega
  have hl : w.support.length = m := w.length_support.trans lw
  obtain ⟨C,_⟩ := SignedFactor.cycle_of_circular_list G w.support (by omega)
    hw.support_nodup w.isChain_adj_support (fun _ => by simpa using ht)
  rw [← hl]
  exact ⟨C⟩
end Chain
end FarCycles
end

section

/- Blocks are listed from newest to oldest. A contact with the first old
block that meets a proposed extension leaves a long intervening prefix. -/
namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

def patch : List (Block G n) → Finset V
  | [] => ∅
  | B::xs => patch xs ∪ B.area

theorem patch_append (xs ys : List (Block G n)) : patch xs ⊆ patch (xs++ys) := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    simp only [List.cons_append,patch]
    exact Finset.union_subset_union ih (Finset.Subset.refl _)

theorem patch_head (xs ys : List (Block G n)) (A : Block G n) :
    A.area ⊆ patch (xs++A::ys) := by
  induction xs with
  | nil => exact Finset.subset_union_right
  | cons B xs ih => exact ih.trans Finset.subset_union_left

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ 6*n*xs.length := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    rw [patch,List.length_cons,Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih B.size)

theorem patch_prefix (xs ys : List (Block G n)) (A : Block G n) {k : ℕ}
    (h : xs.length < k) : A.area ⊆ patch ((xs++A::ys).take k) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => exact Finset.subset_union_right
  | cons B xs ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => exact (ih (k:=k) (by omega)).trans Finset.subset_union_left

end FarCycles.Chain
end

section

/- A segment has a base route and two independent counts of increments.
Each new block can contribute one increment of either kind, or both. -/
namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (2*n+4)*r ∧ ∀ x y : ℕ, x ≤ r → y ≤ r →
    Part G S a b (m + 2*((n-2)*x + (n-1)*y))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y hx hy
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y hx hy
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  have p := (routes i k hi hk).extend (B.routes j l hj hl) h hd
  rw [show m+B.base + 2*((n-2)*(i+j) + (n-1)*(k+l)) =
    (m + 2*((n-2)*i + (n-1)*k)) + (B.base + 2*((n-2)*j + (n-1)*l)) by ring]
  exact p

/-- For each old block, the prefix strictly newer than it realizes all
the lengths given by its choices and avoids that old block. -/
structure Valid (xs : List (Block G n)) (b : V) : Prop where
  size : xs.length ≤ (patch xs).card
  segment : ∀ pre A post, xs = pre ++ A::post →
    Disjoint (patch pre) A.area ∧ Choices G n (patch pre) A.stop b pre.length

theorem valid_nil (b : V) : Valid (G:=G) (n:=n) [] b := by
  refine ⟨Nat.zero_le _,?_⟩
  intro pre A post h
  simp at h

theorem Valid.extend {xs : List (Block G n)} (hv : Valid xs b) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint B.area (patch xs)) :
    Valid (B::xs) B.stop := by
  constructor
  · rw [List.length_cons,patch,Finset.card_union_of_disjoint hd.symm]
    exact Nat.add_le_add hv.size (Finset.card_pos.mpr ⟨_,B.enters⟩)
  intro pre A post hpre
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact ⟨by simp [patch],no_choices _ _ _ _⟩
  | cons C pre =>
    simp only [List.cons_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    obtain ⟨sep,choices⟩ := hv.segment pre A post rfl
    have dA := Finset.disjoint_of_subset_right (patch_head pre post A) hd
    have dpre := Finset.disjoint_of_subset_right (patch_append pre (A::post)) hd
    exact ⟨Finset.disjoint_union_left.mpr ⟨sep,dA⟩, choices.extend B h dpre.symm⟩

end FarCycles.Chain
end

/- Switching two disjoint paths along a bridge. The total number of
vertices in the two new paths differs from the old sum by an even
number. No coloring assumption on the ambient graph is needed. -/
namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {S : Finset V}

lemma path_switch {a b c e x y : V} (p : G.Walk a b) (q : G.Walk c e)
    (hp : p.IsPath) (hq : q.IsPath) (sp : ∀ v ∈ p.support, v ∈ S)
    (sq : ∀ v ∈ q.support, v ∈ S) (sep : ∀ v ∈ p.support, v ∉ q.support)
    (r : G.Walk x y) (hr : r.IsPath) (sr : ∀ v ∈ r.support, v ∈ S)
    (hx : x ∈ p.support) (hy : y ∈ q.support)
    (left : ∀ v ∈ r.support, v ∈ p.support → v=x)
    (right : ∀ v ∈ r.support, v ∈ q.support → v=y) [DecidableEq V] :
    Route G S a e ((p.takeUntil x hx).length+r.length+(q.dropUntil y hy).length+1) := by
  let l := p.takeUntil x hx
  let t := q.dropUntil y hy
  have sl : l.support ⊆ p.support := p.support_takeUntil_subset_support hx
  have st : t.support ⊆ q.support := q.support_dropUntil_subset_support hy
  have hl := paste (hp.takeUntil hx) hr (fun v hv h => left v h (sl hv))
  have hlt : ((l.append r).append t).IsPath := by
    apply paste hl (hq.dropUntil hy)
    intro v hv ht
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact (sep v (sl h) (st ht)).elim
    · exact right v h (st ht)
  refine ⟨_,hlt,by rw [Walk.length_append,Walk.length_append],?_⟩
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
  · exact ((Walk.mem_support_append_iff _ _).mp h).elim (fun hv => sp _ (sl hv)) (sr v)
  · exact sq _ (st h)

lemma cross {a b c e : V} {s t k : ℕ}
    (A B : Finset V) (sep : Disjoint A B)
    (pA : Route G A a b s) (qB : Route G B c e t) (sa : A ⊆ S) (sb : B ⊆ S)
    (link : Near G S a c k) :
    ∃ x y, x ≤ s+t+k ∧ y ≤ s+t+k ∧ (x+y)%2=(s+t)%2 ∧
      Route G S a e x ∧ Route G S c b y := by
  classical
  obtain ⟨p,hp,lp,ap⟩ := pA
  obtain ⟨q,hq,lq,bq⟩ := qB
  have sp : ∀ v ∈ p.support, v ∈ S := fun v h => sa (ap v h)
  have sq : ∀ v ∈ q.support, v ∈ S := fun v h => sb (bq v h)
  have dis : ∀ v ∈ p.support, v ∉ q.support :=
    fun v h h' => Finset.disjoint_left.mp sep (ap v h) (bq v h')
  obtain ⟨r,lr,sr⟩ := link
  let U : Set V := {v | v ∈ p.support}
  let W : Set V := {v | v ∈ q.support}
  obtain ⟨y,hy,r',hr',lr',sub',end'⟩ :=
    trim_to W q.start_mem_support r.bypass r.bypass_isPath
  obtain ⟨x,hx,w,hw,lw,sub,first⟩ :=
    trim_to U p.start_mem_support r'.reverse hr'.reverse
  have subw (v : V) (h : v ∈ w.support) : v ∈ r'.support := by simpa using sub h
  have sw (v : V) (h : v ∈ w.support) : v ∈ S :=
    sr v (r.support_bypass_subset_support (sub' (subw v h)))
  have endw : ∀ v ∈ w.support, v ∈ q.support → v = y :=
    fun v h => end' v (subw v h)
  have h1 := path_switch p q hp hq sp sq dis w.reverse hw.reverse
    (fun v h => sw v (by simpa using h)) hx hy
    (fun v h => first v (by simpa using h)) (fun v h => endw v (by simpa using h))
  have h2 := path_switch q p hq hp sq sp (fun v h h' => dis v h' h) w hw sw hy hx endw first
  rw [Walk.length_reverse] at h1 lw
  have l1 := congrArg Walk.length (p.take_spec (show x ∈ p.support from hx))
  have l2 := congrArg Walk.length (q.take_spec (show y ∈ q.support from hy))
  rw [Walk.length_append] at l1 l2
  have := r.length_bypass_le_length
  refine ⟨_,_,?_,?_,?_,h1,h2⟩ <;> omega

end FarCycles

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}
variable [DecidableEq V]

/-- A run records the links between consecutive blocks. -/
inductive Run (G : SimpleGraph V) (n : ℕ) : List (Block G n) → V → Prop
  | empty (u : V) : Run G n [] u
  | push {xs : List (Block G n)} {b : V} (prev : Run G n xs b)
      (B : Block G n) (link : G.Adj b B.start) (sep : Disjoint B.area (patch xs)) :
      Run G n (B::xs) B.stop

variable {xs : List (Block G n)} {b : V}

theorem Run.valid (run : Run G n xs b) : Valid xs b := by
  induction run with
  | empty u => exact valid_nil u
  | push _ B h d ih => exact ih.extend B h d

lemma patch_cat (l r : List (Block G n)) : patch (l++r) = patch l ∪ patch r := by
  induction l with
  | nil => simp [patch]
  | cons A l ih => simp only [List.cons_append,patch,ih]; rw [Finset.union_right_comm]

lemma Run.cut (run : Run G n xs b) (l r : List (Block G n)) (B : Block G n)
    (eq : xs = l++B::r) :
    (∃ t, Run G n r t ∧ G.Adj t B.start) ∧
    Disjoint (patch l) (patch r ∪ B.area) ∧ Disjoint B.area (patch r) ∧
    Choices G n (patch l) B.stop b l.length := by
  have ch := (run.valid.segment l B r eq).2
  refine ⟨?_,?_,?_,ch⟩
  all_goals
    clear ch
    induction run generalizing l with
    | empty u => simp at eq
    | @push ys t prev C link sep ih =>
      cases l with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        first | exact ⟨t,prev,link⟩ | exact sep | simp [patch]
      | cons A l =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        first
        | exact ih l rfl
        | rw [patch_cat,patch] at sep
          exact Finset.disjoint_union_left.mpr ⟨ih l rfl, Finset.disjoint_of_subset_right
            Finset.subset_union_right sep⟩

/-- The first hit leaves all the intervening blocks available. -/
def Touch (G : SimpleGraph V) (n : ℕ) (X : Finset V) (w : V) (A : Block G n) : Prop :=
  ∃ z ∈ A.area, ∃ p : G.Walk w z, p.length ≤ 7*n ∧ ∀ v ∈ p.support, v ∈ X → v=z

variable [Fintype V]

lemma Touch.toStop {A : Block G n} {X : Finset V} {w : V}
    (touch : Touch G n X w A) :
    ∃ m ≤ 12*n+1, Route G (Xᶜ ∪ A.area) w A.stop m := by
  obtain ⟨z,hz,p,lp,hp⟩ := touch
  obtain ⟨q,lq,hq⟩ := A.toStop z hz
  let r := p.append q
  have le := r.length_bypass_le_length
  rw [show r.length=p.length+q.length from Walk.length_append _ _] at le
  refine ⟨_,?_,r.bypass,r.bypass_isPath,rfl,?_⟩
  · omega
  · intro v hv
    rcases (Walk.mem_support_append_iff p q).mp (r.support_bypass_subset_support hv) with e|e
    · by_cases h : v ∈ X
      · exact Finset.mem_union_right _ ((hp v e h).symm ▸ hz)
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
    · exact Finset.mem_union_right _ (hq v e)

lemma Touch.toStart {A : Block G n} {X : Finset V} {w : V}
    (touch : Touch G n X w A) :
    Near G (Xᶜ ∪ A.area) w A.start (12*n) := by
  obtain ⟨z,hz,p,lp,hp⟩ := touch
  obtain ⟨q,lq,hq⟩ := A.fromStart z hz
  refine ⟨p.append q.reverse,by rw [Walk.length_append,Walk.length_reverse]; omega,?_⟩
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).mp hv with e|e
  · by_cases h : v ∈ X
    · exact Finset.mem_union_right _ ((hp v e h).symm ▸ hz)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  · exact Finset.mem_union_right _ (hq v (by simpa using e))

end FarCycles.Chain

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} [DecidableEq V]

theorem four_gate {m : ℕ} (hn : 24 ≤ n) (hr : 4*n ≤ r)
    (hm : m ≤ (2*n+4)*r+32*n) (he : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + 2*((n-2)*x + (n-1)*y) := by
  let t := (n-2)*(n-3)
  have hnn := Nat.mul_le_mul_right n hn
  have ht : t = n*n - 5*n + 6 := by
    dsimp [t]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,mul_comm n 3]
    omega
  have hbound : m+6*t ≤ 2*((n-2)*r+(n-1)*r) := by
    have h1 := Nat.mul_le_mul_left (2*n-10) hr
    have h2 : (2*n-10)*(4*n) = 8*(n*n)-40*n := by
      rw [Nat.sub_mul,show 2*n*(4*n)=8*(n*n) by ring,show 10*(4*n)=40*n by ring]
    rw [h2,Nat.sub_mul,Nat.mul_assoc] at h1
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    omega
  obtain ⟨u,hu⟩ := he
  obtain ⟨k,hlo,hhi⟩ := LargeFactorArithmetic.dyadic_interval (u+t) (by omega)
  have hz : t ≤ 2^k-u := by omega
  have hz' : 2^k-u+t ≤ (n-2)*r+(n-1)*r := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by omega : 3 ≤ n) hz hz'
  have hk : 1 ≤ k := by
    by_contra h
    rw [show k=0 by omega, pow_zero] at hlo
    omega
  refine ⟨k+1, by omega, x,hx,y,hy,?_⟩
  rw [pow_succ, ← hxy]
  omega

/-- For n=24 or 25 and fewer than 100 blocks, 4096 and
8192 suffice as the two possible target lengths. -/
theorem long_gate {m : ℕ} (hn : 24 ≤ n) (hr : span n ≤ r)
    (hm : m ≤ (2*n+4)*r+32*n) (he : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + 2*((n-2)*x + (n-1)*y) := by
  by_cases h : 4*n ≤ r
  · exact four_gate hn h hm he
  have small : n≤25 := by unfold span at hr; split at hr <;> omega
  rw [span,if_pos small] at hr
  obtain ⟨u,hu⟩ := he
  have mlim := Nat.mul_le_mul_right r (by omega : 2*n+4 ≤ 54)
  have clim := Nat.mul_le_mul (by omega : n-2 ≤ 23) (by omega : n-3 ≤ 22)
  have dl := Nat.mul_le_mul_right r (by omega : 22 ≤ n-2)
  have dr := Nat.mul_le_mul_right r (by omega : 23 ≤ n-1)
  have ex : ∃ k : ℕ, 2 ≤ k ∧ u+506 ≤ 2^k ∧ 2^k+506 ≤ u+45*r := by
    by_cases low : u+506 ≤ 2048
    · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩
    · exact ⟨12,by decide,by norm_num; omega,by norm_num; omega⟩
  obtain ⟨k,hk,hlo,hhi⟩ := ex
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by omega : 3 ≤ n)
    (by omega : (n-2)*(n-3) ≤ 2^k-u)
    (by omega : 2^k-u+(n-2)*(n-3) ≤ (n-2)*r+(n-1)*r)
  refine ⟨k+1,by omega,x,hx,y,hy,?_⟩
  rw [pow_succ,← hxy]
  omega

theorem Part.join {a b c : V} {S T : Finset V} {m l : ℕ} (p : Part G S a b m)
    (q : Part G T b c l) (sep : Disjoint S T) : Part G (S ∪ T) a c (m+l) := by
  rcases q with ⟨rfl,rfl⟩|⟨v,h,q⟩
  · rw [Nat.add_zero]
    rcases p with h|⟨w,e,p,sp,lp,hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,e,p,sp,lp,fun z hz => Finset.mem_union_left _ (hp z hz)⟩
  · exact p.extend q h sep

lemma odd_if_lost (hn : 24 ≤ n) (hr : span n ≤ r)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T : Finset V} {a b c : V} {m l : ℕ} (lower : r ≤ m)
    (upper : m+l ≤ (2*n+4)*r+32*n)
    (motion : ∀ x y : ℕ, x ≤ r → y ≤ r →
      Part G S a b (m + 2*((n-2)*x + (n-1)*y)))
    (edge : G.Adj b c) (back : Route G T c a l) (sep : Disjoint S T) :
    (m+l)%2 = 1 := by
  by_contra bad
  have he : Even (m+l) := Nat.even_iff.mpr (by omega)
  obtain ⟨k,hk,x,hx,y,hy,eq⟩ := long_gate hn hr upper he
  have lowerSpan : 3*n ≤ span n := by unfold span; split <;> omega
  have hc := ((motion x y hx hy).extend back edge sep).close (by omega)
  rw [add_right_comm,← eq] at hc
  exact none ⟨k,hk,hc⟩

/-- Two remote contacts and the end of the chain determine three possible
closures. In a counterexample these would all have odd length. -/
lemma fork (hn : 24 ≤ n) {s : ℕ} (hr : span n ≤ r) (hs : span n ≤ s)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T U X : Finset V} {a b c e w t : V}
    {h k l j : ℕ} (sh : h ≤ 12*n+1) (sk : k ≤ 2*n+4)
    (sl : l ≤ 32*n) (sj : j ≤ 32*n)
    (par : (l+j)%2=(h+k)%2)
    (m1 : Choices G n S a b r) (e1 : G.Adj b c)
    (m2 : Choices G n T e t s) (e2 : G.Adj t w)
    (q : Route G U w a h) (p : Route G X c e k)
    (q' : Route G (U ∪ X) w e l) (p' : Route G (U ∪ X) c a j)
    (st : Disjoint S T) (su : Disjoint S (U ∪ X)) (tu : Disjoint T (U ∪ X))
    (ux : Disjoint U X) : False := by
  obtain ⟨m,lm,um,f⟩ := m1
  obtain ⟨m',lm',um',g⟩ := m2
  have h1 := odd_if_lost hn hr none lm (by omega : m+j ≤ _) f e1 p' su
  have h2 := odd_if_lost hn hs none lm' (by omega : m'+l ≤ _) g e2 q' tu
  have ss := Finset.disjoint_union_right.mp su
  have tt := Finset.disjoint_union_right.mp tu
  have motion (x y : ℕ) (hx : x ≤ r+s) (hy : y ≤ r+s) :
      Part G (S ∪ X ∪ T) a t (m+k+m'+2*((n-2)*x+(n-1)*y)) := by
    let i := min x r
    let u := min y r
    have xr : i ≤ r := min_le_right _ _
    have yr : u ≤ r := min_le_right _ _
    have xs : x-i ≤ s := by unfold i; omega
    have ys : y-u ≤ s := by unfold u; omega
    have z := ((f i u xr yr).extend p e1 ss.2).join (g (x-i) (y-u) xs ys)
      (Finset.disjoint_union_left.mpr ⟨st,tt.2.symm⟩)
    convert z using 1
    rw [Nat.mul_sub (n-2), Nat.mul_sub (n-1)]
    have hi := Nat.mul_le_mul_left (n-2) (show i ≤ x from min_le_left _ _)
    have hu := Nat.mul_le_mul_left (n-1) (show u ≤ y from min_le_left _ _)
    omega
  have h3 := odd_if_lost hn (by omega : span n ≤ r+s) none
    (by omega : r+s ≤ m+k+m') (by rw [Nat.mul_add]; omega : m+k+m'+h ≤ _)
    motion e2 q (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨ss.1,ux.symm⟩,tt.1⟩)
  omega

end FarCycles.Chain

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Clear.mono {u w : V} {X Y : Finset V} (ok : Clear G d u w X) (sub : Y ⊆ X) :
    Clear G d u w Y := by
  obtain ⟨B,sz,h⟩ := ok
  refine ⟨B,sz,?_⟩
  rintro v p e hp lp ⟨x,hx,hy⟩
  exact h v p e hp lp ⟨x,hx,sub hy⟩

namespace Chain
variable [DecidableEq V]

def Live (G : SimpleGraph V) (n d : ℕ) (xs : List (Block G n)) (b w : V) : Prop :=
  Run G n xs b ∧ G.Adj b w ∧ Clear G d b w (patch xs)

lemma maximal [Fintype V] (n d : ℕ) {u w : V} (e : G.Adj u w) :
    ∃ (xs : List (Block G n)) (b a : V), Live G n d xs b a ∧
      ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z := by
  classical
  let P (k : ℕ) := ∃ (ys : List (Block G n)) (b a : V), Live G n d ys b a ∧ ys.length=k
  have zero : P 0 := by
    refine ⟨[],u,w,⟨.empty _,e,∅,by simp,?_⟩,rfl⟩
    simp [patch]
  let A := (Finset.range (Fintype.card V + 1)).filter P
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,zero⟩⟩
  obtain ⟨xs,b,a,h,eq⟩ := (Finset.mem_filter.mp (A.max'_mem ha)).2
  refine ⟨xs,b,a,h,?_⟩
  intro B z hl
  have le := hl.1.valid.size.trans (Finset.card_le_univ _)
  have mem : (B::xs).length ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),_,_,_,hl,rfl⟩
  have hi : (B::xs).length ≤ A.max' ha := Finset.le_max' A _ mem
  rw [List.length_cons] at hi
  omega

/-- If adding a candidate fails, either it already meets the chain or
the next exit is blocked by it. In both cases a short path reaches the
old chain and avoids the set reserved for this application. -/
lemma approach (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*n*n) :
    ∃ z ∈ patch xs, ∃ p : G.Walk w z, p.length ≤ 7*n ∧ ∀ v ∈ p.support, v ∉ F := by
  obtain ⟨run,adj,clear⟩ := live
  obtain ⟨B,a,rfl,edge,fresh,next⟩ := supply b w adj F sz (clear.mono sub)
  by_cases touch : Disjoint B.area (patch xs)
  · have blocked : ¬ Clear G d B.stop a (patch (B::xs)) :=
      fun ok => maximality B a ⟨run.push B adj touch,edge,ok⟩
    have clean := next (B.area ∪ F) (fun _ => Finset.mem_union.mp)
    obtain ⟨S,size,hs⟩ := clean
    have fail : ¬ ∀ z (p : G.Walk a z) (h : G.Adj B.stop a),
        (Walk.cons h p).IsPath → p.length = d →
        (∃ x ∈ p.support, x ∈ patch (B::xs)) → z ∈ S :=
      fun good => blocked ⟨S,size,good⟩
    push Not at fail
    obtain ⟨z,p,h,hp,lp,⟨x,hx,old⟩,bad⟩ := fail
    have av (y : V) (hy : y ∈ p.support) (hf : y ∈ B.area ∪ F) : False :=
      bad (hs z p h hp lp ⟨y,hy,hf⟩)
    have hx' : x ∈ patch xs :=
      (Finset.mem_union.mp old).resolve_right (fun hv => av x hx (Finset.mem_union_left _ hv))
    obtain ⟨q,lq,inside⟩ := B.fromStart _ B.leaves
    let r := p.takeUntil x hx
    refine ⟨x,hx',q.append (Walk.cons edge r),?_,?_⟩
    · have lr : r.length ≤ p.length := p.length_takeUntil_le_length hx
      rw [Walk.length_append,Walk.length_cons]
      omega
    · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
      intro v hv
      rcases List.mem_append.mp hv with e|e
      · exact Finset.disjoint_left.mp fresh (inside _ e)
      · exact fun hf => av v (p.support_takeUntil_subset_support hx e) (Finset.mem_union_right _ hf)
  · obtain ⟨z,hz,hy⟩ := Finset.not_disjoint_iff.mp touch
    obtain ⟨p,l,inside⟩ := B.fromStart z hz
    exact ⟨z,hy,p,by omega,fun v hv => Finset.disjoint_left.mp fresh (inside v hv)⟩

lemma locate (xs : List (Block G n)) (z : V) (h : z ∈ patch xs) :
    ∃ pre A post, xs = pre++A::post ∧ z ∈ A.area := by
  induction xs with
  | nil => simp [patch] at h
  | cons B xs ih =>
    rcases Finset.mem_union.mp h with hx|hb
    · obtain ⟨pre,A,post,rfl,ha⟩ := ih hx
      exact ⟨B::pre,A,post,rfl,ha⟩
    · exact ⟨[],B,xs,rfl,hb⟩

lemma force (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*n*n) :
    ∃ pre A post, xs = pre++A::post ∧ Touch G n (patch xs) w A ∧ ¬ A.area ⊆ F := by
  obtain ⟨z,hz,p,lp,free⟩ := approach ld supply live maximality F sub sz
  obtain ⟨x,hx,q,_,lq,subset,first⟩ :=
    trim_to (↑(patch xs) : Set V) hz p.bypass p.bypass_isPath
  obtain ⟨pre,A,post,eq,ha⟩ := locate xs x hx
  have le := p.length_bypass_le_length
  exact ⟨pre,A,post,eq,⟨x,ha,q,by omega,first⟩,
    fun h => free x (p.support_bypass_subset_support (subset q.end_mem_support)) (h ha)⟩

end Chain
end FarCycles

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [DecidableEq V]

lemma subset_take (xs : List (Block G n)) (k : ℕ) : patch (xs.take k) ⊆ patch xs := by
  have h := patch_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  exact h

lemma split_at {α : Type} {a b c d : List α} (eq : a++b=c++d) (h : a.length ≤ c.length) :
    ∃ m, c = a++m ∧ b = m++d := by
  have first := congrArg (List.take a.length) eq
  rw [List.take_left,List.take_append_of_le_length h] at first
  have de : c = a ++ c.drop a.length := by simpa only [← first] using (List.take_append_drop a.length c).symm
  refine ⟨_,de,?_⟩
  apply List.append_cancel_left (as := a)
  rw [eq,← List.append_assoc,← de]

/-- A shortest eligible return fixes the first target block. Reserving
that block and a sufficiently long interval behind it forces a second
return. -/
theorem separated (hn : 24 ≤ n) (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z) :
    ∃ newer B mid A old, xs = newer++B::(mid++A::old) ∧
      span n ≤ newer.length ∧ span n ≤ mid.length ∧
      Touch G n (patch xs) w A ∧ Touch G n (patch xs) w B := by
  classical
  have cap := cap_covers hn
  let X := patch (xs.take (span n))
  have size : X.card ≤ 6*n*span n := by
    refine (patch_size _).trans ?_
    have h := Nat.mul_le_mul_left (6*n) (List.length_take_le (span n) xs)
    exact h.trans (le_of_eq (by ring))
  let P (i : ℕ) := ∃ pre B post, xs = pre++B::post ∧ pre.length=i ∧
      span n ≤ i ∧ Touch G n (patch xs) w B
  have occ : ∃ i, P i := by
    obtain ⟨pre,B,post,eq,hb,hx⟩ := force ld supply live maximality X
      (subset_take xs _) (by nlinarith)
    refine ⟨_,pre,B,post,eq,rfl,?_,hb⟩
    by_contra! h
    apply hx
    unfold X
    rw [eq]
    exact patch_prefix _ _ _ h
  obtain ⟨pre,B,post,eq,len,long,hb⟩ := Nat.find_spec occ
  let Y := patch ((B::post).take (span n+1))
  have sizeY : Y.card ≤ 6*n*span n+6*n := by
    refine (patch_size _).trans ?_
    exact (Nat.mul_le_mul_left _ (List.length_take_le _ _)).trans (le_of_eq (by ring))
  have sub : X ∪ Y ⊆ patch xs := by
    apply Finset.union_subset (subset_take _ _)
    rw [eq,patch_cat]
    exact (subset_take _ _).trans Finset.subset_union_right
  obtain ⟨l,A,r,eq',ha,avoid⟩ := force ld supply live maximality (X ∪ Y) sub
    ((Finset.card_union_le _ _).trans (by nlinarith))
  have minimum : span n ≤ l.length := by
    by_contra! h
    apply avoid
    apply Finset.Subset.trans _ Finset.subset_union_left
    unfold X
    rw [eq']
    exact patch_prefix _ _ _ h
  have le : pre.length ≤ l.length := len.trans_le
    (Nat.find_min' occ ⟨l,A,r,eq',rfl,minimum,ha⟩)
  obtain ⟨extra,split,rest⟩ := split_at (eq.symm.trans eq') le
  have le' : span n+1 ≤ extra.length := by
    by_contra! h
    apply avoid
    apply Finset.Subset.trans _ Finset.subset_union_right
    unfold Y
    rw [rest]
    exact patch_prefix _ _ _ h
  cases extra with
  | nil => simp at le'
  | cons C mid =>
    rw [List.cons_append,List.cons.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ⟨pre,_,mid,A,r,eq,by omega,by simp only [List.length_cons] at le'; omega,ha,hb⟩

end FarCycles.Chain

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [Fintype V]

namespace Chain
variable [DecidableEq V]

theorem resolve (hn : 24 ≤ n)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {xs : List (Block G n)} {b w : V}
    (run : Run G n xs b) (edge : G.Adj b w)
    (newer : List (Block G n)) (B : Block G n)
    (mid : List (Block G n)) (A : Block G n) (old : List (Block G n))
    (eq : xs = newer++B::(mid++A::old))
    (len : span n ≤ newer.length) (len' : span n ≤ mid.length)
    (ha : Touch G n (patch xs) w A) (hb : Touch G n (patch xs) w B) : False := by
  let U := (patch xs)ᶜ ∪ A.area
  obtain ⟨⟨t,prev,e⟩,d1,d2,cs⟩ := run.cut _ _ _ eq
  obtain ⟨_,d3,_,cm⟩ := prev.cut mid old A rfl
  rw [patch_cat,patch] at d1 d2
  have incl : patch xs = patch newer ∪ (patch mid ∪ (patch old ∪ A.area) ∪ B.area) := by
    rw [eq,patch_cat,patch,patch_cat,patch]
  have da : Disjoint (patch newer) B.area := (Finset.disjoint_union_right.mp d1).2
  have dn := Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp d1).1
  have db := Finset.disjoint_union_right.mp d2
  have dnA := (Finset.disjoint_union_right.mp dn.2).2
  have dbA := (Finset.disjoint_union_right.mp db.2).2
  have dmA := (Finset.disjoint_union_right.mp d3).2
  have out (Y : Finset V) (sub : Y ⊆ patch xs) : Disjoint Y (patch xs)ᶜ :=
    Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h' (sub h)
  have out1 := out (patch newer) (by rw [incl]; exact Finset.subset_union_left)
  have out2 := out (patch mid) (by
    rw [incl]
    exact Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_right))
  have out3 := out B.area (by
    rw [incl]
    exact Finset.subset_union_right.trans Finset.subset_union_right)
  have ux : Disjoint U B.area := Finset.disjoint_union_left.mpr ⟨out3.symm,dbA.symm⟩
  obtain ⟨h,sh,q⟩ := ha.toStop
  have p : Route G B.area B.start B.stop B.base := by
    simpa using B.routes 0 0 (by decide) (by decide)
  have link : Near G (U ∪ B.area) w B.start (12*n) :=
    hb.toStart.weaken (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)) le_rfl
  obtain ⟨l,j,sl,sj,par,q',p'⟩ :=
    cross U B.area ux q p Finset.subset_union_left Finset.subset_union_right link
  have sk := B.short
  exact fork hn len' len none sh sk (by omega : l ≤ 32*n) (by omega : j ≤ 32*n)
    par cm e cs edge q p q' p' dn.1.symm
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨out2,dmA⟩,db.1.symm⟩)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨out1,dnA⟩,da⟩) ux

end Chain
open Chain in
theorem without_coloring (hn : 24 ≤ n) (ld : d+2=n) (supply : Plenty G n d)
    {u w : V} (h : G.Adj u w) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_contra none
  obtain ⟨xs,b,a,live,maximality⟩ := maximal n d h
  obtain ⟨pre,B,mid,A,old,eq,len,len',ha,hb⟩ :=
    separated hn ld supply live maximality
  exact resolve hn none live.1 live.2.1 pre B mid A old eq len len' ha hb

end FarCycles

namespace FarCycles
open SimpleGraph

/-- The vertex-transitive cubic even-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem even_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (large : 48 ≤ G.girth) (even : Even G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := even_iff_two_dvd.mp even
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-2
  have make := supply g hd ht C (d := d) (by omega) (by dsimp [d]; omega)
    (reachCap n) (plenty_room (by omega) (by dsimp [d]; omega))
  exact without_coloring (by omega) (show d+2=n by dsimp [d]; omega) make (C.toHom.map_rel (SignedFactor.next_port 0))

end FarCycles


end

section

section

namespace OddSignedFactor
abbrev Port (n : ℕ) := Fin (2*n+1)
variable {n : ℕ}
def distance (p q : Port n) : ℕ := min (q-p).val (p-q).val
def arcLength (p q : Port n) (long : Bool) : ℕ :=
  if long then 2*n+1-distance p q else distance p q
def turn (t : ℕ) : ℕ := if t%2=0 then 1 else 2
end OddSignedFactor

namespace OddSignedFactor
theorem distance_bound {n : ℕ} (p q : Port n) : distance p q ≤ n := by
  unfold distance
  rw [show p-q = -(q-p) by abel, Fin.val_neg]
  split
  · rw [‹q-p=0›, Fin.val_zero]; simp
  · omega
end OddSignedFactor

/- Variable-length arcs for a cycle of odd length. -/
namespace OddSignedFactor
open SimpleGraph
open Fin.NatCast
variable {n : ℕ}

theorem next_port [NeZero n] (p : Port n) : (cycleGraph (2*n+1)).Adj p (p+1) := by
  have hn := NeZero.pos n
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n+1)]

theorem port_adj_iff [NeZero n] (p q : Port n) :
    (cycleGraph (2*n+1)).Adj p q ↔ q = p+1 ∨ q = p-1 := by
  have h := NeZero.pos n
  constructor
  · intro e
    have eq : p-q = 1 ∨ q-p = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n+1)] using
        cycleGraph_adj'.mp e
    rcases eq with hp|hq
    · right
      rw [← hp, sub_sub_cancel]
    · left
      rw [← hq, add_sub_cancel]
  · rintro (rfl|rfl)
    · exact next_port p
    · have he := (next_port (p-1)).symm
      rw [show p-1+1 = p by abel] at he
      exact he

def forward (p q : Port n) : List (Port n) :=
  List.ofFn fun t : Fin ((q-p).val+1) => p + (t.val : Port n)

theorem forward_head (p q : Port n) : (forward p q).head? = some p := by
  rw [forward, List.ofFn_succ]
  simp

theorem forward_last (p q : Port n) : (forward p q).getLast? = some q := by
  rw [forward, List.ofFn_succ_last]
  simp

theorem forward_simple (p q : Port n) : (forward p q).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j heq
  have hi : i.val < 2*n+1 := by have := (q-p).isLt; omega
  have hj : j.val < 2*n+1 := by have := (q-p).isLt; omega
  have e : (i.val : Port n) = (j.val : Port n) := add_left_cancel heq
  exact Fin.ext (by simpa only [Fin.val_cast_of_lt hi, Fin.val_cast_of_lt hj] using congrArg Fin.val e)

theorem forward_chain [NeZero n] (p q : Port n) :
    (forward p q).IsChain (cycleGraph (2*n+1)).Adj := by
  apply List.isChain_ofFn.mpr
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact next_port _

def arc (p q : Port n) (long : Bool) :=
  if ((q-p).val ≤ (p-q).val) ↔ (long = false) then forward p q
  else (forward q p).reverse

theorem arc_head (p q : Port n) (long : Bool) : (arc p q long).head? = some p := by
  unfold arc
  split <;> simp only [List.head?_reverse,forward_head,forward_last]

theorem arc_last (p q : Port n) (long : Bool) : (arc p q long).getLast? = some q := by
  unfold arc
  split <;> simp only [List.getLast?_reverse,forward_head,forward_last]

theorem arc_nonempty (p q : Port n) (long : Bool) : arc p q long ≠ [] := by
  intro e
  have h := arc_head p q long
  rw [e] at h
  contradiction

theorem arc_nodup (p q : Port n) (long : Bool) : (arc p q long).Nodup := by
  unfold arc
  split <;> simp only [List.nodup_reverse, forward_simple]

theorem arc_chain [NeZero n] (p q : Port n) (long : Bool) :
    (arc p q long).IsChain (cycleGraph (2*n+1)).Adj := by
  unfold arc
  split
  · exact forward_chain _ _
  · apply List.isChain_reverse.mpr
    exact (forward_chain q p).imp (fun _ _ h => h.symm)

theorem arc_short (p q : Port n) :
    (arc p q false).length = distance p q + 1 := by
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,h,forward,distance]
  · simp [arc,h,forward,distance,min_eq_right (le_of_not_ge h)]

theorem arc_length (p q : Port n) (hne : p ≠ q) (long : Bool) :
    (arc p q long).length = arcLength p q long + 1 := by
  cases long
  · exact arc_short p q
  have hneq : q-p ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : (p-q).val = 2*n+1 - (q-p).val := by
    rw [show p-q = -(q-p) by abel, Fin.val_neg, if_neg hneq]
  have hlim := (q-p).isLt
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,arcLength,h,forward,distance]
    omega
  · simp [arc,arcLength,h,forward,distance,min_eq_right (le_of_not_ge h)]
    omega

theorem arc_mem_entry (p q : Port n) (long : Bool) : p ∈ arc p q long :=
  List.mem_of_mem_head? (by rw [arc_head]; rfl)

end OddSignedFactor

/- Generalization of the circular list and independent arc construction in
janusnode PR245631. The port count is now an arbitrary positive odd number. -/
namespace OddSignedFactor
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

end OddSignedFactor

/- Arithmetic for unique 2n-cycle factors. The original alternating-turn idea is
attributed to Jonas Jakob Gebendorfer for n=6. This general argument uses the
much longer ring forced separately by counting signed choices of each turn. -/
namespace OddLargeFactorArithmetic

theorem dyadic_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ k : ℕ, s ≤ 2^k ∧ 2^k < 2*s := by
  let k := Nat.clog 2 s
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : s ≤ 2^k := Nat.le_pow_clog (by decide) s
  have hp : 2^(k-1)<s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  calc
    2^k = 2^(k-1)*2 := by rw [show k=k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    _ < 2*s := by omega

end OddLargeFactorArithmetic

/- A block has room for two independently flippable arcs. Path lengths
in Routes count vertices, so disjoint paths joined by an edge add. -/
namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Route (G : SimpleGraph V) (S : Finset V) (x y : V) (l : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length+1=l ∧ ∀ z ∈ p.support, z ∈ S

def Near (G : SimpleGraph V) (S : Finset V) (x y : V) (d : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d ∧ ∀ z ∈ p.support, z ∈ S

structure Block (G : SimpleGraph V) (n : ℕ) where
  area : Finset V
  start : V
  stop : V
  size : area.card ≤ 6*n+4
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 2*n+6
  routes : ∀ x y : ℕ, x ≤ 1 → y ≤ 1 →
    Route G area start stop (base + ((2*n-3)*x + (2*n-1)*y))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1)+16*(d+2) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Supply (G : SimpleGraph V) (n d : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ 38*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem Route.join [DecidableEq V] {S T : Finset V} {x y z w : V} {l k : ℕ}
    (p : Route G S x y l) (q : Route G T z w k) (h : G.Adj y z)
    (hd : Disjoint S T) : Route G (S ∪ T) x w (l+k) := by
  obtain ⟨a,ha,la,sa⟩ := p
  obtain ⟨b,hb,lb,sb⟩ := q
  refine ⟨a.append (Walk.cons h b),?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons]
    refine List.nodup_append.mpr ⟨ha.support_nodup,hb.support_nodup,?_⟩
    rintro t ht _ ht' rfl
    exact Finset.disjoint_left.mp hd (sa t ht) (sb t ht')
  · rw [Walk.length_append,Walk.length_cons]; omega
  · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
    intro t ht
    exact Finset.mem_union.mpr ((List.mem_append.mp ht).imp (sa t) (sb t))

end OddFarCycles

section

/- Count ordered endpoint pairs, reserving one position on a path
of prescribed length. The graph may have arbitrary girth. -/
namespace OddFarCycles.Hit
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem union_bound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    (b : ℕ) (h : ∀ x ∈ S, (f x).card ≤ b) : (S.biUnion f).card ≤ S.card*b :=
  card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

variable [Fintype V] [DecidableRel G.Adj]

/-- Count one arm with a forbidden incoming edge. -/
theorem arm (hd : ∀ x, G.degree x = 3) (d : ℕ) (x b : V) (e : G.Adj x b) :
    ∃ S : Finset V, S.card ≤ 2^d ∧
      ∀ z (p : G.Walk x z), p.IsPath → p.snd ≠ b → p.length = d → z ∈ S := by
  classical
  induction d generalizing x b with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro z p _ _ hl
    cases p with
    | nil => simp
    | cons => simp at hl
  | succ d ih =>
    let U := (G.neighborFinset x).erase b
    have cu : U.card = 2 := by
      unfold U
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),
        card_neighborFinset_eq_degree, hd]
    have ex (y : V) (hy : y ∈ U) := ih y x
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy)).symm
    choose! f small reach using ex
    refine ⟨U.biUnion f,?_,?_⟩
    · have lim := union_bound U f (2^d) small
      rwa [cu,← pow_succ'] at lim
    intro z p hp back len
    cases p with
    | nil => simp at len
    | @cons _ y _ h q =>
      have hy : y ∈ U :=
        mem_erase.mpr ⟨by rw [Walk.snd_cons] at back; exact back,(G.mem_neighborFinset _ _).mpr h⟩
      have nh : q.snd ≠ x := by
        intro eq
        have hm : x ∈ q.support := eq ▸ q.getVert_mem_support 1
        exact (Walk.cons_isPath_iff _ _ |>.mp hp).2 hm
      exact mem_biUnion.mpr ⟨y,hy,reach y hy z q hp.of_cons nh
        (by rw [Walk.length_cons] at len; omega)⟩

end OddFarCycles.Hit
end

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def LongGirth (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → 2*n+1 ≤ p.length

lemma LongGirth.unique (g : LongGirth G n) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length+q.length < 2*n+1) : p = q := by
  by_contra h
  obtain ⟨w,_,_,c,hc,hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := g w c hc
  omega

lemma LongGirth.extend (g : LongGirth G n) {u v w : V} (e : G.Adj v w)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length+1 < 2*n+1) (hne : w ≠ p.penultimate) :
    (p.concat e).IsPath := by
  classical
  apply hp.concat _ e
  intro hmem
  have hm : w ∈ p.reverse.support := by simpa using hmem
  have he : e.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk,SimpleGraph.Walk.isPath_def,G.ne_of_adj e]
  have ht := p.reverse.length_takeUntil_le_length hm
  have neq := g.unique (hp.reverse.takeUntil hm) he (by
    rw [Walk.length_reverse] at ht
    have he' : e.toWalk.length = 1 := rfl
    omega)
  apply hne
  rw [← Walk.snd_reverse, ← Walk.snd_takeUntil e.symm.ne p.reverse hm, neq]
  rfl

/- Two forward choices in the cubic graph. Adapted from the parent
girth split's two_other_neighbors. -/
open scoped Classical in
lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit; cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit; cases bit
    · exact ha.1
    · exact hb.1

variable [Fintype V] [DecidableRel G.Adj]

theorem frontier (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {u w : V} (e : G.Adj u w) (k : ℕ) (hk : k < n) :
    ∃ E : Finset V, E.card = 2^k ∧
      ∀ z ∈ E, ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧ p.length = k := by
  classical
  induction k with
  | zero =>
    refine ⟨{w},by simp,?_⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨Walk.nil,by simp [Walk.isPath_def,e.ne],rfl⟩
  | succ k ih =>
    obtain ⟨E,card,paths⟩ := ih (by omega)
    have ex (x : E) : ∃ p : G.Walk w x.val, (Walk.cons e p).IsPath ∧ p.length = k :=
      paths x.val x.property
    choose p hp len using ex
    have options (x : E) := two_other_neighbors hd (Walk.adj_penultimate
      (p := Walk.cons e (p x)) (Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_cons]; omega)))
    choose f adj back ne using options
    let a := fun z : E × Bool => f z.1 z.2
    let q := fun z : E × Bool => (p z.1).concat (adj z.1 z.2)
    have valid (z : E × Bool) : (Walk.cons e (q z)).IsPath := by
      unfold q
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega) (back _ _)
    have qlen (z : E × Bool) : (q z).length = k+1 := by
      unfold q
      rw [Walk.length_concat,len]
    have inject : Function.Injective a := by
      intro i j eq
      have pre (v : V) (r s : G.Walk w v) (hr : (Walk.cons e r).IsPath)
          (hs : (Walk.cons e s).IsPath) (lr : r.length=k+1) (ls : s.length=k+1) :
          r.penultimate = s.penultimate := congrArg Walk.penultimate
            (g.unique hr.of_cons hs.of_cons (by omega))
      have eq' : (q i).penultimate = (q j).penultimate := by
        have rr := pre (a j) ((q i).copy rfl eq) (q j)
          (by rw [Walk.cons_isPath_iff,Walk.isPath_copy,Walk.support_copy]
              exact (Walk.cons_isPath_iff _ _).mp (valid i))
          (valid j) (by rw [Walk.length_copy]; exact qlen i) (qlen j)
        have pc {v t : V} (r : G.Walk w v) (h : v=t) :
            (r.copy rfl h).penultimate = r.penultimate := by subst t; rfl
        exact (pc _ eq).symm.trans rr
      unfold q at eq'
      rw [Walk.penultimate_concat, Walk.penultimate_concat] at eq'
      have he : i.1 = j.1 := Subtype.ext eq'
      obtain ⟨x,b⟩ := i
      obtain ⟨y,c⟩ := j
      change x = y at he
      subst y
      change f x b = f x c at eq
      cases b <;> cases c
      · rfl
      · exact (ne x eq).elim
      · exact (ne x eq.symm).elim
      · rfl
    refine ⟨Finset.univ.image a,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_bool,card,pow_succ]
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨q i,valid i,qlen i⟩

end OddFarCycles


namespace OddFarCycles
open SimpleGraph OddSignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

lemma around (C : (cycleGraph (2*n+1)).Copy G) (i j : Port n) (b : Bool)
    (ne : b = true → i ≠ j) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = arcLength i j b ∧
      ∀ v ∈ p.support, v ∈ Set.range C := by
  let A := (arc i j b).map C
  have live : A ≠ [] := by simpa only [A,ne_eq,List.map_eq_nil_iff] using arc_nonempty i j b
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by simp only [A,List.getLast?_map,arc_last,Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj :=
    List.isChain_map_of_isChain C (fun _ _ h => C.toHom.map_rel h) (arc_chain i j b)
  let p := Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    simp only [p,Walk.support_ofSupport]
    exact (arc_nodup i j b).map C.injective
  · simp only [Walk.length_copy, p, Walk.length_ofSupport, A, List.length_map]
    cases b with
    | false => rw [arc_short,Nat.add_sub_cancel]; rfl
    | true => rw [arc_length _ _ (ne rfl),Nat.add_sub_cancel]
  · simp only [Walk.support_copy,p,Walk.support_ofSupport]
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨k,rfl⟩

lemma arc_shortest (C : (cycleGraph (2*n+1)).Copy G) (i j : Port n) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = distance i j ∧
      ∀ v ∈ p.support, v ∈ Set.range C :=
  around C i j false (by simp)

lemma exterior [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x = 3) (C : (cycleGraph (2*n+1)).Copy G) (i : Port n) :
    ∃ a, G.Adj (C i) a ∧ a ∉ Set.range C := by
  classical
  by_contra h
  have sub : G.neighborFinset (C i) ⊆ ({C (i+1),C (i-1)} : Finset V) := by
    intro a ha
    have e := (G.mem_neighborFinset _ _).mp ha
    have mem : a ∈ Set.range C := Classical.byContradiction fun nm => h ⟨a,e,nm⟩
    obtain ⟨j,rfl⟩ := mem
    have path : e.toWalk.IsPath := by simp [Adj.toWalk,Walk.isPath_def,e.ne]
    obtain ⟨p,hp,lp,_⟩ := arc_shortest C i j
    have el : e.toWalk.length = 1 := rfl
    have eq := g.unique path hp (by have := distance_bound i j; omega)
    have d : 1 = min (j-i).val (i-j).val := el.symm.trans ((congrArg Walk.length eq).trans lp)
    have edge : (cycleGraph (2*n+1)).Adj i j := cycleGraph_adj'.mpr (by omega)
    rcases (port_adj_iff i j).mp edge with rfl|rfl <;> simp
  have card := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree,hd] at card
  have lim := Finset.card_insert_le (C (i+1)) ({C (i-1)} : Finset V)
  rw [Finset.card_singleton] at lim
  omega

omit [NeZero n] in
lemma exit_port (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    ∃ j : Port n, i ≠ j ∧ distance i j = t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n+1)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨i+a,fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

lemma paste {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  have ex : y ∉ q.support.tail := by
    cases q with
    | nil => simp
    | cons => exact ((Walk.cons_isPath_iff _ _).mp hq).2
  rw [Walk.isPath_def,Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rintro v hv _ hv' rfl
  exact ex ((h v hv (List.mem_of_mem_tail hv')) ▸ hv')

lemma snd_first {x y z : V} (p : G.Walk x y) (q : G.Walk y z) (ne : x ≠ y) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => contradiction
  | cons => simp

end OddFarCycles



/-
Count pairs of a vertex and a shortest cycle through it. Marking an
entrance fixes a unique exit at prescribed offset, so rejecting a cycle
because of the exit costs one mark per bad vertex of the cycle.
-/
namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

abbrev Ring (G : SimpleGraph V) (n : ℕ) := (cycleGraph (2*n+1)).Copy G

theorem uniform [Fintype V] (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (C : Ring G n) :
    ∃ (A : V → Finset (Ring G n)) (K : ℕ), 0 < K ∧ (∀ x, (A x).card = K) ∧
      ∀ x D, D ∈ A x ↔ x ∈ Set.range D := by
  classical
  let ev : Ring G n → Port n → V := fun D => D
  let : Finite (Ring G n) := Finite.of_injective ev (fun _ _ h => Copy.ext (congrFun h))
  let : Fintype (Ring G n) := Fintype.ofFinite _
  let A := fun x : V => univ.filter fun D : Ring G n => x ∈ Set.range D
  have mem (x : V) (D : Ring G n) : D ∈ A x ↔ x ∈ Set.range D := by simp [A]
  have le (x y : V) : (A x).card ≤ (A y).card := by
    obtain ⟨g,hg⟩ := ht x y
    let f := fun D : Ring G n => g.toCopy.comp D
    have inj : Function.Injective f := by
      intro D E h
      exact Copy.ext (fun i => g.injective (congrArg (fun P : Ring G n => P i) h))
    have sub : (A x).image f ⊆ A y := by
      intro D h
      obtain ⟨E,hE,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := (mem _ _).mp hE
      exact (mem _ _).mpr ⟨i,(congrArg g hi).trans hg⟩
    simpa only [card_image_of_injective _ inj] using card_le_card sub
  exact ⟨A, (A (C 0)).card, card_pos.mpr ⟨C,(mem _ _).mpr ⟨0,rfl⟩⟩,
    fun x => le_antisymm (le x _) (le _ x), mem⟩

theorem reverse_count {α : Type} [DecidableEq α] (X Y : Finset α) (h : X.card=Y.card) :
    (X \ Y).card = (Y \ X).card := by
  have e := card_sdiff_add_card X Y
  rw [union_comm] at e
  have e' := card_sdiff_add_card Y X
  omega

end OddFarCycles.Star


/- Stars at the last two levels of a binary frontier. -/
namespace OddFarCycles.Star
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}

structure Fan (e : G.Adj u w) (d : ℕ) (I : Type) where
  point : I → Option Bool → V
  walk : ∀ i j, G.Walk w (point i j)
  valid : ∀ i j, (Walk.cons e (walk i j)).IsPath
  length : ∀ i j, (walk i j).length = match j with | none => d-1 | some _ => d
  parent : ∀ i j, (walk i (some j)).penultimate = point i none
  all : ∀ i v, G.Adj (point i none) v →
    v=(walk i none).penultimate ∨ v=point i (some true) ∨ v=point i (some false)
  inject : Function.Injective (Function.uncurry point)
  sub : ∀ i j z, z ∈ (walk i (some j)).support → z ≠ point i (some j) →
    z ∈ (walk i none).support

theorem same {x y : V} {p : G.Walk w x} {q : G.Walk w y} (g : LongGirth G n)
    (hp : p.IsPath) (hq : q.IsPath) (l : p.length+q.length < 2*n+1) (h : x=y) :
    p.length = q.length ∧ p.penultimate = q.penultimate := by
  subst y
  rw [g.unique hp hq l]
  exact ⟨rfl,rfl⟩

theorem cover [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    {v x y z : V} (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hyx : y≠x) (hzx : z≠x) (hyz : y≠z) :
    ∀ t, G.Adj v t → t=x ∨ t=y ∨ t=z := by
  classical
  have he : ({x,y,z} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro t h
      simp only [mem_insert,mem_singleton] at h
      rw [G.mem_neighborFinset]
      rcases h with rfl|rfl|rfl <;> assumption
    rw [card_neighborFinset_eq_degree,hd]
    simp [Ne.symm hyx,Ne.symm hzx,hyz]
  intro t ht
  have h := (G.mem_neighborFinset v t).mpr ht
  rw [← he] at h
  simpa using h

theorem stars [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n)
    (hd : ∀ x, G.degree x = 3) (e : G.Adj u w) (lo : 2 ≤ d) (hi : d ≤ n) :
    ∃ E : Finset V, E.card = 2^(d-1) ∧ Nonempty (Fan e d E) := by
  classical
  obtain ⟨E,card,paths⟩ := frontier g hd e (d-1) (by omega)
  have ex (i : E) : ∃ p : G.Walk w i.val, (Walk.cons e p).IsPath ∧ p.length = d-1 :=
    paths i.val i.property
  choose p hp len using ex
  have live (i : E) : ¬ (p i).Nil := Walk.not_nil_iff_lt_length.mpr (by rw [len]; omega)
  have options (i : E) := two_other_neighbors hd (Walk.adj_penultimate (live i))
  choose f adj back ne using options
  let a : E → Option Bool → V := fun i o => Option.elim o i.val (f i)
  let q : ∀ i j, G.Walk w (a i j) := fun i j =>
    match j with
    | none => p i
    | some b => (p i).concat (adj i b)
  have valid (i : E) (j : Option Bool) : (Walk.cons e (q i j)).IsPath := by
    cases j with
    | none => exact hp _
    | some b =>
      change (Walk.cons e ((p i).concat (adj i b))).IsPath
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega)
        (by rw [Walk.penultimate_cons_of_not_nil _ _ (live i)]; exact back i b)
  have lq (i : E) (j : Option Bool) :
      (q i j).length = match j with | none => d-1 | some _ => d := by
    cases j with
    | none => exact len _
    | some b =>
      change ((p i).concat (adj i b)).length=d
      rw [Walk.length_concat,len]; omega
  have prev (i : E) (j : Bool) : (q i (some j)).penultimate = a i none :=
    Walk.penultimate_concat _ _
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    change a i b = a j c at h
    have bound (x : E) (y : Option Bool) : (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp
    obtain ⟨l,hp'⟩ := same g (valid i b).of_cons (valid j c).of_cons
      (by have := bound i b; have := bound j c; omega) h
    rw [lq,lq] at l
    cases b with
    | none =>
      cases c with
      | none => exact Prod.ext (Subtype.ext h) rfl
      | some c => simp only at l; omega
    | some b =>
      cases c with
      | none => simp only at l; omega
      | some c =>
        rw [prev,prev] at hp'
        obtain rfl : i=j := Subtype.ext hp'
        change f i b = f i c at h
        cases b <;> cases c
        · rfl
        · exact (ne i h).elim
        · exact (ne i h.symm).elim
        · rfl
  · intro i j z h ne
    change z ∈ ((p i).concat (adj i j)).support at h
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at h
    exact h.resolve_right ne

end OddFarCycles.Star

/- Each shortest cycle at a vertex chooses exactly one exterior edge.
In a transitive graph the corresponding edge weights are symmetric.
The nonbacktracking extension of such weights doubles every row sum. -/
namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem exterior_unique [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (D : Ring G n) {v : V} (hv : v ∈ Set.range D) :
    ∃ y ∈ G.neighborFinset v, y ∉ Set.range D ∧
      ∀ z ∈ G.neighborFinset v, z ≠ y → z ∈ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨y,hy,miss⟩ := exterior g hn hd D i
  have ne : i-1 ≠ i+1 := by
    simp only [ne_eq,sub_eq_iff_eq_add,add_assoc i,left_eq_add]
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n+1),
      Nat.mod_eq_of_lt (by omega : 1+1 < 2*n+1)] at he
    omega
  have left := D.toHom.map_rel ((port_adj_iff i (i-1)).mpr (Or.inr rfl))
  have right := D.toHom.map_rel (next_port i)
  have all := cover hd hy left right (fun h => miss ⟨_,h⟩) (fun h => miss ⟨_,h⟩)
    (D.injective.ne ne)
  refine ⟨y,(G.mem_neighborFinset _ _).mpr hy,miss,?_⟩
  intro z hz h
  rcases all z ((G.mem_neighborFinset _ _).mp hz) with eq|rfl|rfl
  · contradiction
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (w : V → V → ℕ) : Prop :=
  (∀ x y, G.Adj x y → w x y = w y x) ∧
  ∀ v, ∑ y ∈ G.neighborFinset v, w y v = K

theorem initial [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) :
    Balanced G K (fun y v => (A y \ A v).card) := by
  have sym (x y : V) : (A x \ A y).card = (A y \ A x).card :=
    reverse_count _ _ ((size _).trans (size _).symm)
  refine ⟨fun x y _ => sym x y,?_⟩
  intro v
  have row (D : Ring G n) (hD : D ∈ A v) :
      ∑ y ∈ G.neighborFinset v, (if D ∉ A y then 1 else 0 : ℕ) = 1 := by
    obtain ⟨y,hy,miss,rest⟩ := exterior_unique g hn hd D ((mem _ _).mp hD)
    rw [sum_eq_single_of_mem y hy]
    · exact if_pos (fun h => miss ((mem _ _).mp h))
    · exact fun z hz h => if_neg (not_not.mpr ((mem _ _).mpr (rest z hz h)))
  calc
    _ = ∑ y ∈ G.neighborFinset v, ∑ D ∈ A v, (if D ∉ A y then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro y _
      change (A y \ A v).card = _
      rw [sym, sum_boole]
      congr 1
      ext D
      simp
    _ = ∑ D ∈ A v, 1 := by
      rw [sum_comm]
      exact sum_congr rfl row
    _ = K := by simp [size]

theorem double (hd : ∀ x, G.degree x=3) {w : V → V → ℕ} (h : Balanced G K w) :
    Balanced G (K*2) (fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v) := by
  let u := fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v
  have eq (v b : V) (e : G.Adj v b) : u v b + w b v = K :=
    (sum_erase_add _ (fun y => w y v) ((G.mem_neighborFinset v b).mpr e)).trans (h.2 v)
  have sym (v b : V) (e : G.Adj v b) : u v b = u b v := by
    have h1 := eq v b e
    have h2 := eq b v e.symm
    rw [h.1 _ _ e] at h2
    omega
  refine ⟨sym,?_⟩
  intro v
  have sum : (∑ y ∈ G.neighborFinset v, u y v) + (∑ y ∈ G.neighborFinset v, w y v) =
      ∑ _ ∈ G.neighborFinset v, K := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have e := (G.mem_neighborFinset _ _).mp hb
    rw [sym _ _ e.symm,eq _ _ e]
  rw [h.2,sum_const,card_neighborFinset_eq_degree,hd,smul_eq_mul] at sum
  change ∑ y ∈ G.neighborFinset v, u y v = K*2
  omega

end OddFarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

/-- Count possible starting marks, looking back across a specified
incoming edge at the end of the path. -/
theorem rear [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (k : ℕ) :
    ∃ w : V → V → ℕ, Balanced G (K*2^k) w ∧
      ∀ y v (e : G.Adj y v), ∃ S : Finset (V × Ring G n), S.card ≤ w y v ∧
        ∀ x (D : Ring G n) (q : G.Walk x y), (q.concat e).IsPath → q.length = k →
          x ∈ Set.range D → (q.concat e).snd ∉ Set.range D → (x,D) ∈ S := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨_,initial g hn hd A size mem,?_⟩
    intro y v e
    refine ⟨(A y \ A v).image (Prod.mk y),card_image_le,?_⟩
    intro x D q _ l here out
    cases q with
    | nil =>
      have miss : v ∉ Set.range D := out
      exact mem_image.mpr ⟨D,mem_sdiff.mpr ⟨(mem _ _).mpr here,fun h => miss ((mem _ _).mp h)⟩,rfl⟩
    | cons => simp at l
  | succ k ih =>
    obtain ⟨w,hw,reach⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨_,double hd hw,?_⟩
    intro y v e
    let U := (G.neighborFinset y).erase v
    have ex (a : V) (ha : a ∈ U) := reach a y
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase ha)).symm
    choose! f bound use using ex
    refine ⟨U.biUnion f,card_biUnion_le.trans (sum_le_sum bound),?_⟩
    intro x D q hp len here out
    have live : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    obtain ⟨hq,notin⟩ := (Walk.concat_isPath_iff e).mp hp
    have adj := q.adj_penultimate live
    have hm : q.penultimate ∈ U := mem_erase.mpr
      ⟨fun h => notin (h ▸ (show q.penultimate ∈ q.support from q.getVert_mem_support _)),
        (G.mem_neighborFinset _ _).mpr adj.symm⟩
    rw [Walk.concat_eq_append,snd_first _ _ (fun h => live (hq.nil_iff_eq.mpr h))] at out
    refine mem_biUnion.mpr ⟨q.penultimate,hm,use _ hm x D q.dropLast ?_ ?_ here ?_⟩
    · rwa [Walk.concat_dropLast]
    · rw [Walk.length_dropLast,len,Nat.add_sub_cancel]
    · rwa [Walk.concat_dropLast]

/-- Charge a fixed marked vertex v at a positive position i+1 of the
path. The initial edge must be exterior to the given cycle D. -/
theorem marked [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L i : ℕ) (hi : i ≤ L) (v : V) :
    ∃ S : Finset ((V × Ring G n) × V), S.card ≤ K*2^L ∧
      ∀ x z (D : Ring G n) (p : G.Walk x v) (r : G.Walk v z), (p.append r).IsPath →
      p.length = i+1 → r.length = L-i → x ∈ Set.range D → p.snd ∉ Set.range D →
        ((x,D),z) ∈ S := by
  obtain ⟨w,hw,back⟩ := rear g hn hd A size mem i
  let U := G.neighborFinset v
  have left (a : V) (ha : a ∈ U) := back a v ((G.mem_neighborFinset _ _).mp ha).symm
  have right (a : V) (ha : a ∈ U) := Hit.arm hd (L-i) v a ((G.mem_neighborFinset _ _).mp ha)
  choose! X smallX reachX using left
  choose! Z smallZ reachZ using right
  let f := fun a => X a ×ˢ Z a
  refine ⟨U.biUnion f,?_,?_⟩
  · have bnd (a : V) (ha : a ∈ U) : (f a).card ≤ w a v * 2^(L-i) := by
      unfold f
      rw [card_product]
      exact Nat.mul_le_mul (smallX _ ha) (smallZ _ ha)
    have lim := (card_biUnion_le (s:=U) (t:=f)).trans (sum_le_sum bnd)
    rw [← sum_mul,show (∑ a ∈ U, w a v) = K*2^i from hw.2 v,
      mul_assoc,← pow_add,Nat.add_sub_of_le hi] at lim
    exact lim
  intro x z D p r hp lp lr here out
  have live : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have adj := p.adj_penultimate live
  have h := (G.mem_neighborFinset _ _).mpr adj.symm
  have ne : r.snd ≠ p.penultimate := by
    intro eq
    have hm : p.penultimate ∈ r.support := eq ▸ r.getVert_mem_support 1
    exact hp.ne_of_mem_support_of_append adj.ne (p.getVert_mem_support _) hm rfl
  refine mem_biUnion.mpr ⟨_,h,mem_product.mpr ⟨reachX _ h x D p.dropLast ?_ ?_ here ?_,
    reachZ _ h z r hp.of_append_right ne lr⟩⟩
  · rw [Walk.concat_dropLast]; exact hp.of_append_left
  · rw [Walk.length_dropLast,lp,Nat.add_sub_cancel]
  · rwa [Walk.concat_dropLast]

end OddFarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem blocked [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L : ℕ) (F : Finset V) :
    ∃ R : Finset ((V × Ring G n) × V), R.card ≤ F.card*(L+1)*K*2^L ∧
      ∀ x y z (D : Ring G n) (e : G.Adj x y) (p : G.Walk y z),
        (Walk.cons e p).IsPath → p.length=L → x ∈ Set.range D → y ∉ Set.range D →
        (∃ v ∈ p.support, v∈F) → ((x,D),z)∈R := by
  have ex (v : V) (i : ℕ) (hi : i ∈ range (L+1)) :=
    marked g hn hd A size mem L i (Nat.le_of_lt_succ (mem_range.mp hi)) v
  choose! f small reach using ex
  let all := fun v => (range (L+1)).biUnion (f v)
  have num (v : V) : (all v).card ≤ (L+1)*(K*2^L) := by
    have lim := Hit.union_bound _ _ _ (small v)
    rwa [card_range] at lim
  refine ⟨F.biUnion all,?_,?_⟩
  · exact (Hit.union_bound F all _ (fun v _ => num v)).trans_eq (by ring)
  rintro x y z D e p hp len here out ⟨v,hv,hF⟩
  obtain ⟨q,r,_,_,rfl⟩ := hp.of_cons.mem_support_iff_exists_append.mp hv
  rw [Walk.length_append] at len
  have hi : q.length ∈ range (L+1) := mem_range.mpr (by omega)
  refine mem_biUnion.mpr ⟨v,hF,mem_biUnion.mpr
    ⟨q.length,hi,reach v _ hi x z D (Walk.cons e q) r hp ?_ (by omega) here (by rwa [Walk.snd_cons])⟩⟩
  exact Walk.length_cons _ _

/-- A counting form of Markov's inequality for finite relations. -/
theorem rows {X : Type} (r : Finset (X × V)) (k : ℕ) :
    ∃ U : Finset X, U.card*k ≤ r.card ∧ ∀ x ∉ U,
      ∃ Z : Finset V, Z.card ≤ k ∧ ∀ z, (x,z) ∈ r → z ∈ Z := by
  let row := fun (x : X) => univ.filter fun z => (x,z) ∈ r
  have mem (x : X) (z : V) : z ∈ row x ↔ (x,z) ∈ r := by simp [row]
  let U := (r.image Prod.fst).filter fun x => k < (row x).card
  let P := U.sigma row
  have sub (p : P) : (p.val.1,p.val.2) ∈ r :=
    (mem _ _).mp (mem_sigma.mp p.property).2
  let f : P → r := fun p => ⟨_,sub p⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have eq : (x,y) = (x',y') := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have low : U.card*k ≤ P.card := by
    unfold P
    rw [card_sigma]
    simpa using (sum_le_sum (s := U) (f := fun _ => k) (g := fun x => (row x).card)
      fun _ hx => (mem_filter.mp hx).2.le)
  refine ⟨U,low.trans le,?_⟩
  intro x hx
  refine ⟨row x,le_of_not_gt ?_,fun z => (mem x z).mpr⟩
  intro h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt h)
  exact hx (mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),(mem _ _).mp hz,rfl⟩,h⟩)

theorem sparse [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (Ring G n))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (d : ℕ) (big : 2 ≤ d) (F : Finset V) :
    ∃ U : Finset (V × Ring G n), U.card ≤ F.card*(d+1)*2*K ∧
      ∀ (D : Ring G n) i, (D i,D) ∉ U → ∀ a ∉ Set.range D, Fresh G d (D i) a F := by
  obtain ⟨R,lim,hits⟩ := blocked g hn hd A size mem d F
  obtain ⟨U,cu,ready⟩ := rows R (2^(d-1))
  refine ⟨U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(d-1) by positivity)
    apply (cu.trans lim).trans
    rw [show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]]
    exact le_of_eq (by ring)
  intro D i live a ha
  obtain ⟨Z,sz,reach⟩ := ready _ live
  exact ⟨Z,sz,fun z p e hp len h => reach z (hits _ _ _ D e p hp len ⟨i,rfl⟩ ha h)⟩

end OddFarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem obstruction (A : V → Finset (Ring G n)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) (U : Finset (V × Ring G n)) (t : Port n) :
    ∃ B : Finset (V × Ring G n), B.card ≤ U.card+F.card*(2*n+1)*K ∧
      ∀ (D : Ring G n) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : Ring G n) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : Ring G n => univ.image fun i => (D i,D)
  let whole := fun x => (A x).biUnion allMarks

  have a (D : Ring G n) : (allMarks D).card ≤ 2*n+1 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  have w (x : V) : (whole x).card ≤ K*(2*n+1) := by
    rw [← size x]
    exact Hit.union_bound (A x) allMarks _ (fun D _ => a D)
  refine ⟨marks ∪ F.biUnion whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := Hit.union_bound F whole _ (fun v _ => w v)
    exact (card_union_le _ _).trans ((Nat.add_le_add cU cF).trans_eq (by ring))
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr
      ⟨D,live _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩)

end OddFarCycles.Star
namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
variable {V I : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

/-- Each star has three possible entrances, its center and its two
children. The entrance must have its incoming neighbor outside the cycle.
At least one unit of mass is available per star, in units of the number
of labelled cycles containing any one vertex. -/
theorem select [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (Ring G n)) {K : ℕ} (size : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (a b : I → Option Bool → V) (inj : Function.Injective (Function.uncurry a))
    (parent : ∀ i j, b i (some j) = a i none)
    (all : ∀ i v, G.Adj (a i none) v →
      v=b i none ∨ v=a i (some true) ∨ v=a i (some false))
    (F : Finset V) (U : Finset (V × Ring G n)) (t : Port n) (budget : U.card + F.card*(2*n+1)*K < Fintype.card I*K) :
    ∃ (i : I) (j : Option Bool) (D : Ring G n) (k : Port n),
      a i j = D k ∧ b i j ∉ Set.range D ∧ (D (k+t),D) ∉ U ∧ ∀ l, D l ∉ F := by
  classical
  obtain ⟨B,small,charge⟩ := obstruction A size mem F U t
  let use := fun z : I × Option Bool => A (a z.1 z.2) \ A (b z.1 z.2)
  have lower (i : I) : K ≤ ∑ j : Option Bool, (use (i,j)).card := by
    let X := A (a i none)
    have sub : X ⊆ use (i,none) ∪
        ((X \ A (a i (some true))) ∪ (X \ A (a i (some false)))) := by
      intro D hD
      obtain ⟨k,hk⟩ := (mem _ _).mp hD
      obtain ⟨v,hv,miss⟩ := exterior g hn hd D k
      have no : D ∉ A v := fun h => miss ((mem _ _).mp h)
      rw [hk] at hv
      rcases all i v hv with rfl|rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hD,no⟩))
    have sym (j : Bool) : (X \ A (a i (some j))).card = (use (i,some j)).card := by
      simp only [use,parent]
      exact reverse_count _ _ ((size _).trans (size _).symm)
    rw [Fintype.sum_option,Fintype.sum_bool]
    have lim := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [sym true,sym false,show X.card=K from size _] at lim
    exact lim
  by_contra noneGood
  have inside (z : I × Option Bool) (D : Ring G n) (h : D ∈ use z) :
      (a z.1 z.2,D) ∈ B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨k,hk⟩ := (mem _ _).mp h1
    rw [← hk]
    apply charge
    by_contra! bad
    exact noneGood ⟨z.1,z.2,D,k,hk.symm,fun hit => h2 ((mem _ _).mpr hit),bad⟩
  let f : (Σ z, ↥(use z)) → ↥B := fun p =>
    ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨z,⟨D,h⟩⟩ ⟨w,⟨E,k⟩⟩ eq
    have he : (a z.1 z.2,D) = (a w.1 w.2,E) := congrArg Subtype.val eq
    have hw : z=w := inj (Prod.mk.inj he).1
    have hD : D=E := (Prod.mk.inj he).2
    subst w E
    rfl
  have lim := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe,Fintype.sum_prod_type] at lim
  simp only [Fintype.card_coe] at lim
  have low : Fintype.card I * K ≤ B.card := by
    apply le_trans _ lim
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => lower i))
  exact not_lt_of_ge (low.trans small) budget

end OddFarCycles.Star

end

section

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (safe : Clear G d u w F) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + 2^(d-1)+16*(d+2) ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  obtain ⟨B,lim,blocked⟩ := safe
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    have he : (i.val,(none : Option Bool)) = (j.val,none) := T.inject hev
    exact Subtype.ext (Prod.mk.inj he).1
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have split : Y.card+X.card = Fintype.card I :=
    (card_sdiff_add_card_eq_card (subset_univ X)).trans card_univ
  refine ⟨X,by omega,?_⟩
  intro i hi j z hz ne badZ
  have center : z ∈ (T.walk i none).support := by
    cases j with
    | none => exact hz
    | some b => exact T.sub i b z hz ne
  exact (mem_filter.mp hi).2 (blocked _ _ e (T.valid i none)
    (by rw [T.length]; simp) ⟨z,center,badZ⟩)

variable [NeZero n]

/-- An incoming edge exterior to a shortest cycle ensures first contact.
Any earlier hit gives another short path from the contact along the cycle. -/
theorem first (g : LongGirth G n) (D : Ring G n) {x : V} (hx : x ∈ Set.range D)
    (p : G.Walk w x) (hp : p.IsPath) (lp : p.length ≤ n)
    (out : p.penultimate ∉ Set.range D) :
    ∀ z ∈ p.support, z ∈ Set.range D → z = x := by
  classical
  obtain ⟨i,rfl⟩ := hx
  rintro _ hz ⟨j,rfl⟩
  by_contra ne
  have h : D j ∈ p.reverse.support := by simpa using hz
  obtain ⟨q,hq,lq,ins⟩ := arc_shortest D i j
  have ht := p.reverse.length_takeUntil_le_length h
  rw [Walk.length_reverse] at ht
  have eq := g.unique (hp.reverse.takeUntil h) hq (by have := distance_bound i j; omega)
  apply out
  rw [← Walk.snd_reverse,← Walk.snd_takeUntil ne p.reverse h,eq]
  exact ins _ (q.getVert_mem_support 1)

omit [NeZero n] in
theorem shift (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    i ≠ i+(t : Port n) ∧ distance i (i+(t : Port n))=t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n+1)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  change distance i (i+a) = t
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : Ring G n)
    (big : 23 ≤ n) (eq : d+1=n) (edge : G.Adj u w) (F : Finset V)
    (budget : F.card*((d+1)*2+2*n+1) + 16*(d+2) < 2^(d-1))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : Ring G n) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  have size : F.card*((d+1)*2+2*n+1) < Fintype.card X := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    omega
  obtain ⟨A,K,pos,sz,mem⟩ := uniform ht C
  obtain ⟨U,cu,ready⟩ := sparse g (by omega) hd A sz mem d (by omega) F
  have overall : U.card+F.card*(2*n+1)*K < Fintype.card X*K := by
    apply lt_of_le_of_lt (Nat.add_le_add_right cu _)
    exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right size pos)
  let a := fun (i : X) j => T.point i.val j
  let b := fun (i : X) j => (T.walk i.val j).penultimate
  have inj : Function.Injective (Function.uncurry a) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : (i.val,j)=(k.val,l) := T.inject h
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
  obtain ⟨i,j,D,k,he,out,good,avoid⟩ :=
    select g (by omega) hd A sz mem a b inj (fun i => T.parent i.val) (fun i => T.all i.val)
      F U (t : Port n) overall
  let p := T.walk i.val j
  have hp : p.IsPath := (T.valid i.val j).of_cons
  have lp : p.length ≤ d+1 := by
    unfold p
    rw [T.length]
    cases j <;> simp
  have fresh := first g D ⟨k,he.symm⟩ p hp (by omega) out
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D,k,k+(t : Port n),p.copy rfl he,?_,?_,?_,?_,avoid,ne,dt,ready D _ good⟩
  · rwa [Walk.isPath_copy]
  · rwa [Walk.length_copy]
  · rw [Walk.support_copy]
    intro z hz
    by_cases h : z=T.point i.val j
    · rw [h,show T.point i.val j = D k from he]
      exact avoid k
    exact free _ i.property j z hz h
  · rw [Walk.support_copy]
    exact fun z hz hm => (fresh z hz hm).trans he

end OddFarCycles.Star
end

section

/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace OddFarCycles
open SimpleGraph OddSignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+3) ∧
      p.snd ∈ Set.range C ∧ ∀ z ∈ p.support, z ∈ Set.range C ∨ z ∈ q.support := by
  classical
  rcases hv with ⟨k,rfl⟩ | mem
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j k
    refine ⟨p,hp,by have := distance_bound j k; omega,?_,fun z hz => Or.inl (ins z hz)⟩
    exact ins _ (p.getVert_mem_support 1)
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j i
    have vm : v ∈ q.reverse.support := by simpa using mem
    let r := q.reverse.takeUntil v vm
    have sub (z : V) (hz : z ∈ r.support) : z ∈ q.support := by
      simpa using q.reverse.support_takeUntil_subset_support vm hz
    have bound : r.length ≤ q.length := by
      simpa only [Walk.length_reverse] using q.reverse.length_takeUntil_le_length vm
    refine ⟨p.append r,paste hp (hq.reverse.takeUntil vm)
      (fun z h h' => touch z (sub z h') (ins z h)),?_,?_,?_⟩
    · rw [Walk.length_append]; have := (show distance j i = distance i j by simp [distance,min_comm]); omega
    · rw [snd_first p r (C.injective.ne ne)]
      exact ins _ (p.getVert_mem_support 1)
    · intro z hz
      exact ((Walk.mem_support_append_iff p r).mp hz).imp (ins z) (sub z)

/-- If an exit returns to its own sector at this greater depth,
the endpoint is in that sector or one step away. Charge its entire
closed neighborhood to the clearance allowance. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d+1=n) {w : V}
    (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 4*(d+2))
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  let nbr := fun v => insert v (G.neighborFinset v)
  have bnd (v : V) : (nbr v).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    rw [card_neighborFinset_eq_degree,hd]
  have one {v z : V} (p : G.Walk v z) (h : p.length ≤ 1) : z ∈ nbr v := by
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons e p =>
      cases p with
      | nil => exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e)
      | cons => simp at h
  have cap := Hit.union_bound A nbr _ (fun x _ => bnd x)
  refine ⟨B ∪ A.biUnion nbr,(Finset.card_union_le _ _).trans (by omega),?_⟩
  rintro z p e hp len ⟨v,hv,hT⟩
  rcases sub v hT with inside|bad
  · obtain ⟨r,hr,lr,snd,_⟩ := returns C ne dt q hq lq touch v inside
    let s := p.takeUntil v hv
    have ls : s.length ≤ p.length := p.length_takeUntil_le_length hv
    have hs : (Walk.cons e s).IsPath := (hp.of_cons.takeUntil hv).cons
      (fun h => ((Walk.cons_isPath_iff _ _).mp hp).2 (p.support_takeUntil_subset_support hv h))
    have long : 2*n+1 ≤ (Walk.cons e s).length+r.length := by
      apply le_of_not_gt
      intro h
      have same := g.unique hs hr h
      rw [← same,Walk.snd_cons] at snd
      exact outside snd
    have split : s.length+(p.dropUntil v hv).length=p.length := by
      rw [← Walk.length_append]
      exact congrArg Walk.length (p.take_spec hv)
    rw [Walk.length_cons] at long
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,cover _ inside,one (p.dropUntil v hv) (by omega)⟩)
  · exact Finset.mem_union_left _ (miss _ p e hp len ⟨v,hv,bad⟩)

lemma variations {w : V} (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : i ≠ j)
    (q : G.Walk w (C i)) (hq : q.IsPath)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (A : Finset V) (subset : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (t : ℕ) (ht : distance i j = t) (x : ℕ) (hx : x ≤ 1) :
    Route G A w (C j) (q.length+t+1+(2*n+1-2*t)*x) := by
  obtain ⟨p,hp,lp,ins⟩ := around C i j (decide (x=1)) (fun _ => ne)
  refine ⟨q.append p,paste hq hp (fun z hm h => touch z hm (ins z h)),?_,?_⟩
  · rw [Walk.length_append,lp,arcLength,ht]
    have := distance_bound i j
    interval_cases x <;> simp
    omega
  · intro z hz
    exact subset _ (((Walk.mem_support_append_iff q p).mp hz).symm.imp (ins _) id)

end OddFarCycles

namespace OddFarCycles
open SimpleGraph OddSignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

structure Sector (G : SimpleGraph V) (n d t : ℕ) (w : V) where
  area : Finset V
  stop : V
  size : area.card ≤ 3*n+2
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n)
  toStop : ∀ v ∈ area, Near G area v stop (2*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+4
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + (2*n+1-2*t)*x)

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : (cycleGraph (2*n+1)).Copy G)
    (big : 23 ≤ n) (eq : d+1=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card*((d+1)*2+2*n+1) + 16*(d+2) < 2^(d-1))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd ht C big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n+2 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n+1)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Near.weaken {S T : Finset V} {x y : V} {a b : ℕ}
    (p : Near G S x y a) (sub : S ⊆ T) (le : a ≤ b) : Near G T x y b := by
  obtain ⟨p,l,h⟩ := p
  exact ⟨p,l.trans le,fun z hz => sub (h z hz)⟩

lemma Near.cross [DecidableEq V] {S T : Finset V} {x y z w : V} {a b c : ℕ}
    (p : Near G S x y a) (q : Near G T z w b) (e : G.Adj y z)
    (le : a+b+1 ≤ c) : Near G (S ∪ T) x w c := by
  obtain ⟨p,lp,hp⟩ := p
  obtain ⟨q,lq,hq⟩ := q
  refine ⟨p.append (Walk.cons e q),by rw [Walk.length_append,Walk.length_cons]; omega,?_⟩
  rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  exact fun v hv => Finset.mem_union.mpr ((List.mem_append.mp hv).imp (hp v) (hq v))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

def Rich (G : SimpleGraph V) (n d cap : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ f : G ≃g G, f x = y) (C : (cycleGraph (2*n+1)).Copy G)
    (big : 23 ≤ n) (eq : d+1=n) (cap : ℕ)
    (room : (cap*n*n+3*n+2)*((d+1)*2+2*n+1) + 16*(d+2) < 2^(d-1)) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n+2) : f*((d+1)*2+2*n+1) + 16*(d+2) < 2^(d-1) :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) room
  obtain ⟨S,a,h,hs,next⟩ := sector g hd ht C big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n+2 :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := sector g hd ht C big eq h (S.area ∪ F) (lim _ sz2)
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n+4 := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+((2*n-3)*x+(2*n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+((2*n-3)*x+(2*n-1)*y) =
      S.base+(2*n-3)*x+(T.base+(2*n-1)*y) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end OddFarCycles
end

section
namespace OddFarCycles.Chain
variable {a r q u z n : ℕ}

/-- A parity correction exchanges some of q small coins for larger ones
and, if needed, omits one small coin. -/
theorem adjust (odd : a%2 = 1) (hi : q ≤ r) (room : u+a < 2*q) :
    ∃ x ≤ r, ∃ y ≤ r, a*q+u = a*x+(a+2)*y := by
  by_cases h : u%2=0
  · let y := u/2
    have hy : 2*y=u := by dsimp [y]; omega
    have bound : y ≤ q := by omega
    refine ⟨q-y,by omega,y,by omega,?_⟩
    rw [Nat.mul_sub,Nat.add_mul]
    have hmul := Nat.mul_le_mul_left a bound
    omega
  · let y := (u+a)/2
    have hy : 2*y=u+a := by dsimp [y]; omega
    have bound : y+1 ≤ q := by omega
    refine ⟨q-(y+1),by omega,y,by omega,?_⟩
    rw [Nat.mul_sub,Nat.mul_succ,Nat.add_mul]
    have hmul := Nat.mul_le_mul_left a bound
    rw [Nat.mul_succ] at hmul
    omega

theorem lower (odd : a%2=1) (cap : a+1 ≤ r) (hlo : a*a ≤ z)
    (hhi : z ≤ (a+1)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = a*x+(a+2)*y := by
  by_cases h : z ≤ a*r
  · let q := z/a
    let u := z%a
    have pos : 0 < a := by omega
    have hu : u < a := Nat.mod_lt _ pos
    have he : a*q+u=z := Nat.div_add_mod z a
    have low : a ≤ q := (Nat.le_div_iff_mul_le pos).mpr hlo
    have high : q ≤ r := Nat.le_of_mul_le_mul_left (by omega : a*q ≤ a*r) pos
    rw [← he]
    exact adjust odd high (by omega)
  · let u := z-a*r
    have he : a*r+u=z := by dsimp [u]; omega
    rw [Nat.add_mul,Nat.one_mul] at hhi
    rw [← he]
    exact adjust odd le_rfl (by omega)

/-- Equal coefficient caps allow reflection about the midpoint. -/
theorem central (odd : a%2=1) (cap : a+1 ≤ r) (hlo : a*a ≤ z)
    (hhi : z+a*a ≤ a*r+(a+2)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = a*x+(a+2)*y := by
  by_cases h : z ≤ (a+1)*r
  · exact lower odd cap hlo h
  let w := a*r+(a+2)*r-z
  have he : a*r+(a+2)*r = 2*((a+1)*r) := by ring
  have low : a*a ≤ w := by dsimp [w]; omega
  have high : w ≤ (a+1)*r := by dsimp [w]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := lower odd cap low high
  refine ⟨r-x,by omega,r-y,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  have hmx := Nat.mul_le_mul_left a hx
  have hmy := Nat.mul_le_mul_left (a+2) hy
  dsimp [w] at hxy
  omega

/-- Enough complete blocks give a dyadic length independently of the
parity of the base route. -/
theorem gate {m : ℕ} (hn : 24 ≤ n) (hr : 6*n+24 ≤ r)
    (hm : m ≤ (2*n+6)*r+10*n+1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + ((2*n-3)*x+(2*n-1)*y) := by
  let a := 2*n-3
  have hnn := Nat.mul_le_mul_right n hn
  have ht : a*a = 4*(n*n) - 12*n + 9 := by
    dsimp [a]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,
      show 2*n*(2*n)=4*(n*n) by ring,show 2*n*3=6*n by ring,show 3*(2*n)=6*n by ring]
    omega
  have hab : a+2=2*n-1 := by dsimp [a]; omega
  have hbound : m+3*(a*a) ≤ a*r+(a+2)*r := by
    have h1 := Nat.mul_le_mul_left (2*n-10) hr
    have h2 : (2*n-10)*(6*n+24) = 12*(n*n)+48*n-(60*n+240) := by
      rw [Nat.sub_mul,show 2*n*(6*n+24)=12*(n*n)+48*n by ring,show 10*(6*n+24)=60*n+240 by ring]
    rw [h2,Nat.sub_mul,Nat.mul_assoc] at h1
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    rw [hab,show a*r=(2*n-3)*r from rfl,Nat.sub_mul (2*n) 3 r,Nat.sub_mul (2*n) 1 r,Nat.one_mul,Nat.mul_assoc 2 n r]
    omega
  obtain ⟨k,hlo,hhi⟩ := OddLargeFactorArithmetic.dyadic_interval (m+a*a) (by omega)
  have hz : a*a ≤ 2^k-m := by omega
  have hz' : 2^k-m+a*a ≤ a*r+(a+2)*r := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by dsimp [a]; omega : a%2=1) (by omega) hz hz'
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hlo <;> omega
  refine ⟨k,hk,x,hx,y,hy,?_⟩
  rw [← hab]
  change 2^k=m+(a*x+(a+2)*y)
  omega

end OddFarCycles.Chain
end

namespace OddFarCycles
theorem room {n d : ℕ} (hn : 24 ≤ n) (eq : d+1=n) :
    (44*n*n+3*n+2)*((d+1)*2+2*n+1)+16*(d+2) < 2^(d-1) := by
  let K (k : ℕ) := (44*k*k+3*k+2)*(4*k+1)+16*(k+1)
  have grow (k : ℕ) (hk : 24 ≤ k) : K k < 2^(k-2) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [K]
    | succ k hk ih =>
      have scale : K (k+1) ≤ K k * 2 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
        rw [hz]
        unfold K
        ring_nf
        omega
      rw [show k+1-2=k-2+1 by omega,pow_succ]
      exact scale.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))
  rw [show d-1=n-2 by omega,show d+2=n+1 by omega,show (d+1)*2+2*n+1=4*n+1 by omega]
  exact grow n hn
end OddFarCycles

section
section

/-
A partial route counts the vertices visited after leaving its initial vertex.
When it returns to that vertex, its length is the length of the resulting cycle.
-/
namespace OddFarCycles
open SimpleGraph
namespace Chain
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def Part (G : SimpleGraph V) (S : Finset V) (a b : V) (m : ℕ) : Prop :=
  (a = b ∧ m = 0) ∨ ∃ t, G.Adj a t ∧ Route G S t b m

variable {S T : Finset V} {a b c e : V} {m l : ℕ}

theorem Part.extend [DecidableEq V] (p : Part G S a b m) (q : Route G T c e l)
    (h : G.Adj b c) (hd : Disjoint S T) : Part G (S ∪ T) a e (m+l) := by
  right
  rcases p with ⟨rfl,rfl⟩ | ⟨t,ht,pp⟩
  · rw [zero_add]
    obtain ⟨w,hw,lw,sw⟩ := q
    exact ⟨c,h,w,hw,lw,fun z hz => Finset.mem_union.mpr (Or.inr (sw z hz))⟩
  · exact ⟨t,ht,pp.join q h hd⟩

theorem Part.close (p : Part G S a a m) (hm : 3 ≤ m) : cycleGraph m ⊑ G := by
  rcases p with ⟨_,h⟩ | ⟨t,ht,w,hw,lw,_⟩
  · omega
  have hl : w.support.length = m := w.length_support.trans lw
  obtain ⟨C,_⟩ := OddSignedFactor.cycle_of_circular_list G w.support (by omega)
    hw.support_nodup w.isChain_adj_support (fun _ => by simpa using ht)
  rw [← hl]
  exact ⟨C⟩

theorem contact [DecidableEq V] (B A : Block G n) (h : ¬Disjoint B.area A.area) :
    ∃ q ≤ 10*n+1, Route G (B.area ∪ A.area) B.start A.stop q := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨p,lp,sp⟩ := B.fromStart z hz
  obtain ⟨q,lq,sq⟩ := A.toStop z hz'
  let w := p.append q
  have len : w.bypass.length ≤ p.length + q.length :=
    w.length_bypass_le_length.trans_eq (Walk.length_append p q)
  refine ⟨w.bypass.length+1, by omega, w.bypass, w.bypass_isPath, rfl, ?_⟩
  intro x hx
  have ha := (Walk.mem_support_append_iff p q).mp (w.support_bypass_subset_support hx)
  exact Finset.mem_union.mpr (ha.imp (sp x) (sq x))

end Chain
end OddFarCycles
end

section

/- Blocks are listed from newest to oldest. A contact with the first old
block that meets a proposed extension leaves a long intervening prefix. -/
namespace OddFarCycles.Chain
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

def patch : List (Block G n) → Finset V
  | [] => ∅
  | B::xs => patch xs ∪ B.area

theorem patch_append (xs ys : List (Block G n)) : patch xs ⊆ patch (xs++ys) := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    simp only [List.cons_append,patch]
    exact Finset.union_subset_union ih (Finset.Subset.refl _)

theorem patch_head (xs ys : List (Block G n)) (A : Block G n) :
    A.area ⊆ patch (xs++A::ys) := by
  induction xs with
  | nil => exact Finset.subset_union_right
  | cons B xs ih => exact ih.trans Finset.subset_union_left

theorem patch_take (xs : List (Block G n)) (k : ℕ) :
    patch (xs.take k) ⊆ patch (xs.take (k+1)) := by
  induction xs generalizing k with
  | nil => simp
  | cons B xs ih =>
    cases k with
    | zero => simp [patch]
    | succ k =>
      simp only [List.take_succ_cons,patch]
      exact Finset.union_subset_union (ih k) (Finset.Subset.refl _)

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ (6*n+4)*xs.length := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    rw [patch,List.length_cons,Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih B.size)

def recent (xs : List (Block G n)) := patch (xs.take (6*n+24))

theorem recent_size (hn : 24 ≤ n) (xs : List (Block G n)) : (recent xs).card ≤ 44*n*n := by
  unfold recent
  refine (patch_size _).trans ?_
  rw [List.length_take]
  refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
  have h := Nat.mul_le_mul_right n hn
  rw [show (6*n+4)*(6*n+24)=36*(n*n)+168*n+96 by ring,Nat.mul_assoc 44]
  omega

theorem recent_cons (B : Block G n) (xs : List (Block G n)) :
    ∀ z ∈ recent (B::xs), z ∈ B.area ∨ z ∈ recent xs := by
  unfold recent
  generalize 6*n+24=k
  cases k with
  | zero => simp [patch]
  | succ k =>
    rw [List.take_succ_cons,patch]
    intro z hz
    exact ((Finset.mem_union.mp hz).imp_left (fun h => patch_take xs k h)).symm

theorem patch_prefix (xs ys : List (Block G n)) (A : Block G n) {k : ℕ}
    (h : xs.length < k) : A.area ⊆ patch ((xs++A::ys).take k) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => exact Finset.subset_union_right
  | cons B xs ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => exact (ih (k:=k) (by omega)).trans Finset.subset_union_left

theorem first_contact (B : Block G n) (xs : List (Block G n))
    (touch : ¬ Disjoint B.area (patch xs)) :
    ∃ pre A post, xs = pre ++ A::post ∧ Disjoint (patch pre) B.area ∧
      ¬ Disjoint B.area A.area := by
  induction xs with
  | nil => simp [patch] at touch
  | cons C xs ih =>
    by_cases h : Disjoint B.area C.area
    · obtain ⟨pre,A,post,he,hd,ha⟩ :=
        ih (fun hp => touch (Finset.disjoint_union_right.mpr ⟨hp,h⟩))
      exact ⟨C::pre,A,post,congrArg (List.cons C) he,
        Finset.disjoint_union_left.mpr ⟨hd,h.symm⟩,ha⟩
    · exact ⟨[],C,xs,rfl,by simp [patch],h⟩

end OddFarCycles.Chain
end

section

/- A segment has a base route and two independent counts of increments.
Each new block can contribute one increment of either kind, or both. -/
namespace OddFarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (2*n+6)*r ∧ ∀ x y : ℕ, x ≤ r → y ≤ r →
    Part G S a b (m + ((2*n-3)*x + (2*n-1)*y))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y hx hy
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y hx hy
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  have p := (routes i k hi hk).extend (B.routes j l hj hl) h hd
  rw [show m+B.base + ((2*n-3)*(i+j) + (2*n-1)*(k+l)) =
    (m + ((2*n-3)*i + (2*n-1)*k)) + (B.base + ((2*n-3)*j + (2*n-1)*l)) by ring]
  exact p

/-- For each old block, the prefix strictly newer than it realizes all
the lengths given by its choices and avoids that old block. -/
structure Valid (xs : List (Block G n)) (b : V) : Prop where
  size : xs.length ≤ (patch xs).card
  segment : ∀ pre A post, xs = pre ++ A::post →
    Disjoint (patch pre) A.area ∧ Choices G n (patch pre) A.stop b pre.length

theorem valid_nil (b : V) : Valid (G:=G) (n:=n) [] b := by
  refine ⟨Nat.zero_le _,?_⟩
  intro pre A post h
  simp at h

theorem Valid.extend {xs : List (Block G n)} (hv : Valid xs b) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint B.area (patch xs)) :
    Valid (B::xs) B.stop := by
  constructor
  · rw [List.length_cons,patch,Finset.card_union_of_disjoint hd.symm]
    exact Nat.add_le_add hv.size (Finset.card_pos.mpr ⟨_,B.enters⟩)
  intro pre A post hpre
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact ⟨by simp [patch],no_choices _ _ _ _⟩
  | cons C pre =>
    simp only [List.cons_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    obtain ⟨sep,choices⟩ := hv.segment pre A post rfl
    have dA := Finset.disjoint_of_subset_right (patch_head pre post A) hd
    have dpre := Finset.disjoint_of_subset_right (patch_append pre (A::post)) hd
    exact ⟨Finset.disjoint_union_left.mpr ⟨sep,dA⟩, choices.extend B h dpre.symm⟩

end OddFarCycles.Chain
end

section

/- The first contact cannot be recent, so the intervening segment has
enough choices of length. Finiteness forces a contact eventually. -/
namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

namespace Chain
variable [DecidableEq V]

theorem close_segment {b : V} {r : ℕ} {S : Finset V}
    (hn : 24 ≤ n) (B A : Block G n)
    (h : G.Adj b B.start) (meeting : ¬ Disjoint B.area A.area)
    (hr : 6*n+24 ≤ r) (choices : Choices G n S A.stop b r)
    (hd : Disjoint S (B.area ∪ A.area)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,hm,hm',routes⟩ := choices
  obtain ⟨q,hq,back⟩ := contact B A meeting
  have cycles (x y : ℕ) (hx : x ≤ r) (hy : y ≤ r) :
      cycleGraph (m+q+((2*n-3)*x + (2*n-1)*y)) ⊑ G := by
    rw [add_right_comm m q]
    exact ((routes x y hx hy).extend back h hd).close (by omega)
  obtain ⟨k,hk,x,hx,y,hy,he⟩ := gate hn hr (by omega : m+q ≤ (2*n+6)*r+10*n+1)
  exact ⟨k,hk,he.symm ▸ cycles x y hx hy⟩

theorem collision {b : V} {xs : List (Block G n)}
    (hn : 24 ≤ n) (hv : Valid xs b)
    (B : Block G n) (h : G.Adj b B.start)
    (fresh : Disjoint B.area (recent xs)) (touch : ¬ Disjoint B.area (patch xs)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨pre,A,post,rfl,hB,meeting⟩ := first_contact B xs touch
  obtain ⟨hA,choices⟩ := hv.segment pre A post rfl
  have hr : 6*n+24 ≤ pre.length := le_of_not_gt fun hlt =>
    meeting (Finset.disjoint_of_subset_right (patch_prefix pre post A hlt) fresh)
  exact close_segment hn B A h meeting hr choices (Finset.disjoint_union_right.mpr ⟨hB,hA⟩)

end Chain

open Chain in
theorem dyadic [Fintype V] (hn : 24 ≤ n) (supply : Rich G n d 44)
    {u w : V} (h : G.Adj u w) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_contra none
  have grow (l : ℕ) : ∃ (xs : List (Block G n)) (b c : V), xs.length = l ∧
      Valid xs b ∧ G.Adj b c ∧ Clear G d b c (recent xs) := by
    induction l with
    | zero =>
      refine ⟨[],u,w,rfl,valid_nil u,h,?_⟩
      refine ⟨∅,by simp,?_⟩
      simp [recent,patch]
    | succ l ih =>
      obtain ⟨xs,b,c,len,hv,adj,clear⟩ := ih
      obtain ⟨B,a,enters,exits,fresh,next⟩ :=
        supply b c adj (recent xs) (recent_size hn xs) clear
      have edge : G.Adj b B.start := enters.symm ▸ adj
      have sep : Disjoint B.area (patch xs) :=
        Classical.byContradiction fun hit => none (collision hn hv B edge fresh hit)
      exact ⟨B::xs,B.stop,a,by simp [len],hv.extend B edge sep,exits,next _ (recent_cons B xs)⟩
  obtain ⟨xs,b,_,len,hv,_,_⟩ := grow (Fintype.card V + 1)
  have large := hv.size.trans (Finset.card_le_univ _)
  omega

end OddFarCycles
end

namespace OddFarCycles
open SimpleGraph

/-- The vertex-transitive cubic odd-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (large : 49 ≤ G.girth) (odd : Odd G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := odd
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n+1) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-1
  have make := supply g hd ht C (d := d) (by omega) (by dsimp [d]; omega)
    44 (room (by omega) (by dsimp [d]; omega))
  exact dyadic (by omega) make (C.toHom.map_rel (OddSignedFactor.next_port 0))

end OddFarCycles

end
end

open SimpleGraph in
theorem cubic_transitive_large_girth {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (large : 48 ≤ G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases Nat.even_or_odd G.girth with even|odd
  · exact FarCycles.even_high G hd ht large even
  · have ne := Nat.odd_iff.mp odd
    exact OddFarCycles.high G hd ht (by omega) odd

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro V G _ _ hd ht large
  exact cubic_transitive_large_girth G hd ht large
