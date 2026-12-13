import Universe20
import Complete20

/-!
# Erdős–Gyárfás for finite cubic vertex-transitive bipartite graphs of girth 20

Written for @janusnode. The conclusion uses the walk and IsCycle API.
No restriction on connectivity or on the number of vertices is needed.
-/
open SimpleGraph

theorem Twenty.bipartite_girth_twenty
    (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hb : G.IsBipartite) (hg : G.girth = 20) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k :=
  Twenty.Scope.transport Twenty.cubic_transitive_twenty V G hd ht hb hg

#print axioms Twenty.bipartite_girth_twenty
