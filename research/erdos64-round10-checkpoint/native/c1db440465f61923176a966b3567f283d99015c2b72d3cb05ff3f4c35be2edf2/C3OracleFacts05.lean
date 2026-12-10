import C3Oracle05G00
import C3Oracle05G01
import C3Oracle05G02
import C3Oracle05G03
import C3Oracle05G04
import C3Oracle05G05
namespace C3Meta05
open SimpleGraph OddContact
theorem all_rows : ∀ u : Fin 43, RowGood u := by
  intro u
  fin_cases u
  · exact row_good00
  · exact row_good01
  · exact row_good02
  · exact row_good03
  · exact row_good04
  · exact row_good05
  · exact row_good06
  · exact row_good07
  · exact row_good08
  · exact row_good09
  · exact row_good10
  · exact row_good11
  · exact row_good12
  · exact row_good13
  · exact row_good14
  · exact row_good15
  · exact row_good16
  · exact row_good17
  · exact row_good18
  · exact row_good19
  · exact row_good20
  · exact row_good21
  · exact row_good22
  · exact row_good23
  · exact row_good24
  · exact row_good25
  · exact row_good26
  · exact row_good27
  · exact row_good28
  · exact row_good29
  · exact row_good30
  · exact row_good31
  · exact row_good32
  · exact row_good33
  · exact row_good34
  · exact row_good35
  · exact row_good36
  · exact row_good37
  · exact row_good38
  · exact row_good39
  · exact row_good40
  · exact row_good41
  · exact row_good42
theorem distance_zero (u v : Fin 43) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 43) : distance u v≤43 := (all_rows u).2.1 v
theorem local_step (u v : Fin 43) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h
theorem oracle_facts (u v : Fin 43) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    43 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

#print axioms oracle_valid
#print axioms lengths_valid
end C3Meta05
