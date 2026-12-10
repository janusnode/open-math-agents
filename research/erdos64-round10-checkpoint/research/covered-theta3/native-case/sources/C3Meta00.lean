import C3Targets
import PackedTraceSoundness
namespace C3Meta00
open SimpleGraph Function OddContact Fin.NatCast
abbrev edges := C3Targets.edges00
abbrev H := natEdgeGraph 30 edges
def codes : Fin 30 → ℕ := ![267577658562847336621377180305630100585717844821676096,2041462602624445454694546063659664789164226256960,24325326045490301997477375468349599258646049448534081,48650652090980771477683019663263164364516855699480706,72975978136471070816713737393880026396194260462088387,145951770685432466497548575052319780852406706112577796,170277279418628555712914689226249210494505351931777349,194602608318612944150077086588665253567993691602706824,218927934409412521250893641127357371334527846012711497,243253260454902820590564059618012465779619540475355786,705434454911433452973134927775378090757663501476213451,243253245955878813520145180860319416837378389221310464,72975978136470898017115655031542334688425387978666179,291903912545883762210099376352602267875944600213439244,316229238591374064249115124154405831152886223226590029,389205031140335459929300764991920998838196099324896144,413530542773335088763363401773407970461422019585832017,437855868818825647301838811384778000532534278337143954,462181194864315514641431973514398208159242086133871827,1555597303683147302910765518891266342912,145951956272943091018679038942749906697950199331447189,413530542773335433033414391809961179307890987068626001,24455979652172598723407265139965985716179906817429569,535917339439348646291509131393287729963963298308777366,608133151114248778111971193246950919091211659630179799,632458475710190639546502070430467474721332969928230424,656783708984580915656587174595049594895537208633431641,681103097679669728385884528090589065109352823533446812,705048433299453992966172951456720606404504724482414429,705054372093386253419153387277969838333995575197344394]
def distance : Fin 30 → Fin 30 → ℕ := ![![0,1,2,3,4,5,6,5,4,3,2,1,4,5,6,5,4,3,2,1,5,4,2,3,4,5,6,5,4,3],![1,0,1,2,3,4,5,6,5,4,3,2,3,4,5,6,5,4,3,2,6,5,1,2,3,4,5,6,5,4],![2,1,0,1,2,3,4,5,6,5,4,3,2,3,4,5,6,5,4,3,5,6,2,3,4,5,6,7,6,5],![3,2,1,0,1,2,3,4,5,6,5,4,1,2,3,4,5,6,5,4,4,5,3,4,5,6,7,8,7,6],![4,3,2,1,0,1,2,3,4,5,6,5,2,3,4,5,6,5,6,5,3,4,4,5,6,7,8,9,8,7],![5,4,3,2,1,0,1,2,3,4,5,6,3,4,5,6,5,4,5,6,2,3,5,6,7,8,9,8,7,6],![6,5,4,3,2,1,0,1,2,3,4,5,4,5,6,5,4,3,4,5,1,2,6,7,8,9,8,7,6,5],![5,6,5,4,3,2,1,0,1,2,3,4,5,6,7,6,5,4,5,6,2,3,7,8,9,8,7,6,5,4],![4,5,6,5,4,3,2,1,0,1,2,3,6,7,8,7,6,5,6,5,3,4,6,7,8,7,6,5,4,3],![3,4,5,6,5,4,3,2,1,0,1,2,7,8,9,8,7,6,5,4,4,5,5,6,7,6,5,4,3,2],![2,3,4,5,6,5,4,3,2,1,0,1,6,7,8,7,6,5,4,3,5,6,4,5,6,5,4,3,2,1],![1,2,3,4,5,6,5,4,3,2,1,0,5,6,7,6,5,4,3,2,6,5,3,4,5,6,5,4,3,2],![4,3,2,1,2,3,4,5,6,7,6,5,0,1,2,3,4,5,6,5,5,6,4,5,6,7,8,9,8,7],![5,4,3,2,3,4,5,6,7,8,7,6,1,0,1,2,3,4,5,6,6,5,5,6,7,8,9,10,9,8],![6,5,4,3,4,5,6,7,8,9,8,7,2,1,0,1,2,3,4,5,5,4,6,7,8,9,10,11,10,9],![5,6,5,4,5,6,5,6,7,8,7,6,3,2,1,0,1,2,3,4,4,3,7,8,9,10,11,10,9,8],![4,5,6,5,6,5,4,5,6,7,6,5,4,3,2,1,0,1,2,3,3,2,6,7,8,9,10,9,8,7],![3,4,5,6,5,4,3,4,5,6,5,4,5,4,3,2,1,0,1,2,2,1,5,6,7,8,9,8,7,6],![2,3,4,5,6,5,4,5,6,5,4,3,6,5,4,3,2,1,0,1,3,2,4,5,6,7,8,7,6,5],![1,2,3,4,5,6,5,6,5,4,3,2,5,6,5,4,3,2,1,0,4,3,3,4,5,6,7,6,5,4],![5,6,5,4,3,2,1,2,3,4,5,6,5,6,5,4,3,2,3,4,0,1,7,8,9,10,9,8,7,6],![4,5,6,5,4,3,2,3,4,5,6,5,6,5,4,3,2,1,2,3,1,0,6,7,8,9,10,9,8,7],![2,1,2,3,4,5,6,7,6,5,4,3,4,5,6,7,6,5,4,3,7,6,0,1,2,3,4,5,6,5],![3,2,3,4,5,6,7,8,7,6,5,4,5,6,7,8,7,6,5,4,8,7,1,0,1,2,3,4,5,6],![4,3,4,5,6,7,8,9,8,7,6,5,6,7,8,9,8,7,6,5,9,8,2,1,0,1,2,3,4,5],![5,4,5,6,7,8,9,8,7,6,5,6,7,8,9,10,9,8,7,6,10,9,3,2,1,0,1,2,3,4],![6,5,6,7,8,9,8,7,6,5,4,5,8,9,10,11,10,9,8,7,9,10,4,3,2,1,0,1,2,3],![5,6,7,8,9,8,7,6,5,4,3,4,9,10,11,10,9,8,7,6,8,9,5,4,3,2,1,0,1,2],![4,5,6,7,8,7,6,5,4,3,2,3,8,9,10,9,8,7,6,5,7,8,6,5,4,3,2,1,0,1],![3,4,5,6,7,6,5,4,3,2,1,2,7,8,9,8,7,6,5,4,6,7,5,6,5,4,3,2,1,0]]
def oracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := packedTraceOracle (by decide) codes
def lengths (u v : Fin 30) : Option ℕ := some (distance u v)
def next (u v : Fin 30) : Fin 30 :=
  ⟨packedCell codes u v % 30, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem distance_zero : ∀ u v : Fin 30, distance u v=0 ↔ u=v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem distance_bound : ∀ u v : Fin 30, distance u v ≤ 30 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem local_step : ∀ u v : Fin 30, u≠v →
    H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := by
  intro u
  fin_cases u <;> decide

theorem oracle_facts (u v : Fin 30) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    30 u (distance_bound u v)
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

def center : Fin 30 := 1
def portP : Fin 30 := 2
def portQ : Fin 30 := 22
def unused : Fin 30 := 0
def S : Finset (Fin 30) := {0,1,2,22}
def facesData : Fin 6 → Fin 12 → Fin 30 := ![![0,11,10,9,8,7,6,20,21,17,18,19],![0,1,2,3,4,5,6,7,8,9,10,11],![0,1,2,3,4,5,6,20,21,17,18,19],![0,1,2,3,12,13,14,15,16,17,18,19],![3,4,5,6,20,21,17,16,15,14,13,12],![0,1,22,23,24,25,26,27,28,29,10,11]]
set_option maxRecDepth 100000 in
theorem faces_injective : ∀ i, Injective (facesData i) := by decide
set_option maxRecDepth 100000 in
theorem faces_next : ∀ i j, H.Adj (facesData i j) (facesData i (j+1)) := by decide
def faceCopy (i : Fin 6) : (cycleGraph 12).Copy H := copyOfNext H (facesData i) (faces_injective i) (faces_next i)
def faces : List ((cycleGraph 12).Copy H) := (List.finRange 6).map faceCopy
def neighbors : Fin 30 → Finset (Fin 30) := ![{1,11,19},{0,2,22},{1,3},{2,4,12},{3,5},{4,6},{5,7,20},{6,8},{7,9},{8,10},{9,11,29},{0,10},{3,13},{12,14},{13,15},{14,16},{15,17},{16,18,21},{17,19},{0,18},{6,21},{17,20},{1,23},{22,24},{23,25},{24,26},{25,27},{26,28},{27,29},{10,28}]
set_option maxRecDepth 100000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide
set_option maxRecDepth 100000 in
theorem bounds : ∀ e∈edges, e.1<30 ∧ e.2<30 ∧ e.1≠e.2 := by decide
theorem adjP : H.Adj portP center := by decide
theorem adjQ : H.Adj center portQ := by decide
theorem adjUnused : H.Adj center unused := by decide
theorem ports_ne : portP≠portQ := by decide
theorem unusedP : unused≠portP := by decide
theorem unusedQ : unused≠portQ := by decide
set_option maxRecDepth 100000 in
theorem S_eq : S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ)) := by decide
set_option maxRecDepth 100000 in
theorem cover : CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ := by decide
theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin 30), CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  fin_cases j
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
#print axioms oracle_valid
#print axioms lengths_valid
#print axioms cover
#print axioms face_miss
end C3Meta00
