import PJ25U4W2_ShanDensePasch25U4W2Core

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks)
def p25U4W2PilotReps : List (List Mask) := [[3073,4609], [3073,4612], [3073,4640]]
def p25U4W2PilotTab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,7,3,2,6,5,4,1,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,8,10,9,12,11,13]),
  (1,[3,7,0,5,6,2,1,4,8,10,9,12,11,13]),
  (1,[0,7,3,2,6,5,4,1,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (0,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[3,7,0,5,6,2,1,4,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[5,4,3,2,1,0,7,6,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,7,3,2,6,5,4,1,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,7,3,2,6,5,4,1,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (2,[2,1,0,5,4,3,7,6,10,8,9,12,13,11]),
  (1,[3,7,0,5,6,2,1,4,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (2,[2,1,0,5,4,3,7,6,10,9,8,13,12,11]),
  (1,[3,7,0,5,6,2,1,4,10,9,8,13,12,11]),
  (1,[0,7,3,2,6,5,4,1,9,8,10,11,13,12]),
  (2,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (0,[2,6,5,0,7,3,4,1,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (1,[0,7,3,2,6,5,4,1,9,10,8,13,11,12]),
  (2,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (0,[2,6,5,0,7,3,4,1,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[3,7,0,5,6,2,1,4,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (0,[5,4,3,2,1,0,7,6,9,8,10,11,13,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[3,7,0,5,6,2,1,4,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (0,[5,4,3,2,1,0,7,6,9,10,8,13,11,12])
]
def p25U4W2PilotBits : List Bool :=
  (p24F2Prefixes [100,137]).zipWith (p24F2SymCheck [100,137] p25U4W2PilotReps) p25U4W2PilotTab
theorem p25U4W2PilotPrefixCount : (p24F2Prefixes [100,137]).length = 48 := by decide +kernel
theorem p25U4W2PilotLen : (p24F2Prefixes [100,137]).length = p25U4W2PilotTab.length := by decide +kernel
private theorem p25U4W2PilotSize : p25U4W2PilotBits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p25U4W2PilotChunk0 : (p25U4W2PilotBits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p25U4W2PilotChunk1 : ((p25U4W2PilotBits.drop 35).take 35).all id = true := by decide +kernel
theorem p25U4W2PilotChecked : p25U4W2PilotBits.all id = true := by
  apply all_from_35_chunks p25U4W2PilotBits 2 p25U4W2PilotSize
  intro j hj
  have he : j=0 ∨ j=1 := by omega
  rcases he with rfl | rfl
  · exact p25U4W2PilotChunk0
  · exact p25U4W2PilotChunk1

private theorem p25U4W2PilotRepCap {R : List Mask} (hR : R ∈ p25U4W2PilotReps) :
    R.Nodup ∧ R.countP (fun t => hasTwoOn paschF t == false) = 0 ∧ p24U5ACap [100,137] R < 15 := by
  simp only [p25U4W2PilotReps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl <;> decide +kernel

theorem p25U4W2InCensus : (4,2,15) ∈ paschDegreeProfiles 25 := by decide +kernel

/-- Coverage-only pilot: the actual shape cannot supply fifteen A-mixed triples.
    There is no general suffix search, and no omitted A slot is specified. -/
theorem PaschCompletion.no25U4W2Seed100137 {H E : List Mask} (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,_,hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p25U4W2PilotLen p25U4W2PilotChecked
  obtain ⟨hn,hA,hCap⟩ := p25U4W2PilotRepCap hR
  have hNeed := (hNew.p24U5_prefix hn hSub).2
  rw [hv',hA,Nat.sub_zero] at hNeed
  exact (Nat.not_le_of_lt hCap) hNeed

#print axioms p25U4W2PilotPrefixCount
#print axioms p25U4W2PilotChecked
#print axioms p25U4W2InCensus
#print axioms PaschCompletion.no25U4W2Seed100137
end ShanDenseSemantics.PJ25U4W2
