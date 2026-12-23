import ShanDensePaschWrapper
import ShanDenseFanoMinusTurbo
import ShanDenseFanoMinusOrbitWitnessChunks

namespace ShanDenseSemantics.PJ24U4W0
open ShanDenseSearch (quickRun)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem pasch_24_u4_w0_quick_seed100_193 :
    quickRun 4 (paschPartialSeed [100,193]) (paschSlots [100,193]) 0 16 = false :=
  by decide +kernel

end ShanDenseSemantics.PJ24U4W0

namespace ShanDenseSemantics.PJ24U4W0

/-- All length-k subsequences, preserving the order of the input. -/
def paschChoose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: xs => (paschChoose k xs).map (a :: ·) ++ paschChoose (k+1) xs

theorem paschChoose_complete {α : Type} {D L : List α} (h : D.Sublist L) :
    D ∈ paschChoose D.length L := by
  induction h with
  | slnil => simp [paschChoose]
  | @cons l₁ l₂ a _ ih =>
    cases l₁ with
    | nil => simp [paschChoose]
    | cons b bs =>
      simp only [List.length_cons, paschChoose, List.mem_append]
      exact Or.inr ih
  | cons_cons a h ih =>
    simp only [List.length_cons, paschChoose, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, ih, rfl⟩

def paschViableSeeds (u : Nat) : List (List Mask) :=
  (paschChoose (u-2) paschPureADomain).filter fun D =>
    ShanDenseSearch.seedOK 4 (paschPartialSeed D)

def paschCheckProfile (u w v : Nat) : Bool :=
  (paschViableSeeds u).all fun D => !(paschRow D w v)

def paschCheckAll (m : Nat) : Bool :=
  (paschDegreeProfiles m).all fun p => paschCheckProfile p.1 p.2.1 p.2.2

theorem paschRowsChecked_of_checks (h24 : paschCheckAll 24 = true)
    (h25 : paschCheckAll 25 = true) : PaschRowsChecked := by
  intro D w v hsub _ _ hd hw hv hm
  let m := D.length + 6 + w + v
  have hc : paschCheckAll m = true := by rcases hm with h | h <;> simp_all [m]
  have hp : (D.length + 2, w, v) ∈ paschDegreeProfiles m :=
    paschDegreeProfiles_complete (by omega) (by omega) hw (by dsimp [m]; omega) (by omega)
  have hu := List.all_eq_true.mp hc _ hp
  change paschCheckProfile (D.length + 2) w v = true at hu
  have hmem := paschChoose_complete hsub
  have hx : D ∈ paschChoose (D.length + 2 - 2) paschPureADomain := by simpa using hmem
  by_cases hseed : ShanDenseSearch.seedOK 4 (paschPartialSeed D) = true
  · have hD : D ∈ paschViableSeeds (D.length + 2) :=
      List.mem_filter.mpr ⟨hx, hseed⟩
    have := List.all_eq_true.mp hu D hD
    simpa using this
  · simp [paschRow, Bool.eq_false_iff.mpr hseed]

open FanoMinus (rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def paschTwoReps : List (List Mask) := [[100,137],[100,140],[100,193],[73,82]]

def paschTwoCert : List (Nat × List Label) := [
  (3, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,5,4,2,0,1,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,2,0,1,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,5,4,2,0,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,2,0,1,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,5,4,3,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,4,5,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,2,0,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,2,0,1,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,4,3,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,4,3,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,2,1,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,0,2,1,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,1,2,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,5,4,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,5,3,4,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,3,4,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,2,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,2,1,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,1,2,0,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,5,4,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,5,4,3,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,0,2,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,2,1,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,1,2,0,6,7,8,9,10,11,12,13]),
  (1, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,5,4,3,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,4,5,3,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,4,5,3,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,1,2,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,1,0,2,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,5,3,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,1,2,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,1,0,2,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,1,0,2,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,4,5,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,4,5,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,4,5,3,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,1,2,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,1,2,0,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,5,4,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,5,4,3,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,1,2,0,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,1,0,2,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,1,0,2,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,1,0,2,7,6,8,9,10,11,12,13])
]

def paschTwoCheck (D : List Mask) (c : Nat × List Label) : Bool :=
  match paschTwoReps[c.1]? with
  | none => false
  | some R =>
    let f := rowPerm c.2
    decide (c.2.Nodup ∧ c.2.length = 14) &&
    (basePasch.map (renameMask f)).isPerm basePasch &&
    (D.map (renameMask f)).isPerm R &&
    (List.finRange 14).all (fun p => decide ((f p).val < 8 ↔ p.val < 8))

def paschTwoChecks : List Bool :=
  (paschViableSeeds 4).zipWith paschTwoCheck paschTwoCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoSeedsLength : (paschViableSeeds 4).length = 180 := by decide +kernel

theorem paschTwoCertLength : paschTwoCert.length = 180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChecksLength : paschTwoChecks.length ≤ 35*6 := by
  unfold paschTwoChecks
  rw [List.length_zipWith, paschTwoSeedsLength, paschTwoCertLength]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk0 : ((paschTwoChecks.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk1 : ((paschTwoChecks.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk2 : ((paschTwoChecks.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk3 : ((paschTwoChecks.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk4 : ((paschTwoChecks.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk5 : ((paschTwoChecks.drop (35*5)).take 35).all id = true := by decide +kernel

theorem paschTwoChecks_ok : paschTwoChecks.all id = true := by
  apply all_from_35_chunks paschTwoChecks 6 paschTwoChecksLength
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact paschTwoChunk0
  · exact paschTwoChunk1
  · exact paschTwoChunk2
  · exact paschTwoChunk3
  · exact paschTwoChunk4
  · exact paschTwoChunk5

def PaschSeedOrbitTwo : Prop :=
  ∀ {D : List Mask}, D ∈ paschViableSeeds 4 →
    ∃ R ∈ paschTwoReps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((basePasch.map (renameMask f)).Perm basePasch) ∧
      ((D.map (renameMask f)).Perm R) ∧ (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

theorem paschTwoOrbitCertified : PaschSeedOrbitTwo := by
  intro D hD
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ (paschTwoSeedsLength.trans paschTwoCertLength.symm)
    paschTwoChecks_ok hD
  cases he : paschTwoReps[c.1]? with
  | none => simp [paschTwoCheck,he] at hc
  | some R =>
    unfold paschTwoCheck at hc
    rw [he] at hc
    obtain ⟨abc,hs⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hDmap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨ha,hBase⟩ := Bool.and_eq_true_iff.mp ab
    have hL : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true ha
    obtain ⟨hi,hsurj⟩ := rowPerm_bijection hL.2 hL.1
    have hR := List.getElem?_eq_some_iff.mp he
    refine ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hsurj,
      List.isPerm_iff.mp hBase,List.isPerm_iff.mp hDmap,?_⟩
    intro p
    exact of_decide_eq_true (List.all_eq_true.mp hs p (List.mem_finRange p))

#print axioms paschTwoOrbitCertified
end ShanDenseSemantics.PJ24U4W0

namespace ShanDenseSemantics.PJ24U4W0
open ShanDenseSearch

def PaschCompletion (H D E : List Mask) : Prop :=
  H.Nodup ∧ (∀ t ∈ H, triple t) ∧ Linear H ∧ ¬HasFour H ∧
  RemainderBound 4 H ∧ MinDegree H ∧ (paschPartialSeed D ++ E).Perm H ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschA) → t ∈ paschPartialSeed D) ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschF) → t ∈ paschPartialSeed D)

theorem paschFHasTwo_distinct {t : Mask} : hasTwoOn paschF t = true ↔
    ∃ p q : Label, 8 ≤ p.val ∧ 8 ≤ q.val ∧ p ≠ q ∧ bit t p ∧ bit t q := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,hij,hiT,hjT⟩ := hasTwoOn_true.mp h
    have hiF := mem_paschF.mp hi
    have hjF := mem_paschF.mp hj
    exact ⟨⟨i,hiF.2⟩,⟨j,hjF.2⟩,hiF.1,hjF.1,
      fun h => Nat.ne_of_lt hij (congrArg Fin.val h),hiT,hjT⟩
  · rintro ⟨p,q,hp,hq,hneq,hpT,hqT⟩
    have hne : p.val≠q.val := fun he => hneq (Fin.ext he)
    apply hasTwoOn_true.mpr
    by_cases h : p.val < q.val
    · exact ⟨p.val,mem_paschF.mpr ⟨hp,p.isLt⟩,q.val,mem_paschF.mpr ⟨hq,q.isLt⟩,h,hpT,hqT⟩
    · exact ⟨q.val,mem_paschF.mpr ⟨hq,q.isLt⟩,p.val,mem_paschF.mpr ⟨hp,p.isLt⟩,by omega,hqT,hpT⟩

theorem paschRename_hasTwo {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hSide : ∀ p : Label, (f p).val<8 ↔ p.val<8) (t : Mask) :
    hasTwoOn paschF (renameMask f t) = hasTwoOn paschF t := by
  apply Bool.eq_iff_iff.mpr
  rw [paschFHasTwo_distinct,paschFHasTwo_distinct]
  constructor
  · rintro ⟨x,y,hx,hy,hne,hxT,hyT⟩
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    have hp : 8 ≤ p.val := by have hh := (hSide p).mpr; omega
    have hq : 8 ≤ q.val := by have hh := (hSide q).mpr; omega
    exact ⟨p,q,hp,hq,fun h => hne (congrArg f h),(bit_rename_at hi).mp hxT,(bit_rename_at hi).mp hyT⟩
  · rintro ⟨p,q,hp,hq,hne,hpT,hqT⟩
    have hp' : 8 ≤ (f p).val := by have hh := (hSide p).mp; omega
    have hq' : 8 ≤ (f q).val := by have hh := (hSide q).mp; omega
    exact ⟨f p,f q,hp',hq',fun h => hne (hi h),(bit_rename_at hi).mpr hpT,(bit_rename_at hi).mpr hqT⟩

private theorem paschPerm_seedBase (D : List Mask) :
    (paschPartialSeed D).Perm (basePasch ++ D) := by
  change ((paschAnchors ++ D) ++ paschFixed).Perm ((paschAnchors ++ paschFixed) ++ D)
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem PaschCompletion.rename {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm R)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    PaschCompletion (H.map (renameMask f)) R (E.map (renameMask f)) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (htr t ht).1
  have hSeed : ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed R) := by
    apply ((paschPerm_seedBase D).map (renameMask f)).trans
    rw [List.map_append]
    exact (hBase.append hDmap).trans (paschPerm_seedBase R).symm
  have hPX := hp.map (renameMask f)
  rw [List.map_append] at hPX
  refine ⟨rename_nodup hi hb hn,?_,rename_linear hi hlin,rename_noFour hi hb hno,
    rename_remainderBound hi hb hcap,rename_minDegree hi hs hdeg,
    (hSeed.append_right _).symm.trans hPX,?_,?_⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (htr q hq)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschA := by
      intro x hx
      exact mem_paschA.mpr ((side x).mp (mem_paschA.mp (hSide (f x) ((bit_rename_at hi).mpr hx))))
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hA q hq sq,rfl⟩)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschF := by
      intro x hx
      have hf' := (mem_paschF.mp (hSide (f x) ((bit_rename_at hi).mpr hx))).1
      have hh := (side x).mpr
      exact mem_paschF.mpr ⟨by omega,x.isLt⟩
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hF q hq sq,rfl⟩)

theorem PaschCompletion.row {H D E : List Mask} (h : PaschCompletion H D E) :
    paschRow D (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hN := hp.symm.nodup hn
  obtain ⟨_,hEN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hEN
    (fun t ht => hp.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hp.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin hA hF
  have hPH := (hPerm.append_left (paschPartialSeed D)).trans hp
  have hMD : minDegree (paschPartialSeed D ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPH]
    exact (search_minDegree_iff H).mpr hdeg
  exact paschRow_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD (hCounts true) (hCounts false)

theorem PaschCompletion.quickRow {H D E : List Mask} (h : PaschCompletion H D E) :
    quickRun 4 (paschPartialSeed D) (paschSlots D) (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hN := hp.symm.nodup hn
  obtain ⟨_,hEN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hEN
    (fun t ht => hp.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hp.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin hA hF
  have hPH := (hPerm.append_left (paschPartialSeed D)).trans hp
  have hMD : minDegree (paschPartialSeed D ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPH]
    exact (search_minDegree_iff H).mpr hdeg
  have hr := quickRun_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD
  rwa [hCounts true,hCounts false] at hr

theorem PaschCompletion.renamedRow {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm R)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    paschRow R (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  have hr := (h.rename hi hs hBase hDmap side).row
  simpa only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side] using hr

private def paschAvailableA (L : List Mask) : List Mask :=
  (chooseTwo paschA).filter (fun p => L.all (linearPairB p))

theorem literal_pasch_completion {H : List Mask} (hm : 24 ≤ H.length)
    (hbase : basePasch ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) :
    ∃ D E : List Mask, D.Sublist paschPureADomain ∧ D.length ≤ 3 ∧
      E.countP (fun t => hasTwoOn paschF t == true) ≤ 3 ∧
      E.countP (fun t => hasTwoOn paschF t == false) + 3*(D.length+2) ≤ 28 ∧
      H.length = D.length+6+E.countP (fun t => hasTwoOn paschF t == true)+
        E.countP (fun t => hasTwoOn paschF t == false) ∧ PaschCompletion H D E := by
  let D := paschPureADomain.filter (fun t => H.contains t)
  have hDinfo (t : Mask) : t ∈ D ↔ t ∈ H ∧
      (∀ i : Label, bit t i → i.val ∈ paschA) ∧ t ≠ 7 ∧ t ≠ 56 := by
    constructor
    · intro ht
      obtain ⟨hDom,hH⟩ := List.mem_filter.mp ht
      obtain ⟨hLo,hValid⟩ := List.mem_filter.mp hDom
      have hB : t < 256 := List.mem_range.mp hLo
      have h7 : t ≠ 7 := by
        intro h
        subst t
        simp at hValid
      have h56 : t ≠ 56 := by
        intro h
        subst t
        simp at hValid
      refine ⟨List.contains_iff_mem.mp hH,?_,h7,h56⟩
      intro i hbit
      apply mem_paschA.mpr
      by_cases h : i.val < 8
      · exact h
      · have hp : t < 2^i.val :=
          Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (n:=2) (i:=8) (j:=i.val)
            (by decide) (Nat.le_of_not_gt h))
        have h0 := Nat.testBit_lt_two_pow hp
        change t.testBit i.val = true at hbit
        simp [h0] at hbit
    · rintro ⟨hH,hA,h7,h56⟩
      apply List.mem_filter.mpr
      exact ⟨pureA_in_Pasch_domain (htr t hH) hA h7 h56
        (hlin t hH 7 (hbase (by decide)) h7) (hlin t hH 56 (hbase (by decide)) h56),
        List.contains_iff_mem.mpr hH⟩
  have hDsub : D.Sublist paschPureADomain := List.filter_sublist
  have hDN : D.Nodup := (show paschPureADomain.Nodup from by decide +kernel).filter _
  have hDlin : Linear D := fun x hx y hy hne =>
    hlin x ((hDinfo x).mp hx).1 y ((hDinfo y).mp hy).1 hne
  let low := paschAnchors ++ D
  let seed := paschPartialSeed D
  have hLowH : low ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hbase (List.mem_append_left paschFixed hh)
    · exact ((hDinfo t).mp hh).1
  have hLowB : ∀ t ∈ low, t < 256 ∧ (support t).length = 3 := by
    intro t ht
    have hTriple := htr t (hLowH ht)
    refine ⟨?_,hTriple.2⟩
    rcases List.mem_append.mp ht with hh | hh
    · simp [paschAnchors] at hh
      rcases hh with rfl | rfl <;> decide
    · exact mask_bound_from_side (k:=8) hTriple.1
        (fun i hi => mem_paschA.mp (((hDinfo t).mp hh).2.1 i hi))
  have hLowN : low.Nodup := by
    apply no_dup_append_of_neq (show paschAnchors.Nodup from by decide) hDN
    intro x hx y hy he
    subst y
    obtain ⟨_,_,hx7,hx56⟩ := (hDinfo x).mp hy
    simp [paschAnchors] at hx
    exact hx.elim hx7 hx56
  have hSeedH : seed ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hLowH hh
    · exact hbase (List.mem_append_right paschAnchors hh)
  have hSeedN : seed.Nodup := by
    apply no_dup_append_of_neq hLowN (show paschFixed.Nodup from by decide)
    intro x hx y hy he
    subst y
    have hxB := (hLowB x hx).1
    simp [paschFixed] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact (show ¬ ((1792 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((6400 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((10752 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((13312 : Nat) < 256) by decide) hxB
  have hPureA : ∀ t ∈ H, (∀ i : Label, bit t i → i.val ∈ paschA) → t ∈ seed := by
    intro t ht htA
    by_cases he : t = 7 ∨ t = 56
    · have htAnc : t ∈ paschAnchors := by simpa [paschAnchors] using he
      exact List.mem_append_left _ (List.mem_append_left _ htAnc)
    · have htD := (hDinfo t).mpr ⟨ht,htA,fun h => he (.inl h),fun h => he (.inr h)⟩
      exact List.mem_append_left _ (List.mem_append_right _ htD)
  have hPureF : ∀ t ∈ H, (∀ i : Label, bit t i → i.val ∈ paschF) → t ∈ seed := by
    intro t ht htF
    exact List.mem_append_right _ (only_fixed_on_PaschF hbase hcap ht htF)
  let E := H.filter (fun t => !seed.contains t)
  have hEinfo (t : Mask) : t ∈ E ↔ t ∈ H ∧ t ∉ seed := by simp [E]
  have hEperm : (seed ++ E).Perm H := by
    apply (List.perm_ext_iff_of_nodup _ hn).mpr
    · intro t
      constructor
      · intro ht
        rcases List.mem_append.mp ht with he | he
        · exact hSeedH he
        · exact ((hEinfo t).mp he).1
      · intro ht
        by_cases hs : t ∈ seed
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ ((hEinfo t).mpr ⟨ht,hs⟩)
    · apply no_dup_append_of_neq hSeedN (hn.filter _)
      intro a ha b hb hh
      subst b
      exact ((hEinfo a).mp hb).2 ha
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i hA hF =>
    Nat.not_le_of_lt (mem_paschA.mp hA) (mem_paschF.mp hF).1
  obtain ⟨Z,hFits,hZ,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide)) (fun i h => (mem_paschF.mp h).2)
    hSep (hn.filter _) (fun t ht => ((hEinfo t).mp ht).1)
    hSeedH (fun t ht => ((hEinfo t).mp ht).2) htr hlin hPureA hPureF
  have hFit : ShanDenseSearch.Fits (paschSlots D) Z := hFits
  let w := E.countP (fun t => hasTwoOn paschF t == true)
  let v := E.countP (fun t => hasTwoOn paschF t == false)
  have hw := ShanDenseSearch.fits_count hFit true (fun _ => true)
  have hv := ShanDenseSearch.fits_count hFit false (fun _ => true)
  rcases pasch_slot_counts (D := D) (fun t ht => (hLowB t ht).1) with ⟨hwCap,hvCap⟩
  rw [hCounts true,hwCap] at hw
  rw [hCounts false,hvCap] at hv
  change w ≤ 3 at hw
  change v ≤ (paschAvailableA low).length at hv
  have hpBudget : (paschAvailableA low).length + 3*low.length = 28 :=
    paschA_pair_budget hLowN hLowB
      (fun t ht q hq hne => hlin t (hLowH ht) q (hLowH hq) hne)
  have huLen : low.length = D.length+2 := by simp [low,paschAnchors]
  rw [huLen] at hpBudget
  have hSeedLen : seed.length = D.length+6 := by
    change (low ++ paschFixed).length = D.length+6
    rw [List.length_append,huLen]
    rfl
  have hLen := hEperm.length_eq
  rw [List.length_append,hSeedLen] at hLen
  have hPart := bool_count_partition E (hasTwoOn paschF)
  change w+v = E.length at hPart
  exact ⟨D,E,hDsub,by omega,hw,by omega,by omega,
    ⟨hn,htr,hlin,hno,hcap,hdeg,hEperm,hPureA,hPureF⟩⟩

#print axioms PaschCompletion.renamedRow
#print axioms literal_pasch_completion
end ShanDenseSemantics.PJ24U4W0
namespace ShanDenseSemantics.PJ24U4W0

theorem PaschCompletion.two_orbit_row {H D E : List Mask} (h : PaschCompletion H D E)
    (hSub : D.Sublist paschPureADomain) (hLength : D.length = 2) :
    ∃ R ∈ paschTwoReps,
      paschRow R (E.countP (fun t => hasTwoOn paschF t == true))
        (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  have hM := paschChoose_complete hSub
  rw [hLength] at hM
  have hSeed := (Bool.and_eq_true_iff.mp h.row).1
  have hD : D ∈ paschViableSeeds 4 := List.mem_filter.mpr ⟨hM,hSeed⟩
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschTwoOrbitCertified hD
  exact ⟨R,hR,h.renamedRow hi hs hBase hDmap hSide⟩

theorem PaschCompletion.two_orbit_exclusion {H D E : List Mask} {w v : Nat}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLength : D.length = 2)
    (hW : E.countP (fun t => hasTwoOn paschF t == true) = w)
    (hV : E.countP (fun t => hasTwoOn paschF t == false) = v)
    (rows : ∀ R ∈ paschTwoReps, paschRow R w v = false) : False := by
  obtain ⟨R,hR,hRow⟩ := h.two_orbit_row hSub hLength
  rw [hW,hV,rows R hR] at hRow
  contradiction

#print axioms PaschCompletion.two_orbit_exclusion
end ShanDenseSemantics.PJ24U4W0

namespace ShanDenseSemantics.PJ24U4W0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pasch_24_u4_w0_seed100_137 :
    paschRow [100,137] 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pasch_24_u4_w0_seed100_140 :
    paschRow [100,140] 0 16 = false := by decide +kernel

#print axioms pasch_24_u4_w0_seed100_137
#print axioms pasch_24_u4_w0_seed100_140
end ShanDenseSemantics.PJ24U4W0
open ShanDenseSemantics ShanDenseSearch
namespace ShanDenseSemantics.PJ24U4W0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem pasch_24_u4_w0_seed73_82_viable :
    seedOK 4 (paschPartialSeed [73,82]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pasch_24_u4_w0_seed73_82 :
    paschRow [73,82] 0 16 = false := by decide +kernel
#print axioms pasch_24_u4_w0_seed73_82_viable
#print axioms pasch_24_u4_w0_seed73_82
private def initSlots7382 : List Slot :=
  (paschSlots [73,82]).map fun (k,o) =>
    (k,o.filter (admissible 4 (paschPartialSeed [73,82])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pasch_24_u4_w0_seed73_82_only15 :
    (live initSlots7382 false).length = 15 := by decide +kernel

/-- The kernel-checked false result rules out actual completions fitting this seed,
    not merely an arbitrary intermediate encoding. -/
theorem no_fits_pasch_24_u4_w0_seed73_82
    {H : List ShanDenseSearch.Mask} {Z : List (Bool × ShanDenseSearch.Mask)}
    (coh : Coherent 4 H)
    (fit : Fits (paschSlots [73,82]) Z)
    (hM : ∀ e ∈ paschPartialSeed [73,82] ++ Z.map Prod.snd, e ∈ H)
    (hN : (paschPartialSeed [73,82] ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (paschPartialSeed [73,82] ++ Z.map Prod.snd) = true)
    (hF : pCount Z true (fun _ => true) = 0)
    (hA : pCount Z false (fun _ => true) = 16) : False := by
  have yes := paschRow_of_fits coh fit hM hN hD hF hA
  rw [pasch_24_u4_w0_seed73_82] at yes
  contradiction

#print axioms pasch_24_u4_w0_seed73_82_only15
#print axioms no_fits_pasch_24_u4_w0_seed73_82
end ShanDenseSemantics.PJ24U4W0
namespace ShanDenseSemantics.PJ24U4W0

theorem paschTwoCertificateBuckets :
    ([0,1,2,3] : List Nat).map (fun i => paschTwoCert.countP (fun c => c.1 == i)) =
      [36,36,72,36] := by decide +kernel

theorem PaschCompletion.profile24_u4_w0_of_last {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 2)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16)
    (last : paschRow [100,193] 0 16 = false) : False := by
  apply h.two_orbit_exclusion hSub hLen hw hv
  intro R hR
  simp [paschTwoReps] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact pasch_24_u4_w0_seed100_137
  · exact pasch_24_u4_w0_seed100_140
  · exact last
  · exact pasch_24_u4_w0_seed73_82

#print axioms paschTwoCertificateBuckets
#print axioms PaschCompletion.profile24_u4_w0_of_last
end ShanDenseSemantics.PJ24U4W0

namespace ShanDenseSemantics.PJ24U4W0
open ShanDenseSearch (quickRun)

private theorem paschBool_conflict (x : Bool) (hY : x = true) (hN : x = false) : False :=
  Bool.noConfusion (hY.symm.trans hN)

private theorem paschTwoCases {R : List Mask} (hR : R ∈ paschTwoReps) :
    R = [100,137] ∨ R = [100,140] ∨ R = [100,193] ∨ R = [73,82] := by
  simpa [paschTwoReps] using hR

private theorem paschAllFourImpossible {R : List Mask} (hR : R ∈ paschTwoReps) :
    paschRow R 0 16 = true →
      quickRun 4 (paschPartialSeed R) (paschSlots R) 0 16 = true → False := by
  rcases paschTwoCases hR with rfl | rfl | rfl | rfl
  · exact fun hr _ => paschBool_conflict _ hr pasch_24_u4_w0_seed100_137
  · exact fun hr _ => paschBool_conflict _ hr pasch_24_u4_w0_seed100_140
  · exact fun _ hq => paschBool_conflict _ hq pasch_24_u4_w0_quick_seed100_193
  · exact fun hr _ => paschBool_conflict _ hr pasch_24_u4_w0_seed73_82

/-- The entire m=24, u=4, w=0 Pasch profile is impossible. The sole
    nontrivial representative uses the independently proved complete quick DFS. -/
theorem PaschCompletion.profile24_u4_w0 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 2)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) : False := by
  have hM := paschChoose_complete hSub
  rw [hLen] at hM
  have hSeed := (Bool.and_eq_true_iff.mp h.row).1
  have hD : D ∈ paschViableSeeds 4 := List.mem_filter.mpr ⟨hM,hSeed⟩
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschTwoOrbitCertified hD
  have hc := h.rename hi hs hBase hDmap hSide
  have hr := hc.row
  have hq := hc.quickRow
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide,hw,hv] at hr hq
  exact paschAllFourImpossible hR hr hq

#print axioms pasch_24_u4_w0_quick_seed100_193
#print axioms PaschCompletion.profile24_u4_w0
end ShanDenseSemantics.PJ24U4W0
