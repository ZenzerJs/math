import PJ24U4W2_ShanDensePasch24U4W2Seed100137
import PJ24U4W2_ShanDensePasch24U4W2Seed100140
import PJ24U4W2_ShanDensePasch24U4W2Seed100193
import PJ24U4W2_ShanDensePasch24U4W2Seed7382

namespace ShanDenseSemantics.PJ24U4W2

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
end ShanDenseSemantics.PJ24U4W2

namespace ShanDenseSemantics.PJ24U4W2
open ShanDenseSearch (seedOK)
private theorem p24U4W2AllSeedCases {D : List Mask} (h : D ∈ paschTwoReps) :
    D = [100,137] ∨ D = [100,140] ∨ D = [100,193] ∨ D = [73,82] := by
  simpa [paschTwoReps] using h

/-- Physical exclusion of the signed Pasch profile (m,u,w,v)=(24,4,2,14). -/
theorem PaschCompletion.profile24_u4_w2 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 2)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  have hM := paschChoose_complete hSub
  rw [hLen] at hM
  have hSeed : seedOK 4 (paschPartialSeed D) = true := (Bool.and_eq_true_iff.mp h.row).1
  have hD : D ∈ paschViableSeeds 4 := List.mem_filter.mpr ⟨hM,hSeed⟩
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschTwoOrbitCertified hD
  have hActual := h.rename hi hs hBase hDmap hSide
  have hCounts (b : Bool) : (E.map (renameMask f)).countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  have hw' := (hCounts true).trans hw
  have hv' := (hCounts false).trans hv
  rcases p24U4W2AllSeedCases hR with rfl|rfl|rfl|rfl
  · exact hActual.no24U4W2Seed100137 hw' hv'
  · exact hActual.no24U4W2Seed100140 hw' hv'
  · exact hActual.no24U4W2Seed100193 hw' hv'
  · exact hActual.no24U4W2Seed7382 hw' hv'

#print axioms PaschCompletion.profile24_u4_w2
end ShanDenseSemantics.PJ24U4W2
