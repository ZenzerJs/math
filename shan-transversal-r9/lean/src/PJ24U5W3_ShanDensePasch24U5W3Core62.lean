import ShanDensePaschWrapper
import ShanDenseFanoMinusOrbitWitnessChunks
import ShanDenseFanoMinusOrbitSemantic

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U5W3_pilot_suffix :
    let old := paschPartialSeed [100,137,146] ++ [3076,4612,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
theorem p24U5W3InCensus : (5,3,12) ∈ paschDegreeProfiles 24 := by decide +kernel
#print axioms p24U5W3_pilot_suffix
#print axioms p24U5W3InCensus
end ShanDenseSemantics.PJ24U5W3
namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3Easy100137148 :
    quickRun 4 (paschPartialSeed [100,137,148]) (paschSlots [100,137,148]) 3 12 = false :=
  by decide +kernel
#print axioms p24W3Easy100137148
end ShanDenseSemantics.PJ24U5W3
namespace ShanDenseSemantics.PJ24U5W3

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


open FanoMinus (rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)
open ShanDenseSearch (linearPair seedOK admissible)

def paschLinearityB : List Mask → Bool
  | [] => true
  | t::L => L.all (linearPair t) && paschLinearityB L

theorem paschLinearityB_of_seedOK {L : List Mask} (h : seedOK 4 L = true) :
    paschLinearityB L = true := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have hh : (admissible 4 L t && seedOK 4 L) = true := h
    obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp hh
    unfold admissible at ha
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ha).1,ih hs⟩

theorem paschLinearityB_sublist {D L : List Mask} (h : D.Sublist L)
    (hL : paschLinearityB L = true) : paschLinearityB D = true := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    exact ih (Bool.and_eq_true_iff.mp hL).2
  | cons_cons a h ih =>
    obtain ⟨hOld,hTail⟩ := Bool.and_eq_true_iff.mp hL
    exact Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr (fun t ht => List.all_eq_true.mp hOld t (h.subset ht)),ih hTail⟩

def paschThreeSeeds : List (List Mask) :=
  (paschChoose 3 paschPureADomain).filter paschLinearityB

theorem paschThreeSeeds_complete {D : List Mask}
    (hD : D.Sublist paschPureADomain) (hLen : D.length = 3)
    (hSeed : seedOK 4 (paschPartialSeed D) = true) :
    D ∈ paschThreeSeeds := by
  have hc := paschChoose_complete hD
  rw [hLen] at hc
  have hs : D.Sublist (paschPartialSeed D) := by
    exact (List.sublist_append_right paschAnchors D).trans (List.sublist_append_left _ paschFixed)
  exact List.mem_filter.mpr ⟨hc,paschLinearityB_sublist hs (paschLinearityB_of_seedOK hSeed)⟩

def paschThreeReps : List (List Mask) := [[100,137,146],[100,137,148],[100,137,194],[100,140,161],[100,140,193],[100,140,208],[137,146,164],[137,146,196]]

def paschThreePerms : List (List Label) := [
  [0,1,2,3,4,5,7,6,8,9,10,11,12,13],
  [0,2,1,5,3,4,7,6,8,9,10,11,12,13],
  [4,3,5,2,0,1,7,6,8,9,10,11,12,13],
  [2,0,1,3,5,4,7,6,8,9,10,11,12,13],
  [3,4,5,0,2,1,7,6,8,9,10,11,12,13],
  [2,0,1,4,3,5,7,6,8,9,10,11,12,13],
  [0,2,1,3,4,5,7,6,8,9,10,11,12,13],
  [3,4,5,0,1,2,7,6,8,9,10,11,12,13],
  [0,1,2,3,5,4,7,6,8,9,10,11,12,13],
  [4,5,3,2,0,1,7,6,8,9,10,11,12,13],
  [0,1,2,5,3,4,7,6,8,9,10,11,12,13],
  [2,1,0,3,5,4,7,6,8,9,10,11,12,13],
  [3,5,4,0,2,1,7,6,8,9,10,11,12,13],
  [2,1,0,4,3,5,7,6,8,9,10,11,12,13],
  [3,5,4,0,1,2,7,6,8,9,10,11,12,13],
  [0,2,1,5,4,3,7,6,8,9,10,11,12,13],
  [4,3,5,2,1,0,7,6,8,9,10,11,12,13],
  [2,0,1,4,5,3,7,6,8,9,10,11,12,13],
  [0,2,1,3,5,4,7,6,8,9,10,11,12,13],
  [2,0,1,3,4,5,7,6,8,9,10,11,12,13],
  [4,5,3,2,1,0,7,6,8,9,10,11,12,13],
  [0,1,2,5,4,3,7,6,8,9,10,11,12,13],
  [2,1,0,4,5,3,7,6,8,9,10,11,12,13],
  [2,1,0,3,4,5,7,6,8,9,10,11,12,13],
  [2,0,1,5,3,4,6,7,8,9,10,11,12,13],
  [5,4,3,2,0,1,6,7,8,9,10,11,12,13],
  [2,0,1,5,4,3,6,7,8,9,10,11,12,13],
  [5,4,3,2,1,0,6,7,8,9,10,11,12,13],
  [3,5,4,2,0,1,7,6,8,9,10,11,12,13],
  [3,5,4,2,1,0,7,6,8,9,10,11,12,13],
  [2,1,0,5,3,4,6,7,8,9,10,11,12,13],
  [5,3,4,2,0,1,6,7,8,9,10,11,12,13],
  [2,1,0,5,4,3,6,7,8,9,10,11,12,13],
  [5,3,4,2,1,0,6,7,8,9,10,11,12,13],
  [3,4,5,2,0,1,7,6,8,9,10,11,12,13],
  [3,4,5,2,1,0,7,6,8,9,10,11,12,13],
  [0,1,2,4,3,5,7,6,8,9,10,11,12,13],
  [2,0,1,5,3,4,7,6,8,9,10,11,12,13],
  [4,3,5,0,2,1,7,6,8,9,10,11,12,13],
  [0,2,1,4,3,5,7,6,8,9,10,11,12,13],
  [3,4,5,1,0,2,7,6,8,9,10,11,12,13],
  [0,1,2,4,5,3,7,6,8,9,10,11,12,13],
  [5,4,3,2,0,1,7,6,8,9,10,11,12,13],
  [1,0,2,5,3,4,7,6,8,9,10,11,12,13],
  [5,3,4,0,2,1,7,6,8,9,10,11,12,13],
  [1,2,0,3,5,4,7,6,8,9,10,11,12,13],
  [1,2,0,4,3,5,7,6,8,9,10,11,12,13],
  [1,0,2,3,4,5,7,6,8,9,10,11,12,13],
  [5,3,4,0,1,2,7,6,8,9,10,11,12,13],
  [2,0,1,5,4,3,7,6,8,9,10,11,12,13],
  [0,2,1,4,5,3,7,6,8,9,10,11,12,13],
  [4,3,5,0,1,2,7,6,8,9,10,11,12,13],
  [3,4,5,1,2,0,7,6,8,9,10,11,12,13],
  [5,4,3,2,1,0,7,6,8,9,10,11,12,13],
  [1,0,2,5,4,3,7,6,8,9,10,11,12,13],
  [1,2,0,4,5,3,7,6,8,9,10,11,12,13],
  [1,0,2,3,5,4,7,6,8,9,10,11,12,13],
  [1,2,0,3,4,5,7,6,8,9,10,11,12,13],
  [0,2,1,5,3,4,6,7,8,9,10,11,12,13],
  [4,5,3,2,0,1,6,7,8,9,10,11,12,13],
  [0,2,1,5,4,3,6,7,8,9,10,11,12,13],
  [4,5,3,2,1,0,6,7,8,9,10,11,12,13],
  [3,5,4,2,0,1,6,7,8,9,10,11,12,13],
  [3,5,4,2,1,0,6,7,8,9,10,11,12,13],
  [1,2,0,5,3,4,6,7,8,9,10,11,12,13],
  [1,2,0,5,4,3,6,7,8,9,10,11,12,13],
  [2,1,0,5,3,4,7,6,8,9,10,11,12,13],
  [4,5,3,0,2,1,7,6,8,9,10,11,12,13],
  [3,5,4,1,0,2,7,6,8,9,10,11,12,13],
  [5,3,4,2,0,1,7,6,8,9,10,11,12,13],
  [1,2,0,5,3,4,7,6,8,9,10,11,12,13],
  [5,4,3,0,2,1,7,6,8,9,10,11,12,13],
  [1,0,2,4,3,5,7,6,8,9,10,11,12,13],
  [5,3,4,1,0,2,7,6,8,9,10,11,12,13],
  [2,1,0,5,4,3,7,6,8,9,10,11,12,13],
  [4,5,3,0,1,2,7,6,8,9,10,11,12,13],
  [3,5,4,1,2,0,7,6,8,9,10,11,12,13],
  [5,3,4,2,1,0,7,6,8,9,10,11,12,13],
  [1,2,0,5,4,3,7,6,8,9,10,11,12,13],
  [1,0,2,4,5,3,7,6,8,9,10,11,12,13],
  [5,4,3,0,1,2,7,6,8,9,10,11,12,13],
  [5,3,4,1,2,0,7,6,8,9,10,11,12,13],
  [4,3,5,2,0,1,6,7,8,9,10,11,12,13],
  [0,1,2,5,3,4,6,7,8,9,10,11,12,13],
  [4,3,5,2,1,0,6,7,8,9,10,11,12,13],
  [0,1,2,5,4,3,6,7,8,9,10,11,12,13],
  [3,4,5,2,0,1,6,7,8,9,10,11,12,13],
  [3,4,5,2,1,0,6,7,8,9,10,11,12,13],
  [1,0,2,5,3,4,6,7,8,9,10,11,12,13],
  [1,0,2,5,4,3,6,7,8,9,10,11,12,13],
  [4,3,5,1,2,0,7,6,8,9,10,11,12,13],
  [4,5,3,1,2,0,7,6,8,9,10,11,12,13],
  [2,0,1,3,5,4,6,7,8,9,10,11,12,13],
  [2,1,0,3,5,4,6,7,8,9,10,11,12,13],
  [2,0,1,4,5,3,6,7,8,9,10,11,12,13],
  [2,1,0,4,5,3,6,7,8,9,10,11,12,13],
  [5,3,4,0,2,1,6,7,8,9,10,11,12,13],
  [5,4,3,0,2,1,6,7,8,9,10,11,12,13],
  [5,4,3,1,2,0,6,7,8,9,10,11,12,13],
  [5,3,4,1,2,0,6,7,8,9,10,11,12,13],
  [4,3,5,1,0,2,7,6,8,9,10,11,12,13],
  [5,4,3,1,2,0,7,6,8,9,10,11,12,13],
  [3,5,4,0,2,1,6,7,8,9,10,11,12,13],
  [0,2,1,3,5,4,6,7,8,9,10,11,12,13],
  [1,2,0,3,5,4,6,7,8,9,10,11,12,13],
  [0,2,1,4,5,3,6,7,8,9,10,11,12,13],
  [1,2,0,4,5,3,6,7,8,9,10,11,12,13],
  [4,5,3,0,2,1,6,7,8,9,10,11,12,13],
  [4,5,3,1,2,0,6,7,8,9,10,11,12,13],
  [3,5,4,1,2,0,6,7,8,9,10,11,12,13],
  [4,5,3,1,0,2,7,6,8,9,10,11,12,13],
  [5,4,3,1,0,2,7,6,8,9,10,11,12,13],
  [3,4,5,0,2,1,6,7,8,9,10,11,12,13],
  [0,1,2,3,5,4,6,7,8,9,10,11,12,13],
  [4,3,5,0,2,1,6,7,8,9,10,11,12,13],
  [0,1,2,4,5,3,6,7,8,9,10,11,12,13],
  [1,0,2,3,5,4,6,7,8,9,10,11,12,13],
  [1,0,2,4,5,3,6,7,8,9,10,11,12,13],
  [4,3,5,1,2,0,6,7,8,9,10,11,12,13],
  [3,4,5,1,2,0,6,7,8,9,10,11,12,13],
  [2,0,1,4,3,5,6,7,8,9,10,11,12,13],
  [2,1,0,4,3,5,6,7,8,9,10,11,12,13],
  [2,0,1,3,4,5,6,7,8,9,10,11,12,13],
  [2,1,0,3,4,5,6,7,8,9,10,11,12,13],
  [5,3,4,0,1,2,6,7,8,9,10,11,12,13],
  [5,4,3,0,1,2,6,7,8,9,10,11,12,13],
  [5,3,4,1,0,2,6,7,8,9,10,11,12,13],
  [5,4,3,1,0,2,6,7,8,9,10,11,12,13],
  [0,2,1,3,4,5,6,7,8,9,10,11,12,13],
  [3,5,4,0,1,2,6,7,8,9,10,11,12,13],
  [0,2,1,4,3,5,6,7,8,9,10,11,12,13],
  [1,2,0,4,3,5,6,7,8,9,10,11,12,13],
  [1,2,0,3,4,5,6,7,8,9,10,11,12,13],
  [4,5,3,0,1,2,6,7,8,9,10,11,12,13],
  [3,5,4,1,0,2,6,7,8,9,10,11,12,13],
  [4,5,3,1,0,2,6,7,8,9,10,11,12,13],
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13],
  [3,4,5,0,1,2,6,7,8,9,10,11,12,13],
  [0,1,2,4,3,5,6,7,8,9,10,11,12,13],
  [1,0,2,3,4,5,6,7,8,9,10,11,12,13],
  [4,3,5,0,1,2,6,7,8,9,10,11,12,13],
  [1,0,2,4,3,5,6,7,8,9,10,11,12,13],
  [3,4,5,1,0,2,6,7,8,9,10,11,12,13],
  [4,3,5,1,0,2,6,7,8,9,10,11,12,13]
]

def paschThreeCert : List (Nat × Nat) := [
  (6,0), (3,1), (1,2), (3,3), (1,4), (1,5), (1,6), (0,0), (7,0), (7,7), (6,8), (1,9),
  (3,10), (3,11), (1,12), (1,13), (0,6), (1,0), (7,6), (7,14), (3,15), (1,16), (1,17), (1,18),
  (0,8), (3,19), (1,7), (7,8), (7,4), (1,20), (3,21), (1,22), (0,18), (1,8), (3,23), (1,14),
  (7,18), (7,12), (3,24), (1,25), (3,26), (1,27), (5,28), (4,28), (4,29), (3,30), (1,31), (3,32),
  (1,33), (5,34), (4,34), (4,35), (1,26), (1,32), (4,3), (4,11), (5,3), (1,24), (0,24), (2,18),
  (2,12), (1,30), (0,26), (2,8), (2,4), (4,19), (4,23), (5,19), (2,6), (2,14), (2,0), (2,7),
  (6,36), (3,37), (1,34), (3,18), (1,38), (1,19), (1,39), (0,36), (7,36), (7,40), (6,41), (1,42),
  (3,43), (1,44), (3,45), (0,19), (1,46), (1,47), (7,19), (7,48), (3,49), (1,35), (1,3), (1,50),
  (0,41), (3,6), (1,51), (7,41), (7,52), (1,53), (3,54), (0,3), (1,55), (1,56), (1,48), (3,57),
  (7,3), (7,44), (3,58), (1,59), (3,60), (1,61), (5,62), (4,62), (4,63), (1,62), (3,64), (1,63),
  (3,65), (5,2), (4,2), (4,16), (1,58), (0,58), (2,58), (2,62), (1,60), (1,65), (4,18), (4,45),
  (5,18), (0,60), (1,64), (2,56), (2,38), (2,60), (2,63), (4,6), (4,57), (5,6), (2,47), (2,51),
  (6,10), (3,66), (1,28), (1,67), (3,8), (1,23), (0,39), (1,36), (7,39), (7,68), (6,21), (1,69),
  (3,70), (1,71), (3,56), (0,5), (1,57), (1,72), (7,5), (7,73), (3,74), (1,29), (1,11), (0,50),
  (1,41), (1,75), (3,0), (7,50), (7,76), (1,77), (3,78), (0,17), (1,45), (1,79), (1,80), (3,47),
  (7,17), (7,81), (1,82), (3,83), (1,84), (3,85), (5,86), (4,86), (4,87), (1,86), (3,88), (1,87),
  (3,89), (5,82), (4,82), (4,84), (0,83), (1,83), (2,83), (2,86), (0,85), (1,88), (2,88), (2,82),
  (1,85), (1,89), (4,8), (4,56), (5,8), (2,85), (2,87), (2,89), (2,84), (4,0), (4,47), (5,0),
  (1,49), (1,1), (0,10), (3,50), (1,90), (3,5), (1,40), (7,10), (7,34), (1,74), (0,1), (1,10),
  (1,91), (3,41), (3,13), (1,68), (7,1), (7,28), (3,92), (3,93), (1,94), (1,95), (4,92), (4,93),
  (5,92), (1,96), (1,92), (0,92), (2,1), (2,28), (1,97), (1,93), (0,94), (2,10), (2,34), (3,94),
  (1,98), (5,12), (4,12), (4,76), (3,95), (1,99), (5,4), (4,4), (4,52), (4,5), (4,13), (5,5),
  (2,39), (2,68), (2,36), (2,40), (1,37), (1,15), (0,21), (3,17), (1,52), (3,39), (1,100), (7,21),
  (7,35), (0,37), (1,78), (1,43), (1,101), (3,79), (1,73), (3,46), (7,37), (7,69), (1,102), (1,103),
  (0,103), (2,103), (2,102), (3,103), (3,104), (1,105), (1,106), (4,103), (4,104), (5,103), (1,107), (0,105),
  (1,104), (2,43), (2,2), (3,105), (1,108), (5,102), (4,102), (4,109), (1,109), (3,106), (5,38), (4,38),
  (4,90), (2,105), (2,109), (4,39), (4,46), (5,39), (2,72), (2,100), (1,66), (0,15), (1,21), (3,22),
  (1,76), (1,110), (3,36), (7,15), (7,29), (0,49), (1,70), (1,54), (1,81), (3,55), (1,111), (3,72),
  (7,49), (7,77), (1,112), (0,113), (1,113), (2,113), (2,112), (1,114), (0,115), (1,116), (2,116), (2,114),
  (3,113), (3,116), (1,115), (1,117), (4,113), (4,116), (5,113), (1,118), (3,115), (5,112), (4,112), (4,119),
  (1,119), (3,117), (5,114), (4,114), (4,118), (2,115), (2,119), (2,117), (2,118), (4,36), (4,72), (5,36),
  (1,120), (1,121), (3,122), (3,123), (4,122), (4,123), (5,122), (1,122), (0,122), (1,124), (2,15), (2,29),
  (1,123), (0,120), (1,125), (2,21), (2,35), (3,120), (3,121), (4,120), (4,121), (5,120), (1,126), (2,50),
  (2,76), (1,127), (2,41), (2,52), (5,14), (4,14), (4,68), (5,7), (4,7), (4,40), (1,128), (0,128),
  (1,129), (2,128), (2,129), (1,130), (1,131), (3,128), (3,132), (4,128), (4,132), (5,128), (0,130), (1,132),
  (1,133), (2,54), (2,16), (1,134), (2,130), (2,134), (3,130), (3,131), (4,130), (4,131), (5,130), (1,135),
  (2,79), (2,90), (5,129), (4,129), (4,134), (5,51), (4,51), (4,100), (0,136), (1,136), (1,137), (2,136),
  (2,137), (0,138), (1,139), (1,140), (2,139), (2,140), (1,138), (1,141), (3,136), (3,139), (4,136), (4,139),
  (5,136), (1,142), (2,138), (2,142), (1,143), (2,141), (2,143), (3,138), (3,141), (4,138), (4,141), (5,138),
  (5,137), (4,137), (4,142), (5,140), (4,140), (4,143), (6,136), (7,136), (7,137), (6,113), (7,128), (7,129),
  (7,113), (7,112), (7,103), (7,102), (6,138), (7,138), (7,142), (6,115), (7,122), (7,124), (7,115), (7,119),
  (7,92), (7,96), (6,83), (7,130), (7,134), (6,85), (7,120), (7,126), (7,105), (7,109), (7,94), (7,99),
  (7,83), (7,86), (7,58), (7,62), (7,85), (7,87), (7,24), (7,31), (7,60), (7,63), (7,26), (7,33)
]

def paschThreePermOK (g : List Label) : Bool :=
  decide (g.Nodup ∧ g.length = 14) &&
  (basePasch.map (renameMask (rowPerm g))).isPerm basePasch &&
  (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8))

def paschThreeCheck (D : List Mask) (c : Nat × Nat) : Bool :=
  match paschThreeReps[c.1]?, paschThreePerms[c.2]? with
  | some R, some g => (D.map (renameMask (rowPerm g))).isPerm R
  | _,_ => false

def paschThreePermBits : List Bool := paschThreePerms.map paschThreePermOK
def paschThreeBits : List Bool := paschThreeSeeds.zipWith paschThreeCheck paschThreeCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschThreeSeeds_card : paschThreeSeeds.length = 516 := by decide +kernel
theorem paschThreeCert_card : paschThreeCert.length = 516 := by decide +kernel
theorem paschThreePermBits_len : paschThreePermBits.length ≤ 35*5 := by decide +kernel
theorem paschThreeBits_len : paschThreeBits.length ≤ 35*15 := by
  unfold paschThreeBits
  rw [List.length_zipWith,paschThreeSeeds_card,paschThreeCert_card]
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3PC0 : ((paschThreePermBits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3PC1 : ((paschThreePermBits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3PC2 : ((paschThreePermBits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3PC3 : ((paschThreePermBits.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3PC4 : ((paschThreePermBits.drop (35*4)).take 35).all id = true := by decide +kernel

private theorem paschThreePermBits_ok : paschThreePermBits.all id = true := by
  apply all_from_35_chunks paschThreePermBits 5 paschThreePermBits_len
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact p3PC0
  · exact p3PC1
  · exact p3PC2
  · exact p3PC3
  · exact p3PC4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC0 : ((paschThreeBits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC1 : ((paschThreeBits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC2 : ((paschThreeBits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC3 : ((paschThreeBits.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC4 : ((paschThreeBits.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC5 : ((paschThreeBits.drop (35*5)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC6 : ((paschThreeBits.drop (35*6)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC7 : ((paschThreeBits.drop (35*7)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC8 : ((paschThreeBits.drop (35*8)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC9 : ((paschThreeBits.drop (35*9)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC10 : ((paschThreeBits.drop (35*10)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC11 : ((paschThreeBits.drop (35*11)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC12 : ((paschThreeBits.drop (35*12)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC13 : ((paschThreeBits.drop (35*13)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p3CC14 : ((paschThreeBits.drop (35*14)).take 35).all id = true := by decide +kernel

private theorem paschThreeBits_ok : paschThreeBits.all id = true := by
  apply all_from_35_chunks paschThreeBits 15 paschThreeBits_len
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p3CC0
  · exact p3CC1
  · exact p3CC2
  · exact p3CC3
  · exact p3CC4
  · exact p3CC5
  · exact p3CC6
  · exact p3CC7
  · exact p3CC8
  · exact p3CC9
  · exact p3CC10
  · exact p3CC11
  · exact p3CC12
  · exact p3CC13
  · exact p3CC14


def PaschSeedOrbitThree : Prop :=
  ∀ {D : List Mask}, D ∈ paschThreeSeeds →
    ∃ R ∈ paschThreeReps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      (basePasch.map (renameMask f)).Perm basePasch ∧
      (D.map (renameMask f)).Perm R ∧ (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

theorem paschThreeOrbitCertified : PaschSeedOrbitThree := by
  intro D hD
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ (paschThreeSeeds_card.trans paschThreeCert_card.symm)
    paschThreeBits_ok hD
  cases hR : paschThreeReps[c.1]? with
  | none => simp [paschThreeCheck,hR] at hc
  | some R =>
    cases hG : paschThreePerms[c.2]? with
    | none => simp [paschThreeCheck,hR,hG] at hc
    | some g =>
      have hImg : (D.map (renameMask (rowPerm g))).isPerm R = true :=
        by simpa [paschThreeCheck,hR,hG] using hc
      have hg := List.getElem?_eq_some_iff.mp hG
      have hm : paschThreePermOK g ∈ paschThreePermBits := List.mem_map.mpr ⟨g,List.mem_iff_getElem.mpr ⟨c.2,hg.1,hg.2⟩,rfl⟩
      have hOK : paschThreePermOK g = true := List.all_eq_true.mp paschThreePermBits_ok _ hm
      obtain ⟨h0,hSide⟩ := Bool.and_eq_true_iff.mp hOK
      obtain ⟨hLen,hBase⟩ := Bool.and_eq_true_iff.mp h0
      have hGvalid : g.Nodup ∧ g.length = 14 := of_decide_eq_true hLen
      obtain ⟨hi,hs⟩ := rowPerm_bijection hGvalid.2 hGvalid.1
      have hr := List.getElem?_eq_some_iff.mp hR
      refine ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hr.1,hr.2⟩,rowPerm g,hi,hs,
        List.isPerm_iff.mp hBase,List.isPerm_iff.mp hImg,?_⟩
      intro p
      exact of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))

#print axioms paschThreeOrbitCertified
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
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

theorem PaschCompletion.renamedRow {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm R)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    paschRow R (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  have hr := (h.rename hi hs hBase hDmap side).row
  simpa only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side] using hr

#print axioms PaschCompletion.renamedRow
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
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


theorem PaschCompletion.three_orbit_completion {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 3) :
    ∃ R ∈ paschThreeReps, ∃ HR ER : List Mask,
      PaschCompletion HR R ER ∧
      (∀ b : Bool, ER.countP (fun t => hasTwoOn paschF t == b) =
                   E.countP (fun t => hasTwoOn paschF t == b)) := by
  have hSeed : seedOK 4 (paschPartialSeed D) = true := (Bool.and_eq_true_iff.mp h.row).1
  have hD := paschThreeSeeds_complete hSub hLen hSeed
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschThreeOrbitCertified hD
  exact ⟨R,hR,_,_,h.rename hi hs hBase hDmap hSide,
    fun b => by simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]⟩

/-- For the signed 25-triple profile (u,w,v)=(5,3,13), a genuine
    completion would make one of the eight representative searches return true. -/
theorem PaschCompletion.profile25_u5_w3_orbit {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 3)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13) :
    ∃ R ∈ paschThreeReps, quickRun 4 (paschPartialSeed R) (paschSlots R) 3 13 = true := by
  obtain ⟨R,hR,HR,ER,hnew,hcount⟩ := h.three_orbit_completion hSub hLen
  exact ⟨R,hR, by simpa only [(hcount true).trans hw,(hcount false).trans hv] using hnew.quickRow⟩

theorem PaschCompletion.profile25_u5_w3_of_reps {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 3)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (num : ∀ R ∈ paschThreeReps, quickRun 4 (paschPartialSeed R) (paschSlots R) 3 13 = false) :
    False := by
  obtain ⟨R,hR,hr⟩ := h.profile25_u5_w3_orbit hSub hLen hw hv
  exact Bool.noConfusion (hr.symm.trans (num R hR))

#print axioms PaschCompletion.profile25_u5_w3_orbit
#print axioms PaschCompletion.profile25_u5_w3_of_reps
end ShanDenseSemantics.PJ24U5W3
namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)
theorem PaschCompletion.renameSeed {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hSeed : ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed R))
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    PaschCompletion (H.map (renameMask f)) R (E.map (renameMask f)) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (htr t ht).1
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



theorem PaschCompletion.fits {H D E : List Mask} (h : PaschCompletion H D E) :
    ∃ Z, Fits (paschSlots D) Z ∧ (Z.map Prod.snd).Perm E ∧
      ∀ b : Bool, pCount Z b (fun _ => true) = E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hn,htr,hlin,_,_,_,hp,hA,hF⟩ := h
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
  exact ⟨Z,hFit,hPerm,hCounts⟩



def p24U5Old (D Q : List Mask) : List Mask := paschPartialSeed D ++ Q
def p24U5ACap (D Q : List Mask) : Nat :=
  sCount ((slotFamily (p24U5Old D Q) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old D Q))))) false (fun _ => true)
private theorem p24U5_prefix_perm {E X : List Mask} (hn : E.Nodup) (hx : X.Nodup)
    (hX : X ⊆ E) :
    (X ++ E.filter (fun t => !X.contains t)).Perm E := by
  have hY (t : Mask) : t ∈ E.filter (fun t => !X.contains t) ↔ t ∈ E ∧ t ∉ X := by simp
  apply (List.perm_ext_iff_of_nodup _ hn).mpr
  · intro t
    constructor
    · intro ht
      exact (List.mem_append.mp ht).elim (fun h => hX h) (fun h => ((hY t).mp h).1)
    · intro ht
      by_cases he : t ∈ X
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ ((hY t).mpr ⟨ht,he⟩)
  · apply no_dup_append_of_neq hx (hn.filter _)
    intro a ha b hb he
    subst b
    exact ((hY a).mp hb).2 ha

theorem PaschCompletion.p24U5_prefix {H D E X : List Mask} (h : PaschCompletion H D E)
    (hx : X.Nodup) (hX : X ⊆ E) :
    quickRun 4 (p24U5Old D X) (slotFamily (p24U5Old D X) paschA paschF)
      (E.countP (fun t => hasTwoOn paschF t == true) - X.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false) - X.countP (fun t => hasTwoOn paschF t == false)) = true ∧
    (E.countP (fun t => hasTwoOn paschF t == false) - X.countP (fun t => hasTwoOn paschF t == false)) ≤ p24U5ACap D X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old D X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed D)).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old D X)).trans hP
  have hMD : minDegree (p24U5Old D X ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPH]
    exact (search_minDegree_iff H).mpr hdeg
  have hr := quickRun_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD
  have hYcount (b : Bool) : Y.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) - X.countP (fun t => hasTwoOn paschF t == b) := by
    have hpCount := hPE.countP_eq (fun t => hasTwoOn paschF t == b)
    rw [List.countP_append] at hpCount
    omega
  rw [hCounts true,hCounts false,hYcount true,hYcount false] at hr
  refine ⟨hr,?_⟩
  have hAllowed (z : Bool × Mask) (hz : z ∈ Z) : admissible 4 (p24U5Old D X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hb := fits_count (hFit.filters (admissible 4 (p24U5Old D X)) hAllowed) false (fun _ => true)
  rw [hCounts false,hYcount false] at hb
  exact hb



def p24F2Stock (D : List Mask) : List Slot :=
  ((paschSlots D).map (fun (k,o) => (k,o.filter (admissible 4 (paschPartialSeed D))))).filter Prod.fst


def p24F3Feasible (D : List Mask) : List (List Mask) :=
  (prefixGrow (p24F2Stock D) 3 []).filter fun Q =>
    seedOK 4 (p24U5Old D Q) && decide (12 ≤ p24U5ACap D Q)

/-- Actual three-F extraction and capacity pruning at A count twelve.
    This does not select or assume any particular omitted A slot. -/
theorem PaschCompletion.p24U5_feasibleF3 {H D E : List Mask}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) :
    ∃ Q ∈ p24F3Feasible D, Q ⊆ E := by
  obtain ⟨Z,hFit,hZp,hC⟩ := h.fits
  have hp := h.2.2.2.2.2.2.1
  have hN := hp.symm.nodup h.1
  have hn := List.nodup_append.mp hN
  have coh := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have inE (z : Bool × Mask) (hz : z ∈ Z) : z.2 ∈ E :=
    hZp.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have ad (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (paschPartialSeed D) z.2 = true :=
    extension_admissible_of_full coh (fun _ ht => hp.mem_iff.mp ht) hN (inE z hz)
  have hf := ShanDenseSearch.fits_filter_kind (hFit.filters (admissible 4 (paschPartialSeed D)) ad) id
  let ZF := Z.filter Prod.fst
  let Q := ZF.map Prod.snd
  have hF : Fits (p24F2Stock D) ZF := hf
  have hL : ZF.length = 3 := by
    simpa [ZF,pCount,List.countP_eq_length_filter] using (hC true).trans hw
  have hQS : Q.Sublist (Z.map Prod.snd) := (List.filter_sublist (l := Z)).map _
  have hSub : Q ⊆ E := fun t ht => hZp.mem_iff.mp (hQS.subset ht)
  have hQN : Q.Nodup := hQS.nodup (hZp.symm.nodup hn.2.1)
  have hMember := prefixGrow_covered coh hF [] (fun t ht =>
    hp.mem_iff.mp (List.mem_append_right _ (hSub (show t ∈ Q from ht)))) (by simpa using hQN)
  have hRaw : Q ∈ prefixGrow (p24F2Stock D) 3 [] := by simpa [Q,hL] using hMember
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  have hTag := hFit.tag_property
    (P := fun k t => k = hasTwoOn paschF t) (slot_tag_hasTwoOn hSep)
  have qF (t : Mask) (ht : t ∈ Q) : hasTwoOn paschF t = true := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have hz' := List.mem_filter.mp hz
    exact (hTag z hz'.1).symm.trans hz'.2
  have hZero : Q.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    have hc : Q.countP (fun t => hasTwoOn paschF t == false) = Q.countP (fun _ => false) := by
      apply List.countP_congr
      intro t ht
      simp [qF t ht]
    exact hc.trans (by simp)
  have hCap := (h.p24U5_prefix hQN hSub).2
  rw [hv,hZero,Nat.sub_zero] at hCap
  have hOldN : (p24U5Old D Q).Nodup := List.nodup_append.mpr ⟨hn.1,hQN,
    fun t ht q hq he => hn.2.2 t ht q (hSub hq) he⟩
  have hOldM : p24U5Old D Q ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hp.mem_iff.mp (List.mem_append_left _ ht)
    · exact hp.mem_iff.mp (List.mem_append_right _ (hSub ht))
  have hOk := seedOK_of_coherent coh hOldM hOldN
  exact ⟨Q,List.mem_filter.mpr ⟨hRaw,Bool.and_eq_true_iff.mpr ⟨hOk,decide_eq_true hCap⟩⟩,hSub⟩

def p24F3SymCheck (D : List Mask) (reps : List (List Mask)) (Q : List Mask)
    (w : Nat × List Label) : Bool :=
  match reps[w.1]? with
  | none => false
  | some R =>
    let f := rowPerm w.2
    decide (w.2.Nodup ∧ w.2.length = 14) &&
     ((paschPartialSeed D).map (renameMask f)).isPerm (paschPartialSeed D) &&
     (Q.map (renameMask f)).isPerm R &&
     (List.finRange 14).all (fun p => decide ((f p).val < 8 ↔ p.val < 8))

theorem p24F3_extractSym {D Q : List Mask} {reps : List (List Mask)}
    {tab : List (Nat × List Label)}
    (hLen : (p24F3Feasible D).length = tab.length)
    (hCheck : ((p24F3Feasible D).zipWith (p24F3SymCheck D reps) tab).all id = true)
    (hQ : Q ∈ p24F3Feasible D) :
    ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ hLen hCheck hQ
  cases he : reps[c.1]? with
  | none => simp [p24F3SymCheck,he] at hc
  | some R =>
    unfold p24F3SymCheck at hc
    rw [he] at hc
    obtain ⟨abc,hSide⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hMap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨hL,hSeed⟩ := Bool.and_eq_true_iff.mp ab
    have hL' : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true hL
    obtain ⟨hi,hs⟩ := rowPerm_bijection hL'.2 hL'.1
    have hR := List.getElem?_eq_some_iff.mp he
    exact ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hs,
      List.isPerm_iff.mp hSeed,fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),
      List.isPerm_iff.mp hMap⟩


theorem PaschCompletion.p24F3_CanonicalActual {H D E : List Mask}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12)
    {reps : List (List Mask)} {tab : List (Nat × List Label)}
    (hLen : (p24F3Feasible D).length = tab.length)
    (hCheck : ((p24F3Feasible D).zipWith (p24F3SymCheck D reps) tab).all id = true) :
    ∃ R ∈ reps, ∃ H' E' : List Mask,
      PaschCompletion H' D E' ∧ R ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 3 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 12 := by
  obtain ⟨Q,hQ,hQS⟩ := h.p24U5_feasibleF3 hw hv
  obtain ⟨R,hR,f,hi,hs,hSeed,hSide,hMap⟩ := p24F3_extractSym hLen hCheck hQ
  let E' := E.map (renameMask f)
  have hRsub : R ⊆ E' := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨x,hQS hx,rfl⟩
  have hCt (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  exact ⟨R,hR,_,_,h.renameSeed hi hs hSeed hSide,hRsub,(hCt true).trans hw,(hCt false).trans hv⟩
#print axioms PaschCompletion.p24U5_feasibleF3
#print axioms PaschCompletion.p24F3_CanonicalActual
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
def p24F3PilotReps : List (List Mask) := [[3076,4612,8480]]
def p24F3PilotTab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (0,[3,4,5,0,1,2,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24F3PilotLength : (p24F3Feasible [100,137,146]).length = p24F3PilotTab.length :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24F3PilotChecked :
    ((p24F3Feasible [100,137,146]).zipWith (p24F3SymCheck [100,137,146] p24F3PilotReps)
        p24F3PilotTab).all id = true := by decide +kernel

theorem PaschCompletion.no24U5W3Pilot {H E : List Mask}
    (h : PaschCompletion H [100,137,146] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F3_CanonicalActual hw hv p24F3PilotLength p24F3PilotChecked
  have he : R = [3076,4612,8480] := by simpa [p24F3PilotReps] using hR
  subst R
  have hn : ([3076,4612,8480] : List Mask).Nodup := by decide +kernel
  have hT : ([3076,4612,8480] : List Mask).countP (fun t => hasTwoOn paschF t == true) = 3 := by decide +kernel
  have hA : ([3076,4612,8480] : List Mask).countP (fun t => hasTwoOn paschF t == false) = 0 := by decide +kernel
  have hTrue := (hNew.p24U5_prefix hn hSub).1
  rw [hw',hv',hT,hA] at hTrue
  exact Bool.noConfusion (hTrue.symm.trans p24U5W3_pilot_suffix)

#print axioms PaschCompletion.no24U5W3Pilot
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
open FanoMinus (prefixGrow rowPerm rowPerm_bijection zipAll_extract)

def p24F3Keep (D Q : List Mask) : Bool :=
  seedOK 4 (p24U5Old D Q) && decide (12 ≤ p24U5ACap D Q)

def p24F3RawOwners (A B C : List Mask) : List (List Mask) :=
  A.flatMap fun a => B.flatMap fun b => C.map fun c => [a,b,c]

theorem p24F3_extractTwoOwnerIndex {D Q A B C : List Mask}
    (hRaw : prefixGrow (p24F2Stock D) 3 [] = p24F3RawOwners A B C)
    (hQ : Q ∈ p24F3Feasible D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, Q = [a,b,c] ∧ p24F3Keep D Q = true := by
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hQ
  rw [hRaw] at hm
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c,hc,hE⟩ := List.mem_map.mp hm
  exact ⟨a,ha,b,hb,c,hc,hE.symm,hk⟩

def p24F3CellCheck (D : List Mask) (reps : List (List Mask)) (a b c : Mask)
    (w : Nat × List Label) : Bool :=
  let Q := [a,b,c]
  !p24F3Keep D Q || p24F3SymCheck D reps Q w

theorem p24F3_decodeOne {D Q : List Mask} {reps : List (List Mask)}
    {c : Nat × List Label} (hc : p24F3SymCheck D reps Q c = true) :
    ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  cases he : reps[c.1]? with
  | none => simp [p24F3SymCheck,he] at hc
  | some R =>
    unfold p24F3SymCheck at hc
    rw [he] at hc
    obtain ⟨abc,hSide⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hMap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨hL,hSeed⟩ := Bool.and_eq_true_iff.mp ab
    have hL' : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true hL
    obtain ⟨hi,hs⟩ := rowPerm_bijection hL'.2 hL'.1
    have hR := List.getElem?_eq_some_iff.mp he
    exact ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hs,
      List.isPerm_iff.mp hSeed,fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),
      List.isPerm_iff.mp hMap⟩



theorem p24F3LookupTwoOwner {D : List Mask} {reps : List (List Mask)} {a b c : Mask}
    {C : List Mask} {tab : List (Nat × List Label)}
    (hL : C.length = tab.length)
    (hB : (C.zipWith (p24F3CellCheck D reps a b) tab).all id = true)
    (hc : c ∈ C) (hKeep : p24F3Keep D [a,b,c] = true) :
    ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (([a,b,c] : List Mask).map (renameMask f)).Perm R := by
  obtain ⟨w,_,hw⟩ := zipAll_extract _ _ _ hL hB hc
  have hm : p24F3SymCheck D reps [a,b,c] w = true := by simpa [p24F3CellCheck,hKeep] using hw
  exact p24F3_decodeOne hm

theorem PaschCompletion.p24F3_CanonicalByCover {H D E : List Mask}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12)
    {reps : List (List Mask)}
    (cover : ∀ Q ∈ p24F3Feasible D,
      ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
        ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
        (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R) :
    ∃ R ∈ reps, ∃ H' E' : List Mask,
      PaschCompletion H' D E' ∧ R ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 3 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 12 := by
  obtain ⟨Q,hQ,hQS⟩ := h.p24U5_feasibleF3 hw hv
  obtain ⟨R,hR,f,hi,hs,hSeed,hSide,hMap⟩ := cover Q hQ
  let E' := E.map (renameMask f)
  have hRsub : R ⊆ E' := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨x,hQS hx,rfl⟩
  have hCt (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  exact ⟨R,hR,_,_,h.renameSeed hi hs hSeed hSide,hRsub,(hCt true).trans hw,(hCt false).trans hv⟩

theorem p24W3Finish {H D E R : List Mask}
    (h : PaschCompletion H D E) (hR : R ⊆ E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12)
    (hN : R.Nodup) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hA : R.countP (fun t => hasTwoOn paschF t == false) = 0)
    (hBad : quickRun 4 (p24U5Old D R) (slotFamily (p24U5Old D R) paschA paschF) 0 12 = false) : False := by
  have hTrue := (h.p24U5_prefix hN hR).1
  rw [hw,hv,hT,hA] at hTrue
  exact Bool.noConfusion (hTrue.symm.trans hBad)


end ShanDenseSemantics.PJ24U5W3
namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)
private def p24W3ReanchorPerm : List Label :=
  [0,7,3,2,6,5,4,1,8,9,10,11,12,13]

private theorem p24W3ReanchorSeed :
    ((paschPartialSeed [100,137,194]).map (renameMask (rowPerm p24W3ReanchorPerm))).Perm
      (paschPartialSeed [100,137,146]) := List.isPerm_iff.mp (by decide +kernel)

private theorem p24W3ReanchorSide (i : Label) :
    (rowPerm p24W3ReanchorPerm i).val < 8 ↔ i.val < 8 := by
  have h : (List.finRange 14).all (fun j =>
      decide ((rowPerm p24W3ReanchorPerm j).val < 8 ↔ j.val < 8)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem PaschCompletion.p24W3ReanchorLast {H E : List Mask}
    (h : PaschCompletion H [100,137,194] E) :
    ∃ H' E' : List Mask, PaschCompletion H' [100,137,146] E' ∧
      (∀ b : Bool, E'.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b)) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection (L := p24W3ReanchorPerm)
    (by decide +kernel) (by decide +kernel)
  refine ⟨_,_,h.renameSeed hi hs p24W3ReanchorSeed p24W3ReanchorSide,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs p24W3ReanchorSide]


theorem PaschCompletion.no24U5W3Seed100137194 {H E : List Mask}
    (h : PaschCompletion H [100,137,194] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  obtain ⟨H',E',hNew,hC⟩ := h.p24W3ReanchorLast
  exact hNew.no24U5W3Pilot ((hC true).trans hw) ((hC false).trans hv)

theorem PaschCompletion.no24U5W3Seed100137148 {H E : List Mask}
    (h : PaschCompletion H [100,137,148] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  have hr := h.quickRow
  rw [hw,hv] at hr
  exact Bool.noConfusion (hr.symm.trans p24W3Easy100137148)

#print axioms PaschCompletion.no24U5W3Seed100137194
#print axioms PaschCompletion.no24U5W3Seed100137148
end ShanDenseSemantics.PJ24U5W3
namespace ShanDenseSemantics.PJ24U5W3
open FanoMinus (rowPerm rowPerm_bijection)
private def p25ReanchorPerm : List Label :=
  [6,7,0,5,3,4,1,2,8,9,10,11,12,13]

private theorem p25ReanchorSeed :
    ((paschPartialSeed [137,146,196]).map (renameMask (rowPerm p25ReanchorPerm))).Perm
      (paschPartialSeed [100,140,193]) := List.isPerm_iff.mp (by decide +kernel)

private theorem p25ReanchorSide (i : Label) :
    (rowPerm p25ReanchorPerm i).val < 8 ↔ i.val < 8 := by
  have h : (List.finRange 14).all (fun j =>
      decide ((rowPerm p25ReanchorPerm j).val < 8 ↔ j.val < 8)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem PaschCompletion.p25ReanchorLast {H E : List Mask}
    (h : PaschCompletion H [137,146,196] E) :
    ∃ H' E' : List Mask, PaschCompletion H' [100,140,193] E' ∧
      (∀ b : Bool, E'.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b)) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection (L := p25ReanchorPerm)
    (by decide +kernel) (by decide +kernel)
  refine ⟨_,_,h.renameSeed hi hs p25ReanchorSeed p25ReanchorSide,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs p25ReanchorSide]


end ShanDenseSemantics.PJ24U5W3
