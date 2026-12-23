import M2425CensusChunk0
import ShanDensePrefixOrbitPruned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def active : List (List Mask) := reps.filter (fun W => !hasFourB (seed 5 2 ++ W))
def pilot : List Mask := [641,770,1154,2180,3080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem pilot_noFour : hasFourB (seed 5 2 ++ pilot) = false := by decide +kernel
theorem pilot_mem : pilot ∈ active := by
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · decide +kernel
  · simp [pilot_noFour]
#print axioms pilot_noFour
#print axioms pilot_mem
end ShanDenseSemantics.FanoMinus.M2425Census
