import M2422CoverBlock0
import M2422CoverBlock1
import M2422CoverBlock2
import M2422CoverBlock3
import M2422CoverBlock4
import M2422CoverBlock5
import M2422CoverBlock6
import M2422CoverBlock7
import M2422CoverBlock8
import M2422CoverBlock9
import M2422CoverBlock10
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
open M2425Census (PrefixCut run frontier frontier_run)
def blocks : List (List (Nat × Nat × List Mask)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10]
def start : PrefixCut := ⟨prefixSlotsFor 5 2,2,[]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem pin : frontier 4 start = blocks.flatten.map mkRecord := by decide +kernel
theorem full_cover : PrefixOrbitCover 5 2 2 reps := by
  intro W hW
  change W ∈ run start at hW
  rw [← frontier_run 4 start,pin] at hW
  obtain ⟨c,hc,hWc⟩ := List.mem_flatMap.mp hW
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  obtain ⟨B,hB,hqB⟩ := List.mem_flatten.mp hq
  have hw : W ∈ B.flatMap (fun r => run (mkRecord r)) := List.mem_flatMap.mpr ⟨q,hqB,hWc⟩
  simp only [blocks,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverB0 hw
  · exact coverB1 hw
  · exact coverB2 hw
  · exact coverB3 hw
  · exact coverB4 hw
  · exact coverB5 hw
  · exact coverB6 hw
  · exact coverB7 hw
  · exact coverB8 hw
  · exact coverB9 hw
  · exact coverB10 hw
#print axioms full_cover
end ShanDenseSemantics.FanoMinus.M2422
