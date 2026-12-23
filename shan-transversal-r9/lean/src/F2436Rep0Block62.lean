import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block61
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_2_0_1_1_0_2 : CutState := ⟨11,[1041,10256,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129]),(false,[138,522,1034]),(false,[146,530]),(false,[]),(false,[578,1090]),(false,[140]),(false,[148,276,4116]),(false,[292,2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_0_2 : frontier 4 1 f2436_state_r0_1_2_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_0_2 : cutEval 4 f2436_state_r0_1_2_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_0_2]
  rfl
def f2436_state_r0_1_2_0_1_1_0_3 : CutState := ⟨11,[4113,10256,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,524]),(false,[148,276]),(false,[292,2084]),(false,[]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_0_3 : frontier 4 3 f2436_state_r0_1_2_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_0_3 : cutEval 4 f2436_state_r0_1_2_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_2_0_1_1_0_3]
  rfl
def f2436_state_r0_1_2_0_1_1_0_4 : CutState := ⟨11,[10256,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[8226]),(false,[578,1090,8258]),(false,[140,524]),(false,[148,276,4116]),(false,[292,2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_1_2_0_1_1_0_4 : frontier 4 1 f2436_state_r0_1_2_0_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_0_4 : cutEval 4 f2436_state_r0_1_2_0_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_0_4]
  rfl
def f2436_state_r0_1_2_0_1_1_0 : CutState := ⟨12,[10256,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[8226]),(false,[578,1090,8258]),(false,[140,524]),(false,[148,276,4116]),(false,[292,2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_1_2_0_1_1_0 : frontier 4 1 f2436_state_r0_1_2_0_1_1_0 = [f2436_state_r0_1_2_0_1_1_0_0, f2436_state_r0_1_2_0_1_1_0_1, f2436_state_r0_1_2_0_1_1_0_2, f2436_state_r0_1_2_0_1_1_0_3, f2436_state_r0_1_2_0_1_1_0_4] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_0 : cutEval 4 f2436_state_r0_1_2_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_0]
  simp [f2436_done_r0_1_2_0_1_1_0_0, f2436_done_r0_1_2_0_1_1_0_1, f2436_done_r0_1_2_0_1_1_0_2, f2436_done_r0_1_2_0_1_1_0_3, f2436_done_r0_1_2_0_1_1_0_4]
def f2436_state_r0_1_2_0_1_1_1_0 : CutState := ⟨11,[145,10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[1090,8258]),(false,[140]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_1_0 : frontier 4 1 f2436_state_r0_1_2_0_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_0 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_1_0]
  rfl
def f2436_state_r0_1_2_0_1_1_1_1 : CutState := ⟨11,[273,10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522,1034]),(false,[8210]),(false,[1058]),(false,[1090,8258]),(false,[140,524]),(false,[2068]),(false,[164,292,4132]),(false,[]),(false,[2128]),(false,[352])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_1_1 : frontier 4 3 f2436_state_r0_1_2_0_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_1 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_2_0_1_1_1_1]
  rfl
def f2436_state_r0_1_2_0_1_1_1_2 : CutState := ⟨11,[1041,10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,522,1034]),(false,[8210]),(false,[162,546,1058]),(false,[578,1090]),(false,[140]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_1_2 : frontier 4 3 f2436_state_r0_1_2_0_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_2 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_2_0_1_1_1_2]
  rfl
def f2436_state_r0_1_2_0_1_1_1_3 : CutState := ⟨11,[2065,10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034]),(false,[8210]),(false,[162,546,1058]),(false,[578,1090,8258]),(false,[140,524]),(false,[276]),(false,[164,292,4132]),(false,[]),(false,[336]),(false,[224,352])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_1_3 : frontier 4 4 f2436_state_r0_1_2_0_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_3 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_0_1_1_1_3]
  rfl
end ShanDenseSearch
