import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_2_0_0_0_4 : CutState := ⟨11,[4113,10241,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138,522]),(false,[146,530]),(false,[162,4130]),(false,[]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[324,8260]),(false,[208,336]),(false,[224,352])],0,10⟩
theorem f2436_children_r2_1_2_2_0_0_0_4 : frontier 4 3 f2436_state_r2_1_2_2_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_0_4 : cutEval 4 f2436_state_r2_1_2_2_0_0_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_0_0_0_4]
  rfl
def f2436_state_r2_1_2_2_0_0_0_5 : CutState := ⟨11,[10241,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[324,8260]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_0_0_0_5 : frontier 4 1 f2436_state_r2_1_2_2_0_0_0_5 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_0_5 : cutEval 4 f2436_state_r2_1_2_2_0_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_0_0_0_5]
  rfl
def f2436_state_r2_1_2_2_0_0_0 : CutState := ⟨12,[10241,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[324,8260]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_0_0_0 : frontier 4 1 f2436_state_r2_1_2_2_0_0_0 = [f2436_state_r2_1_2_2_0_0_0_0, f2436_state_r2_1_2_2_0_0_0_1, f2436_state_r2_1_2_2_0_0_0_2, f2436_state_r2_1_2_2_0_0_0_3, f2436_state_r2_1_2_2_0_0_0_4, f2436_state_r2_1_2_2_0_0_0_5] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_0 : cutEval 4 f2436_state_r2_1_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_0_0_0]
  simp [f2436_done_r2_1_2_2_0_0_0_0, f2436_done_r2_1_2_2_0_0_0_1, f2436_done_r2_1_2_2_0_0_0_2, f2436_done_r2_1_2_2_0_0_0_3, f2436_done_r2_1_2_2_0_0_0_4, f2436_done_r2_1_2_2_0_0_0_5]
def f2436_state_r2_1_2_2_0_0_1 : CutState := ⟨12,[10244,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[]),(false,[]),(false,[]),(false,[140,1036]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_0_0_1 : frontier 4 1 f2436_state_r2_1_2_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_1 : cutEval 4 f2436_state_r2_1_2_2_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_0_0_1]
  rfl
def f2436_state_r2_1_2_2_0_0_2 : CutState := ⟨12,[10256,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[530,4114]),(false,[]),(false,[194,578,4162]),(false,[140,1036]),(false,[148,276]),(false,[292,8228]),(false,[196,324,8260]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_0_0_2 : frontier 4 3 f2436_state_r2_1_2_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_2 : cutEval 4 f2436_state_r2_1_2_2_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_0_0_2]
  rfl
def f2436_state_r2_1_2_2_0_0_3 : CutState := ⟨12,[10272,6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138,522]),(false,[]),(false,[546,4130]),(false,[194,578,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,292]),(false,[196,324,8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_1_2_2_0_0_3 : frontier 4 3 f2436_state_r2_1_2_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_3 : cutEval 4 f2436_state_r2_1_2_2_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_0_0_3]
  rfl
def f2436_state_r2_1_2_2_0_0_4 : CutState := ⟨12,[6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[194,578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_2_0_0_4 : frontier 4 1 f2436_state_r2_1_2_2_0_0_4 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0_4 : cutEval 4 f2436_state_r2_1_2_2_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_0_0_4]
  rfl
def f2436_state_r2_1_2_2_0_0 : CutState := ⟨13,[6152,9218,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[194,578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_2_0_0 : frontier 4 1 f2436_state_r2_1_2_2_0_0 = [f2436_state_r2_1_2_2_0_0_0, f2436_state_r2_1_2_2_0_0_1, f2436_state_r2_1_2_2_0_0_2, f2436_state_r2_1_2_2_0_0_3, f2436_state_r2_1_2_2_0_0_4] := by decide +kernel
theorem f2436_done_r2_1_2_2_0_0 : cutEval 4 f2436_state_r2_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_0_0]
  simp [f2436_done_r2_1_2_2_0_0_0, f2436_done_r2_1_2_2_0_0_1, f2436_done_r2_1_2_2_0_0_2, f2436_done_r2_1_2_2_0_0_3, f2436_done_r2_1_2_2_0_0_4]
end ShanDenseSearch
