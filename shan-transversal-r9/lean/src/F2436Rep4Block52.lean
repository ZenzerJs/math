import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_2_0_0_0_4 : CutState := ⟨11,[4113,6152,9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522]),(false,[146,530]),(false,[162,4130]),(false,[]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336]),(false,[224,352])],0,10⟩
theorem f2436_children_r4_1_2_2_0_0_0_4 : frontier 4 1 f2436_state_r4_1_2_2_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_0_0_4 : cutEval 4 f2436_state_r4_1_2_2_0_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_0_0_4]
  rfl
def f2436_state_r4_1_2_2_0_0_0_5 : CutState := ⟨11,[6152,9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_2_0_0_0_5 : frontier 4 3 f2436_state_r4_1_2_2_0_0_0_5 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_0_0_5 : cutEval 4 f2436_state_r4_1_2_2_0_0_0_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_2_0_0_0_5]
  rfl
def f2436_state_r4_1_2_2_0_0_0 : CutState := ⟨12,[6152,9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_2_0_0_0 : frontier 4 1 f2436_state_r4_1_2_2_0_0_0 = [f2436_state_r4_1_2_2_0_0_0_0, f2436_state_r4_1_2_2_0_0_0_1, f2436_state_r4_1_2_2_0_0_0_2, f2436_state_r4_1_2_2_0_0_0_3, f2436_state_r4_1_2_2_0_0_0_4, f2436_state_r4_1_2_2_0_0_0_5] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_0_0 : cutEval 4 f2436_state_r4_1_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_0_0]
  simp [f2436_done_r4_1_2_2_0_0_0_0, f2436_done_r4_1_2_2_0_0_0_1, f2436_done_r4_1_2_2_0_0_0_2, f2436_done_r4_1_2_2_0_0_0_3, f2436_done_r4_1_2_2_0_0_0_4, f2436_done_r4_1_2_2_0_0_0_5]
def f2436_state_r4_1_2_2_0_0_1 : CutState := ⟨12,[9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_2_0_0_1 : frontier 4 1 f2436_state_r4_1_2_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_0_1 : cutEval 4 f2436_state_r4_1_2_2_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_0_1]
  rfl
def f2436_state_r4_1_2_2_0_0 : CutState := ⟨13,[9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_2_0_0 : frontier 4 1 f2436_state_r4_1_2_2_0_0 = [f2436_state_r4_1_2_2_0_0_0, f2436_state_r4_1_2_2_0_0_1] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_0 : cutEval 4 f2436_state_r4_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_0]
  simp [f2436_done_r4_1_2_2_0_0_0, f2436_done_r4_1_2_2_0_0_1]
def f2436_state_r4_1_2_2_0_1_0_0 : CutState := ⟨11,[145,6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,2081,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[162]),(false,[]),(false,[140]),(false,[276,2068]),(false,[164,292,2084]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r4_1_2_2_0_1_0_0 : frontier 4 1 f2436_state_r4_1_2_2_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_0 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_1_0_0]
  rfl
def f2436_state_r4_1_2_2_0_1_0_1 : CutState := ⟨11,[273,6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[1058]),(false,[1090]),(false,[140]),(false,[148,2068]),(false,[164,292,2084]),(false,[]),(false,[208,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r4_1_2_2_0_1_0_1 : frontier 4 2 f2436_state_r4_1_2_2_0_1_0_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_1 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_1_2_2_0_1_0_1]
  rfl
def f2436_state_r4_1_2_2_0_1_0_2 : CutState := ⟨11,[1041,6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129]),(false,[138,522,1034]),(false,[146,530]),(false,[546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,2128]),(false,[352])],0,10⟩
theorem f2436_children_r4_1_2_2_0_1_0_2 : frontier 4 3 f2436_state_r4_1_2_2_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_2 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_2_0_1_0_2]
  rfl
end ShanDenseSearch
