import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block52
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_2_0_1_0_3 : CutState := ⟨11,[2065,6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[546]),(false,[578]),(false,[140]),(false,[148,276]),(false,[164,292,2084]),(false,[]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r4_1_2_2_0_1_0_3 : frontier 4 3 f2436_state_r4_1_2_2_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_3 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_2_0_1_0_3]
  rfl
def f2436_state_r4_1_2_2_0_1_0_4 : CutState := ⟨11,[4113,6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,1058]),(false,[1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r4_1_2_2_0_1_0_4 : frontier 4 3 f2436_state_r4_1_2_2_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_4 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_2_0_1_0_4]
  rfl
def f2436_state_r4_1_2_2_0_1_0_5 : CutState := ⟨11,[6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_2_0_1_0_5 : frontier 4 1 f2436_state_r4_1_2_2_0_1_0_5 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0_5 : cutEval 4 f2436_state_r4_1_2_2_0_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_1_0_5]
  rfl
def f2436_state_r4_1_2_2_0_1_0 : CutState := ⟨12,[6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_2_0_1_0 : frontier 4 1 f2436_state_r4_1_2_2_0_1_0 = [f2436_state_r4_1_2_2_0_1_0_0, f2436_state_r4_1_2_2_0_1_0_1, f2436_state_r4_1_2_2_0_1_0_2, f2436_state_r4_1_2_2_0_1_0_3, f2436_state_r4_1_2_2_0_1_0_4, f2436_state_r4_1_2_2_0_1_0_5] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_0 : cutEval 4 f2436_state_r4_1_2_2_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_1_0]
  simp [f2436_done_r4_1_2_2_0_1_0_0, f2436_done_r4_1_2_2_0_1_0_1, f2436_done_r4_1_2_2_0_1_0_2, f2436_done_r4_1_2_2_0_1_0_3, f2436_done_r4_1_2_2_0_1_0_4, f2436_done_r4_1_2_2_0_1_0_5]
def f2436_state_r4_1_2_2_0_1_1 : CutState := ⟨12,[9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_2_0_1_1 : frontier 4 1 f2436_state_r4_1_2_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1_1 : cutEval 4 f2436_state_r4_1_2_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_1_1]
  rfl
def f2436_state_r4_1_2_2_0_1 : CutState := ⟨13,[9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_2_0_1 : frontier 4 1 f2436_state_r4_1_2_2_0_1 = [f2436_state_r4_1_2_2_0_1_0, f2436_state_r4_1_2_2_0_1_1] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_1 : cutEval 4 f2436_state_r4_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_1]
  simp [f2436_done_r4_1_2_2_0_1_0, f2436_done_r4_1_2_2_0_1_1]
def f2436_state_r4_1_2_2_0_2 : CutState := ⟨13,[8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,1090]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_2_0_2 : frontier 4 1 f2436_state_r4_1_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_2_0_2 : cutEval 4 f2436_state_r4_1_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0_2]
  rfl
def f2436_state_r4_1_2_2_0 : CutState := ⟨14,[8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(true,[6145,6152,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,1090]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_2_0 : frontier 4 1 f2436_state_r4_1_2_2_0 = [f2436_state_r4_1_2_2_0_0, f2436_state_r4_1_2_2_0_1, f2436_state_r4_1_2_2_0_2] := by decide +kernel
theorem f2436_done_r4_1_2_2_0 : cutEval 4 f2436_state_r4_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_2_0]
  simp [f2436_done_r4_1_2_2_0_0, f2436_done_r4_1_2_2_0_1, f2436_done_r4_1_2_2_0_2]
end ShanDenseSearch
