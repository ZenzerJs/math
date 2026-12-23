import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block67
import F2436Rep7Block68
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_0_3 : CutState := ⟨14,[8736,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r7_1_2_0_3 : frontier 4 7 f2436_state_r7_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_0_3 : cutEval 4 f2436_state_r7_1_2_0_3 = false := by
  rw [← frontier_correct 4 7, f2436_children_r7_1_2_0_3]
  rfl
def f2436_state_r7_1_2_0_4 : CutState := ⟨14,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r7_1_2_0_4 : frontier 4 1 f2436_state_r7_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_0_4 : cutEval 4 f2436_state_r7_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_0_4]
  rfl
def f2436_state_r7_1_2_0 : CutState := ⟨15,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r7_1_2_0 : frontier 4 1 f2436_state_r7_1_2_0 = [f2436_state_r7_1_2_0_0, f2436_state_r7_1_2_0_1, f2436_state_r7_1_2_0_2, f2436_state_r7_1_2_0_3, f2436_state_r7_1_2_0_4] := by decide +kernel
theorem f2436_done_r7_1_2_0 : cutEval 4 f2436_state_r7_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_0]
  simp [f2436_done_r7_1_2_0_0, f2436_done_r7_1_2_0_1, f2436_done_r7_1_2_0_2, f2436_done_r7_1_2_0_3, f2436_done_r7_1_2_0_4]
def f2436_state_r7_1_2_1_0_0_0_0 : CutState := ⟨11,[145,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,2081,4129]),(false,[138,522]),(false,[530,4114]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[276,8212]),(false,[164,8228]),(false,[8260]),(false,[336,2128]),(false,[224,2144])],0,10⟩
theorem f2436_children_r7_1_2_1_0_0_0_0 : frontier 4 4 f2436_state_r7_1_2_1_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_0_0_0_0 : cutEval 4 f2436_state_r7_1_2_1_0_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_1_0_0_0_0]
  rfl
def f2436_state_r7_1_2_1_0_0_0_1 : CutState := ⟨11,[273,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081,4129]),(false,[138,522]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[148,8212]),(false,[292,8228]),(false,[8260]),(false,[208,2128]),(false,[352,2144])],0,10⟩
theorem f2436_children_r7_1_2_1_0_0_0_1 : frontier 4 4 f2436_state_r7_1_2_1_0_0_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_0_0_0_1 : cutEval 4 f2436_state_r7_1_2_1_0_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_1_0_0_0_1]
  rfl
def f2436_state_r7_1_2_1_0_0_0_2 : CutState := ⟨11,[1041,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129]),(false,[138,522]),(false,[530,4114]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292]),(false,[]),(false,[208,336,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_1_0_0_0_2 : frontier 4 3 f2436_state_r7_1_2_1_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_0_0_0_2 : cutEval 4 f2436_state_r7_1_2_1_0_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_1_0_0_0_2]
  rfl
def f2436_state_r7_1_2_1_0_0_0_3 : CutState := ⟨11,[2065,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336]),(false,[224,352])],0,10⟩
theorem f2436_children_r7_1_2_1_0_0_0_3 : frontier 4 4 f2436_state_r7_1_2_1_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_0_0_0_3 : cutEval 4 f2436_state_r7_1_2_1_0_0_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_1_0_0_0_3]
  rfl
def f2436_state_r7_1_2_1_0_0_0_4 : CutState := ⟨11,[4113,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522]),(false,[530]),(false,[4130]),(false,[]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_0_0_0_4 : frontier 4 1 f2436_state_r7_1_2_1_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_0_0_0_4 : cutEval 4 f2436_state_r7_1_2_1_0_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_0_0_0_4]
  rfl
end ShanDenseSearch
