import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block61
import F2436Rep11Block62
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_0_2 : CutState := ⟨14,[4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r11_1_2_0_2 : frontier 4 1 f2436_state_r11_1_2_0_2 = [f2436_state_r11_1_2_0_2_0, f2436_state_r11_1_2_0_2_1, f2436_state_r11_1_2_0_2_2, f2436_state_r11_1_2_0_2_3, f2436_state_r11_1_2_0_2_4] := by decide +kernel
theorem f2436_done_r11_1_2_0_2 : cutEval 4 f2436_state_r11_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_0_2]
  simp [f2436_done_r11_1_2_0_2_0, f2436_done_r11_1_2_0_2_1, f2436_done_r11_1_2_0_2_2, f2436_done_r11_1_2_0_2_3, f2436_done_r11_1_2_0_2_4]
def f2436_state_r11_1_2_0_3 : CutState := ⟨14,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r11_1_2_0_3 : frontier 4 1 f2436_state_r11_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_0_3 : cutEval 4 f2436_state_r11_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_0_3]
  rfl
def f2436_state_r11_1_2_0 : CutState := ⟨15,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r11_1_2_0 : frontier 4 1 f2436_state_r11_1_2_0 = [f2436_state_r11_1_2_0_0, f2436_state_r11_1_2_0_1, f2436_state_r11_1_2_0_2, f2436_state_r11_1_2_0_3] := by decide +kernel
theorem f2436_done_r11_1_2_0 : cutEval 4 f2436_state_r11_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_0]
  simp [f2436_done_r11_1_2_0_0, f2436_done_r11_1_2_0_1, f2436_done_r11_1_2_0_2, f2436_done_r11_1_2_0_3]
def f2436_state_r11_1_2_1_0_0 : CutState := ⟨13,[8706,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[4130]),(false,[4162]),(false,[140,1036,4108]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r11_1_2_1_0_0 : frontier 4 2 f2436_state_r11_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_0 : cutEval 4 f2436_state_r11_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_1_2_1_0_0]
  rfl
def f2436_state_r11_1_2_1_0_1_0 : CutState := ⟨12,[9217,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r11_1_2_1_0_1_0 : frontier 4 4 f2436_state_r11_1_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_1_0 : cutEval 4 f2436_state_r11_1_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_0_1_0]
  rfl
def f2436_state_r11_1_2_1_0_1_1 : CutState := ⟨12,[9218,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r11_1_2_1_0_1_1 : frontier 4 4 f2436_state_r11_1_2_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_1_1 : cutEval 4 f2436_state_r11_1_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_0_1_1]
  rfl
def f2436_state_r11_1_2_1_0_1_2 : CutState := ⟨12,[9248,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,4162]),(false,[1036,4108]),(false,[276]),(false,[]),(false,[4164]),(false,[336,1104]),(false,[])],0,11⟩
theorem f2436_children_r11_1_2_1_0_1_2 : frontier 4 1 f2436_state_r11_1_2_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_1_2 : cutEval 4 f2436_state_r11_1_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_1_2]
  rfl
def f2436_state_r11_1_2_1_0_1_3 : CutState := ⟨12,[8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_1_2_1_0_1_3 : frontier 4 1 f2436_state_r11_1_2_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_1_3 : cutEval 4 f2436_state_r11_1_2_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_1_3]
  rfl
end ShanDenseSearch
