import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block41
import F2436Rep16Block43
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_3 : CutState := ⟨16,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[2561,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r16_1_3 : frontier 4 1 f2436_state_r16_1_3 = [f2436_state_r16_1_3_0, f2436_state_r16_1_3_1, f2436_state_r16_1_3_2] := by decide +kernel
theorem f2436_done_r16_1_3 : cutEval 4 f2436_state_r16_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3]
  simp [f2436_done_r16_1_3_0, f2436_done_r16_1_3_1, f2436_done_r16_1_3_2]
def f2436_state_r16_1_4_0 : CutState := ⟨15,[1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8708,8712,8720]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r16_1_4_0 : frontier 4 4 f2436_state_r16_1_4_0 = [] := by decide +kernel
theorem f2436_done_r16_1_4_0 : cutEval 4 f2436_state_r16_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_4_0]
  rfl
def f2436_state_r16_1_4_1_0 : CutState := ⟨14,[2561,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4640]),(true,[8706,8708,8720]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_1_4_1_0 : frontier 4 3 f2436_state_r16_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_0 : cutEval 4 f2436_state_r16_1_4_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_4_1_0]
  rfl
def f2436_state_r16_1_4_1_1 : CutState := ⟨14,[2564,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8720]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_1_4_1_1 : frontier 4 3 f2436_state_r16_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_1 : cutEval 4 f2436_state_r16_1_4_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_4_1_1]
  rfl
def f2436_state_r16_1_4_1_2_0_0 : CutState := ⟨12,[8706,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106]),(false,[146,1042]),(false,[4130]),(false,[194,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[8212]),(false,[]),(false,[]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_1_4_1_2_0_0 : frontier 4 1 f2436_state_r16_1_4_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_0 : cutEval 4 f2436_state_r16_1_4_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_0_0]
  rfl
def f2436_state_r16_1_4_1_2_0_1_0 : CutState := ⟨11,[145,8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[1057,2081]),(false,[138,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276]),(false,[2084]),(false,[]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r16_1_4_1_2_0_1_0 : frontier 4 2 f2436_state_r16_1_4_1_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1_0 : cutEval 4 f2436_state_r16_1_4_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_1_4_1_2_0_1_0]
  rfl
def f2436_state_r16_1_4_1_2_0_1_1 : CutState := ⟨11,[273,8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148]),(false,[4132]),(false,[4164]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r16_1_4_1_2_0_1_1 : frontier 4 4 f2436_state_r16_1_4_1_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1_1 : cutEval 4 f2436_state_r16_1_4_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_4_1_2_0_1_1]
  rfl
def f2436_state_r16_1_4_1_2_0_1_2 : CutState := ⟨11,[1041,8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,4106,8202]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[2116,4164]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r16_1_4_1_2_0_1_2 : frontier 4 3 f2436_state_r16_1_4_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1_2 : cutEval 4 f2436_state_r16_1_4_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_4_1_2_0_1_2]
  rfl
end ShanDenseSearch
