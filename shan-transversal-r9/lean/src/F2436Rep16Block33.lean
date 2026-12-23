import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block32
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_0_1 : CutState := ⟨14,[2564,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616]),(true,[8705,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[4130]),(false,[4162]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r16_1_2_0_1 : frontier 4 3 f2436_state_r16_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_0_1 : cutEval 4 f2436_state_r16_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_0_1]
  rfl
def f2436_state_r16_1_2_0_2 : CutState := ⟨14,[2568,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612]),(true,[8705,8708,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r16_1_2_0_2 : frontier 4 5 f2436_state_r16_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_0_2 : cutEval 4 f2436_state_r16_1_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_1_2_0_2]
  rfl
def f2436_state_r16_1_2_0_3 : CutState := ⟨14,[2576,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8736]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[4130]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r16_1_2_0_3 : frontier 4 3 f2436_state_r16_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_0_3 : cutEval 4 f2436_state_r16_1_2_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_0_3]
  rfl
def f2436_state_r16_1_2_0_4 : CutState := ⟨14,[2592,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r16_1_2_0_4 : frontier 4 3 f2436_state_r16_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r16_1_2_0_4 : cutEval 4 f2436_state_r16_1_2_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_0_4]
  rfl
def f2436_state_r16_1_2_0_5 : CutState := ⟨14,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r16_1_2_0_5 : frontier 4 1 f2436_state_r16_1_2_0_5 = [] := by decide +kernel
theorem f2436_done_r16_1_2_0_5 : cutEval 4 f2436_state_r16_1_2_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_0_5]
  rfl
def f2436_state_r16_1_2_0 : CutState := ⟨15,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r16_1_2_0 : frontier 4 1 f2436_state_r16_1_2_0 = [f2436_state_r16_1_2_0_0, f2436_state_r16_1_2_0_1, f2436_state_r16_1_2_0_2, f2436_state_r16_1_2_0_3, f2436_state_r16_1_2_0_4, f2436_state_r16_1_2_0_5] := by decide +kernel
theorem f2436_done_r16_1_2_0 : cutEval 4 f2436_state_r16_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_0]
  simp [f2436_done_r16_1_2_0_0, f2436_done_r16_1_2_0_1, f2436_done_r16_1_2_0_2, f2436_done_r16_1_2_0_3, f2436_done_r16_1_2_0_4, f2436_done_r16_1_2_0_5]
def f2436_state_r16_1_2_1_0_0 : CutState := ⟨13,[4610,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_0_0 : frontier 4 4 f2436_state_r16_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_0 : cutEval 4 f2436_state_r16_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_0_0]
  rfl
def f2436_state_r16_1_2_1_0_1_0 : CutState := ⟨12,[8706,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,2060]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_0_1_0 : frontier 4 3 f2436_state_r16_1_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_0 : cutEval 4 f2436_state_r16_1_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_0_1_0]
  rfl
end ShanDenseSearch
