import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_1_3_0_1_4 : CutState := ⟨11,[8209,8708,4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r16_1_2_1_3_0_1_4 : frontier 4 3 f2436_state_r16_1_2_1_3_0_1_4 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0_1_4 : cutEval 4 f2436_state_r16_1_2_1_3_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_3_0_1_4]
  rfl
def f2436_state_r16_1_2_1_3_0_1_5 : CutState := ⟨11,[8708,4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_3_0_1_5 : frontier 4 1 f2436_state_r16_1_2_1_3_0_1_5 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0_1_5 : cutEval 4 f2436_state_r16_1_2_1_3_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_3_0_1_5]
  rfl
def f2436_state_r16_1_2_1_3_0_1 : CutState := ⟨12,[8708,4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_3_0_1 : frontier 4 1 f2436_state_r16_1_2_1_3_0_1 = [f2436_state_r16_1_2_1_3_0_1_0, f2436_state_r16_1_2_1_3_0_1_1, f2436_state_r16_1_2_1_3_0_1_2, f2436_state_r16_1_2_1_3_0_1_3, f2436_state_r16_1_2_1_3_0_1_4, f2436_state_r16_1_2_1_3_0_1_5] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0_1 : cutEval 4 f2436_state_r16_1_2_1_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_3_0_1]
  simp [f2436_done_r16_1_2_1_3_0_1_0, f2436_done_r16_1_2_1_3_0_1_1, f2436_done_r16_1_2_1_3_0_1_2, f2436_done_r16_1_2_1_3_0_1_3, f2436_done_r16_1_2_1_3_0_1_4, f2436_done_r16_1_2_1_3_0_1_5]
def f2436_state_r16_1_2_1_3_0_2 : CutState := ⟨12,[8720,4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_3_0_2 : frontier 4 4 f2436_state_r16_1_2_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0_2 : cutEval 4 f2436_state_r16_1_2_1_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_3_0_2]
  rfl
def f2436_state_r16_1_2_1_3_0_3 : CutState := ⟨12,[4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_3_0_3 : frontier 4 1 f2436_state_r16_1_2_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0_3 : cutEval 4 f2436_state_r16_1_2_1_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_3_0_3]
  rfl
def f2436_state_r16_1_2_1_3_0 : CutState := ⟨13,[4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_3_0 : frontier 4 1 f2436_state_r16_1_2_1_3_0 = [f2436_state_r16_1_2_1_3_0_0, f2436_state_r16_1_2_1_3_0_1, f2436_state_r16_1_2_1_3_0_2, f2436_state_r16_1_2_1_3_0_3] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_0 : cutEval 4 f2436_state_r16_1_2_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_3_0]
  simp [f2436_done_r16_1_2_1_3_0_0, f2436_done_r16_1_2_1_3_0_1, f2436_done_r16_1_2_1_3_0_2, f2436_done_r16_1_2_1_3_0_3]
def f2436_state_r16_1_2_1_3_1 : CutState := ⟨13,[4610,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_3_1 : frontier 4 1 f2436_state_r16_1_2_1_3_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_1 : cutEval 4 f2436_state_r16_1_2_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_3_1]
  rfl
def f2436_state_r16_1_2_1_3_2 : CutState := ⟨13,[4612,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_3_2 : frontier 4 5 f2436_state_r16_1_2_1_3_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_3_2 : cutEval 4 f2436_state_r16_1_2_1_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_1_2_1_3_2]
  rfl
end ShanDenseSearch
