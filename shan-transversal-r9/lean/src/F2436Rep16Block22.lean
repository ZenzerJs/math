import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_3_1_0_0 : CutState := ⟨13,[4609,2562,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8736]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r16_0_3_1_0_0 : frontier 4 5 f2436_state_r16_0_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_0_0 : cutEval 4 f2436_state_r16_0_3_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_3_1_0_0]
  rfl
def f2436_state_r16_0_3_1_0_1 : CutState := ⟨13,[4624,2562,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,1104]),(false,[1120])],1,11⟩
theorem f2436_children_r16_0_3_1_0_1 : frontier 4 2 f2436_state_r16_0_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_0_1 : cutEval 4 f2436_state_r16_0_3_1_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_0_3_1_0_1]
  rfl
def f2436_state_r16_0_3_1_0_2 : CutState := ⟨13,[2562,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_0_3_1_0_2 : frontier 4 1 f2436_state_r16_0_3_1_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_0_2 : cutEval 4 f2436_state_r16_0_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_3_1_0_2]
  rfl
def f2436_state_r16_0_3_1_0 : CutState := ⟨14,[2562,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8708,8736]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_0_3_1_0 : frontier 4 1 f2436_state_r16_0_3_1_0 = [f2436_state_r16_0_3_1_0_0, f2436_state_r16_0_3_1_0_1, f2436_state_r16_0_3_1_0_2] := by decide +kernel
theorem f2436_done_r16_0_3_1_0 : cutEval 4 f2436_state_r16_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_3_1_0]
  simp [f2436_done_r16_0_3_1_0_0, f2436_done_r16_0_3_1_0_1, f2436_done_r16_0_3_1_0_2]
def f2436_state_r16_0_3_1_1 : CutState := ⟨14,[2564,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8736]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_0_3_1_1 : frontier 4 6 f2436_state_r16_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_1 : cutEval 4 f2436_state_r16_0_3_1_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r16_0_3_1_1]
  rfl
def f2436_state_r16_0_3_1_2 : CutState := ⟨14,[2576,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8736]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,1042,4114]),(false,[2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,1044,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[])],2,11⟩
theorem f2436_children_r16_0_3_1_2 : frontier 4 6 f2436_state_r16_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_2 : cutEval 4 f2436_state_r16_0_3_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r16_0_3_1_2]
  rfl
def f2436_state_r16_0_3_1_3_0_0 : CutState := ⟨12,[8706,4609,2592,1544,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_0_3_1_3_0_0 : frontier 4 5 f2436_state_r16_0_3_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_3_0_0 : cutEval 4 f2436_state_r16_0_3_1_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_3_1_3_0_0]
  rfl
def f2436_state_r16_0_3_1_3_0_1 : CutState := ⟨12,[8708,4609,2592,1544,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[592,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_0_3_1_3_0_1 : frontier 4 5 f2436_state_r16_0_3_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_3_1_3_0_1 : cutEval 4 f2436_state_r16_0_3_1_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_3_1_3_0_1]
  rfl
end ShanDenseSearch
