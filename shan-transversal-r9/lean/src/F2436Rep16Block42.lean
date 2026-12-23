import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_3_1_1 : CutState := ⟨14,[2564,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8736]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_1_3_1_1 : frontier 4 3 f2436_state_r16_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_1 : cutEval 4 f2436_state_r16_1_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_3_1_1]
  rfl
def f2436_state_r16_1_3_1_2 : CutState := ⟨14,[2576,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8736]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[])],2,11⟩
theorem f2436_children_r16_1_3_1_2 : frontier 4 1 f2436_state_r16_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_2 : cutEval 4 f2436_state_r16_1_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_2]
  rfl
def f2436_state_r16_1_3_1_3_0_0 : CutState := ⟨12,[8706,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[592,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_3_1_3_0_0 : frontier 4 1 f2436_state_r16_1_3_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_0 : cutEval 4 f2436_state_r16_1_3_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_0_0]
  rfl
def f2436_state_r16_1_3_1_3_0_1_0 : CutState := ⟨11,[145,8708,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116]),(false,[592,4176]),(false,[])],0,10⟩
theorem f2436_children_r16_1_3_1_3_0_1_0 : frontier 4 3 f2436_state_r16_1_3_1_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_1_0 : cutEval 4 f2436_state_r16_1_3_1_3_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_3_1_3_0_1_0]
  rfl
def f2436_state_r16_1_3_1_3_0_1_1 : CutState := ⟨11,[1041,8708,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[138,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[4176]),(false,[8288])],0,10⟩
theorem f2436_children_r16_1_3_1_3_0_1_1 : frontier 4 3 f2436_state_r16_1_3_1_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_1_1 : cutEval 4 f2436_state_r16_1_3_1_3_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_3_1_3_0_1_1]
  rfl
def f2436_state_r16_1_3_1_3_0_1_2 : CutState := ⟨11,[2065,8708,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[4116]),(false,[164]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r16_1_3_1_3_0_1_2 : frontier 4 4 f2436_state_r16_1_3_1_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_1_2 : cutEval 4 f2436_state_r16_1_3_1_3_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_3_1_3_0_1_2]
  rfl
def f2436_state_r16_1_3_1_3_0_1_3 : CutState := ⟨11,[8708,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_3_1_3_0_1_3 : frontier 4 4 f2436_state_r16_1_3_1_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_1_3 : cutEval 4 f2436_state_r16_1_3_1_3_0_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_3_1_3_0_1_3]
  rfl
def f2436_state_r16_1_3_1_3_0_1 : CutState := ⟨12,[8708,4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_3_1_3_0_1 : frontier 4 1 f2436_state_r16_1_3_1_3_0_1 = [f2436_state_r16_1_3_1_3_0_1_0, f2436_state_r16_1_3_1_3_0_1_1, f2436_state_r16_1_3_1_3_0_1_2, f2436_state_r16_1_3_1_3_0_1_3] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_1 : cutEval 4 f2436_state_r16_1_3_1_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_0_1]
  simp [f2436_done_r16_1_3_1_3_0_1_0, f2436_done_r16_1_3_1_3_0_1_1, f2436_done_r16_1_3_1_3_0_1_2, f2436_done_r16_1_3_1_3_0_1_3]
end ShanDenseSearch
