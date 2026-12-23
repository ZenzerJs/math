import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block41
import F2436Rep16Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_3_1_3_0_2 : CutState := ⟨12,[4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r16_1_3_1_3_0_2 : frontier 4 1 f2436_state_r16_1_3_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0_2 : cutEval 4 f2436_state_r16_1_3_1_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_0_2]
  rfl
def f2436_state_r16_1_3_1_3_0 : CutState := ⟨13,[4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r16_1_3_1_3_0 : frontier 4 1 f2436_state_r16_1_3_1_3_0 = [f2436_state_r16_1_3_1_3_0_0, f2436_state_r16_1_3_1_3_0_1, f2436_state_r16_1_3_1_3_0_2] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_0 : cutEval 4 f2436_state_r16_1_3_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_0]
  simp [f2436_done_r16_1_3_1_3_0_0, f2436_done_r16_1_3_1_3_0_1, f2436_done_r16_1_3_1_3_0_2]
def f2436_state_r16_1_3_1_3_1 : CutState := ⟨13,[4624,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,1041,2065]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r16_1_3_1_3_1 : frontier 4 1 f2436_state_r16_1_3_1_3_1 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_1 : cutEval 4 f2436_state_r16_1_3_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_1]
  rfl
def f2436_state_r16_1_3_1_3_2 : CutState := ⟨13,[2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_1_3_1_3_2 : frontier 4 1 f2436_state_r16_1_3_1_3_2 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_3_2 : cutEval 4 f2436_state_r16_1_3_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3_2]
  rfl
def f2436_state_r16_1_3_1_3 : CutState := ⟨14,[2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r16_1_3_1_3 : frontier 4 1 f2436_state_r16_1_3_1_3 = [f2436_state_r16_1_3_1_3_0, f2436_state_r16_1_3_1_3_1, f2436_state_r16_1_3_1_3_2] := by decide +kernel
theorem f2436_done_r16_1_3_1_3 : cutEval 4 f2436_state_r16_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_3]
  simp [f2436_done_r16_1_3_1_3_0, f2436_done_r16_1_3_1_3_1, f2436_done_r16_1_3_1_3_2]
def f2436_state_r16_1_3_1_4 : CutState := ⟨14,[1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8736]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],3,11⟩
theorem f2436_children_r16_1_3_1_4 : frontier 4 1 f2436_state_r16_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r16_1_3_1_4 : cutEval 4 f2436_state_r16_1_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1_4]
  rfl
def f2436_state_r16_1_3_1 : CutState := ⟨15,[1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8736]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],3,11⟩
theorem f2436_children_r16_1_3_1 : frontier 4 1 f2436_state_r16_1_3_1 = [f2436_state_r16_1_3_1_0, f2436_state_r16_1_3_1_1, f2436_state_r16_1_3_1_2, f2436_state_r16_1_3_1_3, f2436_state_r16_1_3_1_4] := by decide +kernel
theorem f2436_done_r16_1_3_1 : cutEval 4 f2436_state_r16_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_1]
  simp [f2436_done_r16_1_3_1_0, f2436_done_r16_1_3_1_1, f2436_done_r16_1_3_1_2, f2436_done_r16_1_3_1_3, f2436_done_r16_1_3_1_4]
def f2436_state_r16_1_3_2 : CutState := ⟨15,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r16_1_3_2 : frontier 4 1 f2436_state_r16_1_3_2 = [] := by decide +kernel
theorem f2436_done_r16_1_3_2 : cutEval 4 f2436_state_r16_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_3_2]
  rfl
end ShanDenseSearch
