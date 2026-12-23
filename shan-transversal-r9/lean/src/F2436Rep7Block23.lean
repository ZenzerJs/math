import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_0_1 : CutState := ⟨14,[8708,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r7_0_3_0_1 : frontier 4 1 f2436_state_r7_0_3_0_1 = [f2436_state_r7_0_3_0_1_0, f2436_state_r7_0_3_0_1_1, f2436_state_r7_0_3_0_1_2, f2436_state_r7_0_3_0_1_3, f2436_state_r7_0_3_0_1_4] := by decide +kernel
theorem f2436_done_r7_0_3_0_1 : cutEval 4 f2436_state_r7_0_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_0_1]
  simp [f2436_done_r7_0_3_0_1_0, f2436_done_r7_0_3_0_1_1, f2436_done_r7_0_3_0_1_2, f2436_done_r7_0_3_0_1_3, f2436_done_r7_0_3_0_1_4]
def f2436_state_r7_0_3_0_2_0 : CutState := ⟨13,[9217,8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_0_2_0 : frontier 4 2 f2436_state_r7_0_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_2_0 : cutEval 4 f2436_state_r7_0_3_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_3_0_2_0]
  rfl
def f2436_state_r7_0_3_0_2_1 : CutState := ⟨13,[9218,8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,4114]),(false,[162,290]),(false,[194,322,4162]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_0_2_1 : frontier 4 1 f2436_state_r7_0_3_0_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_2_1 : cutEval 4 f2436_state_r7_0_3_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_0_2_1]
  rfl
def f2436_state_r7_0_3_0_2_2 : CutState := ⟨13,[9220,8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,2068]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_0_2_2 : frontier 4 5 f2436_state_r7_0_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_2_2 : cutEval 4 f2436_state_r7_0_3_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_0_2_2]
  rfl
def f2436_state_r7_0_3_0_2_3 : CutState := ⟨13,[9248,8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[])],1,11⟩
theorem f2436_children_r7_0_3_0_2_3 : frontier 4 2 f2436_state_r7_0_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_2_3 : cutEval 4 f2436_state_r7_0_3_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_3_0_2_3]
  rfl
def f2436_state_r7_0_3_0_2_4 : CutState := ⟨13,[8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r7_0_3_0_2_4 : frontier 4 1 f2436_state_r7_0_3_0_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_2_4 : cutEval 4 f2436_state_r7_0_3_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_0_2_4]
  rfl
def f2436_state_r7_0_3_0_2 : CutState := ⟨14,[8712,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r7_0_3_0_2 : frontier 4 1 f2436_state_r7_0_3_0_2 = [f2436_state_r7_0_3_0_2_0, f2436_state_r7_0_3_0_2_1, f2436_state_r7_0_3_0_2_2, f2436_state_r7_0_3_0_2_3, f2436_state_r7_0_3_0_2_4] := by decide +kernel
theorem f2436_done_r7_0_3_0_2 : cutEval 4 f2436_state_r7_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_0_2]
  simp [f2436_done_r7_0_3_0_2_0, f2436_done_r7_0_3_0_2_1, f2436_done_r7_0_3_0_2_2, f2436_done_r7_0_3_0_2_3, f2436_done_r7_0_3_0_2_4]
def f2436_state_r7_0_3_0_3_0_0 : CutState := ⟨12,[6152,9217,8736,2562,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,8204]),(false,[532]),(false,[2084]),(false,[]),(false,[592]),(false,[352,2144])],0,11⟩
theorem f2436_children_r7_0_3_0_3_0_0 : frontier 4 5 f2436_state_r7_0_3_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_0_3_0_0 : cutEval 4 f2436_state_r7_0_3_0_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_0_3_0_0]
  rfl
end ShanDenseSearch
