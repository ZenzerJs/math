import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_4_2_2_1 : CutState := ⟨12,[10272,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[266,1034,4106]),(false,[]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r8_0_0_4_2_2_1 : frontier 4 1 f2436_state_r8_0_0_4_2_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_1 : cutEval 4 f2436_state_r8_0_0_4_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_2_1]
  rfl
def f2436_state_r8_0_0_4_2_2_2 : CutState := ⟨12,[9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_2_2_2 : frontier 4 1 f2436_state_r8_0_0_4_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_2 : cutEval 4 f2436_state_r8_0_0_4_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_2_2]
  rfl
def f2436_state_r8_0_0_4_2_2 : CutState := ⟨13,[9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_2_2 : frontier 4 1 f2436_state_r8_0_0_4_2_2 = [f2436_state_r8_0_0_4_2_2_0, f2436_state_r8_0_0_4_2_2_1, f2436_state_r8_0_0_4_2_2_2] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2 : cutEval 4 f2436_state_r8_0_0_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_2]
  simp [f2436_done_r8_0_0_4_2_2_0, f2436_done_r8_0_0_4_2_2_1, f2436_done_r8_0_0_4_2_2_2]
def f2436_state_r8_0_0_4_2_3 : CutState := ⟨13,[9232,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529,4113]),(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[146,4114]),(false,[162,290,1058,8226]),(false,[322,4162,8258]),(false,[268,1036,2060,4108]),(false,[532,2068,4116]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_2_3 : frontier 4 2 f2436_state_r8_0_0_4_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_3 : cutEval 4 f2436_state_r8_0_0_4_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_0_4_2_3]
  rfl
def f2436_state_r8_0_0_4_2_4 : CutState := ⟨13,[9248,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[])],1,11⟩
theorem f2436_children_r8_0_0_4_2_4 : frontier 4 5 f2436_state_r8_0_0_4_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_4 : cutEval 4 f2436_state_r8_0_0_4_2_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_4_2_4]
  rfl
def f2436_state_r8_0_0_4_2_5 : CutState := ⟨13,[8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_0_4_2_5 : frontier 4 1 f2436_state_r8_0_0_4_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_5 : cutEval 4 f2436_state_r8_0_0_4_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_5]
  rfl
def f2436_state_r8_0_0_4_2 : CutState := ⟨14,[8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_0_4_2 : frontier 4 1 f2436_state_r8_0_0_4_2 = [f2436_state_r8_0_0_4_2_0, f2436_state_r8_0_0_4_2_1, f2436_state_r8_0_0_4_2_2, f2436_state_r8_0_0_4_2_3, f2436_state_r8_0_0_4_2_4, f2436_state_r8_0_0_4_2_5] := by decide +kernel
theorem f2436_done_r8_0_0_4_2 : cutEval 4 f2436_state_r8_0_0_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2]
  simp [f2436_done_r8_0_0_4_2_0, f2436_done_r8_0_0_4_2_1, f2436_done_r8_0_0_4_2_2, f2436_done_r8_0_0_4_2_3, f2436_done_r8_0_0_4_2_4, f2436_done_r8_0_0_4_2_5]
def f2436_state_r8_0_0_4_3 : CutState := ⟨14,[8720,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_0_4_3 : frontier 4 6 f2436_state_r8_0_0_4_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_3 : cutEval 4 f2436_state_r8_0_0_4_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_0_4_3]
  rfl
end ShanDenseSearch
