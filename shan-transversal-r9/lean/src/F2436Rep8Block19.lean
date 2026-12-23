import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_4_2_0 : CutState := ⟨13,[9217,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_2_0 : frontier 4 6 f2436_state_r8_0_0_4_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_0 : cutEval 4 f2436_state_r8_0_0_4_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_0_4_2_0]
  rfl
def f2436_state_r8_0_0_4_2_1 : CutState := ⟨13,[9218,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,4114]),(false,[162,290]),(false,[194,322,4162]),(false,[268,1036,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_2_1 : frontier 4 1 f2436_state_r8_0_0_4_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_1 : cutEval 4 f2436_state_r8_0_0_4_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_1]
  rfl
def f2436_state_r8_0_0_4_2_2_0_0 : CutState := ⟨11,[145,10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[1034,4106]),(false,[1042]),(false,[290,8226]),(false,[8258]),(false,[140,268,2060,4108]),(false,[532,4116]),(false,[]),(false,[4164]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r8_0_0_4_2_2_0_0 : frontier 4 1 f2436_state_r8_0_0_4_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0_0 : cutEval 4 f2436_state_r8_0_0_4_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_2_0_0]
  rfl
def f2436_state_r8_0_0_4_2_2_0_1 : CutState := ⟨11,[529,10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[2084]),(false,[2116,4164]),(false,[1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_0_4_2_2_0_1 : frontier 4 4 f2436_state_r8_0_0_4_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0_1 : cutEval 4 f2436_state_r8_0_0_4_2_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_4_2_2_0_1]
  rfl
def f2436_state_r8_0_0_4_2_2_0_2 : CutState := ⟨11,[1041,10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[266,1034,4106]),(false,[]),(false,[290,8226]),(false,[322,8258]),(false,[140,2060,4108]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_0_4_2_2_0_2 : frontier 4 3 f2436_state_r8_0_0_4_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0_2 : cutEval 4 f2436_state_r8_0_0_4_2_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_4_2_2_0_2]
  rfl
def f2436_state_r8_0_0_4_2_2_0_3 : CutState := ⟨11,[4113,10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[8226]),(false,[8258]),(false,[140,268,2060,4108]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_0_4_2_2_0_3 : frontier 4 5 f2436_state_r8_0_0_4_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0_3 : cutEval 4 f2436_state_r8_0_0_4_2_2_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_4_2_2_0_3]
  rfl
def f2436_state_r8_0_0_4_2_2_0_4 : CutState := ⟨11,[10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r8_0_0_4_2_2_0_4 : frontier 4 4 f2436_state_r8_0_0_4_2_2_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0_4 : cutEval 4 f2436_state_r8_0_0_4_2_2_0_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_4_2_2_0_4]
  rfl
def f2436_state_r8_0_0_4_2_2_0 : CutState := ⟨12,[10256,9220,8712,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,8225]),(false,[266,1034,4106]),(false,[1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r8_0_0_4_2_2_0 : frontier 4 1 f2436_state_r8_0_0_4_2_2_0 = [f2436_state_r8_0_0_4_2_2_0_0, f2436_state_r8_0_0_4_2_2_0_1, f2436_state_r8_0_0_4_2_2_0_2, f2436_state_r8_0_0_4_2_2_0_3, f2436_state_r8_0_0_4_2_2_0_4] := by decide +kernel
theorem f2436_done_r8_0_0_4_2_2_0 : cutEval 4 f2436_state_r8_0_0_4_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_2_2_0]
  simp [f2436_done_r8_0_0_4_2_2_0_0, f2436_done_r8_0_0_4_2_2_0_1, f2436_done_r8_0_0_4_2_2_0_2, f2436_done_r8_0_0_4_2_2_0_3, f2436_done_r8_0_0_4_2_2_0_4]
end ShanDenseSearch
