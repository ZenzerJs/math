import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block15
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_4_0_1_1 : CutState := ⟨12,[10256,9220,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[1042]),(false,[290,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,4116]),(false,[2084]),(false,[]),(false,[592,1104,4176]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r8_0_0_4_0_1_1 : frontier 4 5 f2436_state_r8_0_0_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_1_1 : cutEval 4 f2436_state_r8_0_0_4_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_4_0_1_1]
  rfl
def f2436_state_r8_0_0_4_0_1_2 : CutState := ⟨12,[10272,9220,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[]),(false,[]),(false,[2128]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r8_0_0_4_0_1_2 : frontier 4 1 f2436_state_r8_0_0_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_1_2 : cutEval 4 f2436_state_r8_0_0_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_0_1_2]
  rfl
def f2436_state_r8_0_0_4_0_1_3 : CutState := ⟨12,[9220,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[1042]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_0_1_3 : frontier 4 1 f2436_state_r8_0_0_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_1_3 : cutEval 4 f2436_state_r8_0_0_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_0_1_3]
  rfl
def f2436_state_r8_0_0_4_0_1 : CutState := ⟨13,[9220,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[1042]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_0_1 : frontier 4 1 f2436_state_r8_0_0_4_0_1 = [f2436_state_r8_0_0_4_0_1_0, f2436_state_r8_0_0_4_0_1_1, f2436_state_r8_0_0_4_0_1_2, f2436_state_r8_0_0_4_0_1_3] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_1 : cutEval 4 f2436_state_r8_0_0_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_0_1]
  simp [f2436_done_r8_0_0_4_0_1_0, f2436_done_r8_0_0_4_0_1_1, f2436_done_r8_0_0_4_0_1_2, f2436_done_r8_0_0_4_0_1_3]
def f2436_state_r8_0_0_4_0_2 : CutState := ⟨13,[9224,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,4106]),(false,[1042,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_0_2 : frontier 4 5 f2436_state_r8_0_0_4_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_2 : cutEval 4 f2436_state_r8_0_0_4_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_4_0_2]
  rfl
def f2436_state_r8_0_0_4_0_3 : CutState := ⟨13,[9232,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[146,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[]),(false,[]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_4_0_3 : frontier 4 1 f2436_state_r8_0_0_4_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_3 : cutEval 4 f2436_state_r8_0_0_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_0_3]
  rfl
def f2436_state_r8_0_0_4_0_4 : CutState := ⟨13,[9248,8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,4113]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,290]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084]),(false,[]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r8_0_0_4_0_4 : frontier 4 5 f2436_state_r8_0_0_4_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_4 : cutEval 4 f2436_state_r8_0_0_4_0_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_4_0_4]
  rfl
def f2436_state_r8_0_0_4_0_5 : CutState := ⟨13,[8705,4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_0_0_4_0_5 : frontier 4 1 f2436_state_r8_0_0_4_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_0_5 : cutEval 4 f2436_state_r8_0_0_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_0_5]
  rfl
end ShanDenseSearch
