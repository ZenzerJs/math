import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_1_0_0_0 : CutState := ⟨13,[9218,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[146,274]),(false,[162,290]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_0_0 : frontier 4 1 f2436_state_r5_0_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_0 : cutEval 4 f2436_state_r5_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_0]
  rfl
def f2436_state_r5_0_1_0_0_1 : CutState := ⟨13,[9224,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_0_1 : frontier 4 5 f2436_state_r5_0_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_1 : cutEval 4 f2436_state_r5_0_1_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_0_1]
  rfl
def f2436_state_r5_0_1_0_0_2_0 : CutState := ⟨12,[10248,9232,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,4108]),(false,[532,2068]),(false,[548]),(false,[]),(false,[336,2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r5_0_1_0_0_2_0 : frontier 4 4 f2436_state_r5_0_1_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_2_0 : cutEval 4 f2436_state_r5_0_1_0_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_1_0_0_2_0]
  rfl
def f2436_state_r5_0_1_0_0_2_1 : CutState := ⟨12,[10272,9232,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[274]),(false,[162,290,1058]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[548]),(false,[]),(false,[336,2128]),(false,[224,352,608,1120])],0,11⟩
theorem f2436_children_r5_0_1_0_0_2_1 : frontier 4 4 f2436_state_r5_0_1_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_2_1 : cutEval 4 f2436_state_r5_0_1_0_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_1_0_0_2_1]
  rfl
def f2436_state_r5_0_1_0_0_2_2 : CutState := ⟨12,[9232,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068]),(false,[548]),(false,[]),(false,[208,336,592,2128,4176]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_0_2_2 : frontier 4 1 f2436_state_r5_0_1_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_2_2 : cutEval 4 f2436_state_r5_0_1_0_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_2_2]
  rfl
def f2436_state_r5_0_1_0_0_2 : CutState := ⟨13,[9232,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068]),(false,[548]),(false,[]),(false,[208,336,592,2128,4176]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_0_2 : frontier 4 1 f2436_state_r5_0_1_0_0_2 = [f2436_state_r5_0_1_0_0_2_0, f2436_state_r5_0_1_0_0_2_1, f2436_state_r5_0_1_0_0_2_2] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_2 : cutEval 4 f2436_state_r5_0_1_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_2]
  simp [f2436_done_r5_0_1_0_0_2_0, f2436_done_r5_0_1_0_0_2_1, f2436_done_r5_0_1_0_0_2_2]
def f2436_state_r5_0_1_0_0_3_0 : CutState := ⟨12,[10248,9248,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290]),(false,[8258]),(false,[140,524,1036,4108]),(false,[532]),(false,[548,2084]),(false,[]),(false,[336,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r5_0_1_0_0_3_0 : frontier 4 4 f2436_state_r5_0_1_0_0_3_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_3_0 : cutEval 4 f2436_state_r5_0_1_0_0_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_1_0_0_3_0]
  rfl
def f2436_state_r5_0_1_0_0_3_1 : CutState := ⟨12,[10256,9248,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[290]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084]),(false,[]),(false,[208,336,592,1104]),(false,[352,2144])],0,11⟩
theorem f2436_children_r5_0_1_0_0_3_1 : frontier 4 4 f2436_state_r5_0_1_0_0_3_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_3_1 : cutEval 4 f2436_state_r5_0_1_0_0_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_1_0_0_3_1]
  rfl
end ShanDenseSearch
