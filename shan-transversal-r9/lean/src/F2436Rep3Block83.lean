import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block82
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_2_1_0_2_2 : CutState := ⟨12,[10272,6152,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[1090,8258]),(false,[140,524,1036]),(false,[2068]),(false,[164,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_1_2_1_0_2_2 : frontier 4 4 f2436_state_r3_1_2_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_2_2 : cutEval 4 f2436_state_r3_1_2_1_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_1_0_2_2]
  rfl
def f2436_state_r3_1_2_1_0_2_3 : CutState := ⟨12,[6152,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_1_2_1_0_2_3 : frontier 4 1 f2436_state_r3_1_2_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_2_3 : cutEval 4 f2436_state_r3_1_2_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_0_2_3]
  rfl
def f2436_state_r3_1_2_1_0_2 : CutState := ⟨13,[6152,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_1_2_1_0_2 : frontier 4 1 f2436_state_r3_1_2_1_0_2 = [f2436_state_r3_1_2_1_0_2_0, f2436_state_r3_1_2_1_0_2_1, f2436_state_r3_1_2_1_0_2_2, f2436_state_r3_1_2_1_0_2_3] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_2 : cutEval 4 f2436_state_r3_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_0_2]
  simp [f2436_done_r3_1_2_1_0_2_0, f2436_done_r3_1_2_1_0_2_1, f2436_done_r3_1_2_1_0_2_2, f2436_done_r3_1_2_1_0_2_3]
def f2436_state_r3_1_2_1_0_3 : CutState := ⟨13,[6160,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273,1041]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162]),(false,[1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_1_2_1_0_3 : frontier 4 2 f2436_state_r3_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_3 : cutEval 4 f2436_state_r3_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_2_1_0_3]
  rfl
def f2436_state_r3_1_2_1_0_4 : CutState := ⟨13,[6176,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057]),(false,[138,1034]),(false,[146]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164]),(false,[]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_1_2_1_0_4 : frontier 4 2 f2436_state_r3_1_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_4 : cutEval 4 f2436_state_r3_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_2_1_0_4]
  rfl
def f2436_state_r3_1_2_1_0_5 : CutState := ⟨13,[8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_1_2_1_0_5 : frontier 4 1 f2436_state_r3_1_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_0_5 : cutEval 4 f2436_state_r3_1_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_0_5]
  rfl
def f2436_state_r3_1_2_1_0 : CutState := ⟨14,[8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_1_2_1_0 : frontier 4 1 f2436_state_r3_1_2_1_0 = [f2436_state_r3_1_2_1_0_0, f2436_state_r3_1_2_1_0_1, f2436_state_r3_1_2_1_0_2, f2436_state_r3_1_2_1_0_3, f2436_state_r3_1_2_1_0_4, f2436_state_r3_1_2_1_0_5] := by decide +kernel
theorem f2436_done_r3_1_2_1_0 : cutEval 4 f2436_state_r3_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_0]
  simp [f2436_done_r3_1_2_1_0_0, f2436_done_r3_1_2_1_0_1, f2436_done_r3_1_2_1_0_2, f2436_done_r3_1_2_1_0_3, f2436_done_r3_1_2_1_0_4, f2436_done_r3_1_2_1_0_5]
def f2436_state_r3_1_2_1_1_0_0 : CutState := ⟨12,[10256,6145,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,4116]),(false,[2084]),(false,[196,2116,4164]),(false,[208,336,1104]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r3_1_2_1_1_0_0 : frontier 4 4 f2436_state_r3_1_2_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_1_0_0 : cutEval 4 f2436_state_r3_1_2_1_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_1_1_0_0]
  rfl
end ShanDenseSearch
