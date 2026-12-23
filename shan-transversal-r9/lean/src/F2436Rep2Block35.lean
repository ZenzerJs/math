import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block33
import F2436Rep2Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_1_0 : CutState := ⟨14,[9217,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_1_0 : frontier 4 1 f2436_state_r2_1_2_1_0 = [f2436_state_r2_1_2_1_0_0, f2436_state_r2_1_2_1_0_1, f2436_state_r2_1_2_1_0_2, f2436_state_r2_1_2_1_0_3, f2436_state_r2_1_2_1_0_4] := by decide +kernel
theorem f2436_done_r2_1_2_1_0 : cutEval 4 f2436_state_r2_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_0]
  simp [f2436_done_r2_1_2_1_0_0, f2436_done_r2_1_2_1_0_1, f2436_done_r2_1_2_1_0_2, f2436_done_r2_1_2_1_0_3, f2436_done_r2_1_2_1_0_4]
def f2436_state_r2_1_2_1_1 : CutState := ⟨14,[9218,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146]),(false,[162]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148]),(false,[164]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_1_1 : frontier 4 3 f2436_state_r2_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_1 : cutEval 4 f2436_state_r2_1_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_1]
  rfl
def f2436_state_r2_1_2_1_2_0 : CutState := ⟨13,[6148,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146]),(false,[162]),(false,[194]),(false,[140,524]),(false,[148]),(false,[164]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r2_1_2_1_2_0 : frontier 4 2 f2436_state_r2_1_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_0 : cutEval 4 f2436_state_r2_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_1_2_1_2_0]
  rfl
def f2436_state_r2_1_2_1_2_1_0_0 : CutState := ⟨11,[145,10241,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,1057,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,1058,8226]),(false,[8258]),(false,[140,524]),(false,[2068,4116]),(false,[164,4132]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_0_0 : frontier 4 2 f2436_state_r2_1_2_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_0_0 : cutEval 4 f2436_state_r2_1_2_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_1_2_1_2_1_0_0]
  rfl
def f2436_state_r2_1_2_1_2_1_0_1 : CutState := ⟨11,[273,10241,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,524]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116]),(false,[208,2128]),(false,[])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_0_1 : frontier 4 3 f2436_state_r2_1_2_1_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_0_1 : cutEval 4 f2436_state_r2_1_2_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_2_1_0_1]
  rfl
def f2436_state_r2_1_2_1_2_1_0_2 : CutState := ⟨11,[529,10241,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,524]),(false,[148,2068,4116]),(false,[164,2084]),(false,[2116]),(false,[208,336,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_0_2 : frontier 4 3 f2436_state_r2_1_2_1_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_0_2 : cutEval 4 f2436_state_r2_1_2_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_2_1_0_2]
  rfl
def f2436_state_r2_1_2_1_2_1_0_3 : CutState := ⟨11,[1041,10241,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[138,1034]),(false,[146,8210]),(false,[162,1058]),(false,[]),(false,[140]),(false,[148,2068,4116]),(false,[4132]),(false,[]),(false,[208,336,2128]),(false,[352])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_0_3 : frontier 4 1 f2436_state_r2_1_2_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_0_3 : cutEval 4 f2436_state_r2_1_2_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_1_0_3]
  rfl
def f2436_state_r2_1_2_1_2_1_0_4 : CutState := ⟨11,[4113,10241,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[8258]),(false,[140,524]),(false,[148,2068]),(false,[164,2084,4132]),(false,[2116]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_0_4 : frontier 4 3 f2436_state_r2_1_2_1_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_0_4 : cutEval 4 f2436_state_r2_1_2_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_2_1_0_4]
  rfl
end ShanDenseSearch
