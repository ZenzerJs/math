import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_1_1_0_1_0 : CutState := ⟨11,[145,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[8226]),(false,[8258]),(false,[140,1036]),(false,[2068,4116]),(false,[164,4132]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r4_1_2_1_1_0_1_0 : frontier 4 3 f2436_state_r4_1_2_1_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_0 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_1_1_0_1_0]
  rfl
def f2436_state_r4_1_2_1_1_0_1_1 : CutState := ⟨11,[273,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[8226]),(false,[8258]),(false,[140,1036]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r4_1_2_1_1_0_1_1 : frontier 4 3 f2436_state_r4_1_2_1_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_1 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_1_1_0_1_1]
  rfl
def f2436_state_r4_1_2_1_1_0_1_2 : CutState := ⟨11,[529,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140]),(false,[148,2068,4116]),(false,[164,2084]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,10⟩
theorem f2436_children_r4_1_2_1_1_0_1_2 : frontier 4 3 f2436_state_r4_1_2_1_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_2 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_1_1_0_1_2]
  rfl
def f2436_state_r4_1_2_1_1_0_1_3 : CutState := ⟨11,[2065,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,4116]),(false,[2084,4132]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r4_1_2_1_1_0_1_3 : frontier 4 3 f2436_state_r4_1_2_1_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_3 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_1_1_0_1_3]
  rfl
def f2436_state_r4_1_2_1_1_0_1_4 : CutState := ⟨11,[4113,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,2068]),(false,[164,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r4_1_2_1_1_0_1_4 : frontier 4 3 f2436_state_r4_1_2_1_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_4 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_2_1_1_0_1_4]
  rfl
def f2436_state_r4_1_2_1_1_0_1_5 : CutState := ⟨11,[6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_1_1_0_1_5 : frontier 4 1 f2436_state_r4_1_2_1_1_0_1_5 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1_5 : cutEval 4 f2436_state_r4_1_2_1_1_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0_1_5]
  rfl
def f2436_state_r4_1_2_1_1_0_1 : CutState := ⟨12,[6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_1_1_0_1 : frontier 4 1 f2436_state_r4_1_2_1_1_0_1 = [f2436_state_r4_1_2_1_1_0_1_0, f2436_state_r4_1_2_1_1_0_1_1, f2436_state_r4_1_2_1_1_0_1_2, f2436_state_r4_1_2_1_1_0_1_3, f2436_state_r4_1_2_1_1_0_1_4, f2436_state_r4_1_2_1_1_0_1_5] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_1 : cutEval 4 f2436_state_r4_1_2_1_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0_1]
  simp [f2436_done_r4_1_2_1_1_0_1_0, f2436_done_r4_1_2_1_1_0_1_1, f2436_done_r4_1_2_1_1_0_1_2, f2436_done_r4_1_2_1_1_0_1_3, f2436_done_r4_1_2_1_1_0_1_4, f2436_done_r4_1_2_1_1_0_1_5]
def f2436_state_r4_1_2_1_1_0_2 : CutState := ⟨12,[6160,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[8210]),(false,[]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r4_1_2_1_1_0_2 : frontier 4 1 f2436_state_r4_1_2_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_2 : cutEval 4 f2436_state_r4_1_2_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0_2]
  rfl
end ShanDenseSearch
