import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_3_2_0_0_3 : CutState := ⟨11,[4113,10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_2_0_0_3 : frontier 4 3 f2436_state_r3_0_2_3_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0_3 : cutEval 4 f2436_state_r3_0_2_3_2_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_2_0_0_3]
  rfl
def f2436_state_r3_0_2_3_2_0_0_4 : CutState := ⟨11,[10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_3_2_0_0_4 : frontier 4 1 f2436_state_r3_0_2_3_2_0_0_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0_4 : cutEval 4 f2436_state_r3_0_2_3_2_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_2_0_0_4]
  rfl
def f2436_state_r3_0_2_3_2_0_0 : CutState := ⟨12,[10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_3_2_0_0 : frontier 4 1 f2436_state_r3_0_2_3_2_0_0 = [f2436_state_r3_0_2_3_2_0_0_0, f2436_state_r3_0_2_3_2_0_0_1, f2436_state_r3_0_2_3_2_0_0_2, f2436_state_r3_0_2_3_2_0_0_3, f2436_state_r3_0_2_3_2_0_0_4] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0 : cutEval 4 f2436_state_r3_0_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_2_0_0]
  simp [f2436_done_r3_0_2_3_2_0_0_0, f2436_done_r3_0_2_3_2_0_0_1, f2436_done_r3_0_2_3_2_0_0_2, f2436_done_r3_0_2_3_2_0_0_3, f2436_done_r3_0_2_3_2_0_0_4]
def f2436_state_r3_0_2_3_2_0_1 : CutState := ⟨12,[10272,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[546,1058]),(false,[8258]),(false,[140,1036,2060]),(false,[276,2068]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r3_0_2_3_2_0_1 : frontier 4 4 f2436_state_r3_0_2_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_1 : cutEval 4 f2436_state_r3_0_2_3_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_3_2_0_1]
  rfl
def f2436_state_r3_0_2_3_2_0_2 : CutState := ⟨12,[6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_2_0_2 : frontier 4 1 f2436_state_r3_0_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_2 : cutEval 4 f2436_state_r3_0_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_2_0_2]
  rfl
def f2436_state_r3_0_2_3_2_0 : CutState := ⟨13,[6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_2_0 : frontier 4 1 f2436_state_r3_0_2_3_2_0 = [f2436_state_r3_0_2_3_2_0_0, f2436_state_r3_0_2_3_2_0_1, f2436_state_r3_0_2_3_2_0_2] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0 : cutEval 4 f2436_state_r3_0_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_2_0]
  simp [f2436_done_r3_0_2_3_2_0_0, f2436_done_r3_0_2_3_2_0_1, f2436_done_r3_0_2_3_2_0_2]
def f2436_state_r3_0_2_3_2_1 : CutState := ⟨13,[6148,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[196,324]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_2_1 : frontier 4 3 f2436_state_r3_0_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_1 : cutEval 4 f2436_state_r3_0_2_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_2_1]
  rfl
def f2436_state_r3_0_2_3_2_2 : CutState := ⟨13,[6160,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_3_2_2 : frontier 4 2 f2436_state_r3_0_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_2 : cutEval 4 f2436_state_r3_0_2_3_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_2_2]
  rfl
end ShanDenseSearch
