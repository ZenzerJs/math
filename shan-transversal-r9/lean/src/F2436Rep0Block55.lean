import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block54
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_0_1_1_0_2 : CutState := ⟨12,[6145,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,545,1057]),(false,[138,522,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_1_0_1_1_0_2 : frontier 4 1 f2436_state_r0_1_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_0_2 : cutEval 4 f2436_state_r0_1_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_1_1_0_2]
  rfl
def f2436_state_r0_1_0_1_1_0 : CutState := ⟨13,[6145,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041]),(false,[161,545,1057]),(false,[138,522,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_1_0_1_1_0 : frontier 4 1 f2436_state_r0_1_0_1_1_0 = [f2436_state_r0_1_0_1_1_0_0, f2436_state_r0_1_0_1_1_0_1, f2436_state_r0_1_0_1_1_0_2] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_0 : cutEval 4 f2436_state_r0_1_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_1_1_0]
  simp [f2436_done_r0_1_0_1_1_0_0, f2436_done_r0_1_0_1_1_0_1, f2436_done_r0_1_0_1_1_0_2]
def f2436_state_r0_1_0_1_1_1 : CutState := ⟨13,[6148,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,268]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_1_0_1_1_1 : frontier 4 2 f2436_state_r0_1_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_1 : cutEval 4 f2436_state_r0_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_0_1_1_1]
  rfl
def f2436_state_r0_1_0_1_1_2_0 : CutState := ⟨12,[10256,6152,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268]),(false,[148,276,4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[])],0,11⟩
theorem f2436_children_r0_1_0_1_1_2_0 : frontier 4 4 f2436_state_r0_1_0_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_2_0 : cutEval 4 f2436_state_r0_1_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_0_1_1_2_0]
  rfl
def f2436_state_r0_1_0_1_1_2_1 : CutState := ⟨12,[10272,6152,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,545,1057,4129]),(false,[138,522]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268]),(false,[276,2068]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_1_0_1_1_2_1 : frontier 4 4 f2436_state_r0_1_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_2_1 : cutEval 4 f2436_state_r0_1_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_0_1_1_2_1]
  rfl
def f2436_state_r0_1_0_1_1_2_2 : CutState := ⟨12,[6152,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[208,336]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_1_0_1_1_2_2 : frontier 4 1 f2436_state_r0_1_0_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_2_2 : cutEval 4 f2436_state_r0_1_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_1_1_2_2]
  rfl
def f2436_state_r0_1_0_1_1_2 : CutState := ⟨13,[6152,9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[208,336]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_1_0_1_1_2 : frontier 4 1 f2436_state_r0_1_0_1_1_2 = [f2436_state_r0_1_0_1_1_2_0, f2436_state_r0_1_0_1_1_2_1, f2436_state_r0_1_0_1_1_2_2] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_2 : cutEval 4 f2436_state_r0_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_1_1_2]
  simp [f2436_done_r0_1_0_1_1_2_0, f2436_done_r0_1_0_1_1_2_1, f2436_done_r0_1_0_1_1_2_2]
def f2436_state_r0_1_0_1_1_3 : CutState := ⟨13,[9224,8708,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_1_1_3 : frontier 4 1 f2436_state_r0_1_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r0_1_0_1_1_3 : cutEval 4 f2436_state_r0_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_1_1_3]
  rfl
end ShanDenseSearch
