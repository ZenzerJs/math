import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_0_2_1_1_1_0 : CutState := ⟨11,[145,10272,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[1090]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[4132]),(false,[196,324,2116]),(false,[2128]),(false,[608])],0,10⟩
theorem f2436_children_r10_1_0_2_1_1_1_0 : frontier 4 4 f2436_state_r10_1_0_2_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_1_0 : cutEval 4 f2436_state_r10_1_0_2_1_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_0_2_1_1_1_0]
  rfl
def f2436_state_r10_1_0_2_1_1_1_1 : CutState := ⟨11,[1041,10272,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034,8202]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276,2068]),(false,[4132]),(false,[196,2116]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r10_1_0_2_1_1_1_1 : frontier 4 3 f2436_state_r10_1_0_2_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_1_1 : cutEval 4 f2436_state_r10_1_0_2_1_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_0_2_1_1_1_1]
  rfl
def f2436_state_r10_1_0_2_1_1_1_2 : CutState := ⟨11,[2065,10272,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276]),(false,[4132]),(false,[196,324,2116]),(false,[]),(false,[608,4192])],0,10⟩
theorem f2436_children_r10_1_0_2_1_1_1_2 : frontier 4 3 f2436_state_r10_1_0_2_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_1_2 : cutEval 4 f2436_state_r10_1_0_2_1_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_0_2_1_1_1_2]
  rfl
def f2436_state_r10_1_0_2_1_1_1_3 : CutState := ⟨11,[10272,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,4192])],0,11⟩
theorem f2436_children_r10_1_0_2_1_1_1_3 : frontier 4 4 f2436_state_r10_1_0_2_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_1_3 : cutEval 4 f2436_state_r10_1_0_2_1_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_0_2_1_1_1_3]
  rfl
def f2436_state_r10_1_0_2_1_1_1 : CutState := ⟨12,[10272,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,545,1057,4129]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,4192])],0,11⟩
theorem f2436_children_r10_1_0_2_1_1_1 : frontier 4 1 f2436_state_r10_1_0_2_1_1_1 = [f2436_state_r10_1_0_2_1_1_1_0, f2436_state_r10_1_0_2_1_1_1_1, f2436_state_r10_1_0_2_1_1_1_2, f2436_state_r10_1_0_2_1_1_1_3] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_1 : cutEval 4 f2436_state_r10_1_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_2_1_1_1]
  simp [f2436_done_r10_1_0_2_1_1_1_0, f2436_done_r10_1_0_2_1_1_1_1, f2436_done_r10_1_0_2_1_1_1_2, f2436_done_r10_1_0_2_1_1_1_3]
def f2436_state_r10_1_0_2_1_1_2 : CutState := ⟨12,[8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_2_1_1_2 : frontier 4 1 f2436_state_r10_1_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1_2 : cutEval 4 f2436_state_r10_1_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_2_1_1_2]
  rfl
def f2436_state_r10_1_0_2_1_1 : CutState := ⟨13,[8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_2_1_1 : frontier 4 1 f2436_state_r10_1_0_2_1_1 = [f2436_state_r10_1_0_2_1_1_0, f2436_state_r10_1_0_2_1_1_1, f2436_state_r10_1_0_2_1_1_2] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_1 : cutEval 4 f2436_state_r10_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_2_1_1]
  simp [f2436_done_r10_1_0_2_1_1_0, f2436_done_r10_1_0_2_1_1_1, f2436_done_r10_1_0_2_1_1_2]
def f2436_state_r10_1_0_2_1_2 : CutState := ⟨13,[8736,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,2065]),(false,[161,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_2_1_2 : frontier 4 2 f2436_state_r10_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_2_1_2 : cutEval 4 f2436_state_r10_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_0_2_1_2]
  rfl
end ShanDenseSearch
