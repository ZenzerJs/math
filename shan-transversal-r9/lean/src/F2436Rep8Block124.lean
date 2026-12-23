import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block123
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_2_3_2_0_2 : CutState := ⟨12,[9217,8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[324]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_2_3_2_0_2 : frontier 4 1 f2436_state_r8_1_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_0_2 : cutEval 4 f2436_state_r8_1_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2_0_2]
  rfl
def f2436_state_r8_1_2_3_2_0 : CutState := ⟨13,[9217,8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,2065]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[324]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_2_3_2_0 : frontier 4 1 f2436_state_r8_1_2_3_2_0 = [f2436_state_r8_1_2_3_2_0_0, f2436_state_r8_1_2_3_2_0_1, f2436_state_r8_1_2_3_2_0_2] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_0 : cutEval 4 f2436_state_r8_1_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2_0]
  simp [f2436_done_r8_1_2_3_2_0_0, f2436_done_r8_1_2_3_2_0_1, f2436_done_r8_1_2_3_2_0_2]
def f2436_state_r8_1_2_3_2_1 : CutState := ⟨13,[9218,8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_2_3_2_1 : frontier 4 1 f2436_state_r8_1_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_1 : cutEval 4 f2436_state_r8_1_2_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2_1]
  rfl
def f2436_state_r8_1_2_3_2_2 : CutState := ⟨13,[9224,8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,268,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[324,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_3_2_2 : frontier 4 5 f2436_state_r8_1_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_2 : cutEval 4 f2436_state_r8_1_2_3_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_2_3_2_2]
  rfl
def f2436_state_r8_1_2_3_2_3 : CutState := ⟨13,[9232,8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_3_2_3 : frontier 4 1 f2436_state_r8_1_2_3_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_3 : cutEval 4 f2436_state_r8_1_2_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2_3]
  rfl
def f2436_state_r8_1_2_3_2_4 : CutState := ⟨13,[8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_2_3_2_4 : frontier 4 1 f2436_state_r8_1_2_3_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_2_4 : cutEval 4 f2436_state_r8_1_2_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2_4]
  rfl
def f2436_state_r8_1_2_3_2 : CutState := ⟨14,[8708,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_2_3_2 : frontier 4 1 f2436_state_r8_1_2_3_2 = [f2436_state_r8_1_2_3_2_0, f2436_state_r8_1_2_3_2_1, f2436_state_r8_1_2_3_2_2, f2436_state_r8_1_2_3_2_3, f2436_state_r8_1_2_3_2_4] := by decide +kernel
theorem f2436_done_r8_1_2_3_2 : cutEval 4 f2436_state_r8_1_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_2]
  simp [f2436_done_r8_1_2_3_2_0, f2436_done_r8_1_2_3_2_1, f2436_done_r8_1_2_3_2_2, f2436_done_r8_1_2_3_2_3, f2436_done_r8_1_2_3_2_4]
def f2436_state_r8_1_2_3_3 : CutState := ⟨14,[8736,4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_1_2_3_3 : frontier 4 3 f2436_state_r8_1_2_3_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_3 : cutEval 4 f2436_state_r8_1_2_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_2_3_3]
  rfl
end ShanDenseSearch
