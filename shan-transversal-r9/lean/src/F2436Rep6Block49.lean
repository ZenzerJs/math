import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block48
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_2_2_0_1 : CutState := ⟨13,[6160,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,273,529]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,292,2084,4132]),(false,[324]),(false,[592]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_2_2_0_1 : frontier 4 5 f2436_state_r6_1_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_1 : cutEval 4 f2436_state_r6_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_2_2_0_1]
  rfl
def f2436_state_r6_1_2_2_0_2 : CutState := ⟨13,[6176,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,529,2065,4113]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530]),(false,[546,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_2_2_0_2 : frontier 4 5 f2436_state_r6_1_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_2 : cutEval 4 f2436_state_r6_1_2_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_2_2_0_2]
  rfl
def f2436_state_r6_1_2_2_0_3 : CutState := ⟨13,[9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_2_2_0_3 : frontier 4 1 f2436_state_r6_1_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_3 : cutEval 4 f2436_state_r6_1_2_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_0_3]
  rfl
def f2436_state_r6_1_2_2_0 : CutState := ⟨14,[9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_2_2_0 : frontier 4 1 f2436_state_r6_1_2_2_0 = [f2436_state_r6_1_2_2_0_0, f2436_state_r6_1_2_2_0_1, f2436_state_r6_1_2_2_0_2, f2436_state_r6_1_2_2_0_3] := by decide +kernel
theorem f2436_done_r6_1_2_2_0 : cutEval 4 f2436_state_r6_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_0]
  simp [f2436_done_r6_1_2_2_0_0, f2436_done_r6_1_2_2_0_1, f2436_done_r6_1_2_2_0_2, f2436_done_r6_1_2_2_0_3]
def f2436_state_r6_1_2_2_1 : CutState := ⟨14,[9218,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_2_2_1 : frontier 4 1 f2436_state_r6_1_2_2_1 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_1 : cutEval 4 f2436_state_r6_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_1]
  rfl
def f2436_state_r6_1_2_2_2_0_0 : CutState := ⟨12,[10256,6145,9224,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041]),(false,[161,289,545,1057,8225]),(false,[138,4106]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r6_1_2_2_2_0_0 : frontier 4 5 f2436_state_r6_1_2_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_2_0_0 : cutEval 4 f2436_state_r6_1_2_2_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_2_2_2_0_0]
  rfl
def f2436_state_r6_1_2_2_2_0_1 : CutState := ⟨12,[10272,6145,9224,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,8209]),(false,[161,289,545,1057]),(false,[138,4106]),(false,[8210]),(false,[546,1058]),(false,[578]),(false,[140,268,4108]),(false,[276,2068]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r6_1_2_2_2_0_1 : frontier 4 5 f2436_state_r6_1_2_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_2_0_1 : cutEval 4 f2436_state_r6_1_2_2_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_2_2_2_0_1]
  rfl
def f2436_state_r6_1_2_2_2_0_2 : CutState := ⟨12,[6145,9224,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,8209]),(false,[161,289,545,1057,8225]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_2_2_2_0_2 : frontier 4 1 f2436_state_r6_1_2_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_2_0_2 : cutEval 4 f2436_state_r6_1_2_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_2_0_2]
  rfl
end ShanDenseSearch
