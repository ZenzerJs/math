import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block121
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_2_2_2_0 : CutState := ⟨13,[9218,8720,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114]),(false,[546]),(false,[194,578,4162]),(false,[140,268,1036,8204]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_2_2_0 : frontier 4 5 f2436_state_r8_1_2_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_2_0 : cutEval 4 f2436_state_r8_1_2_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_2_2_2_0]
  rfl
def f2436_state_r8_1_2_2_2_1 : CutState := ⟨13,[9220,8720,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090]),(false,[140,268]),(false,[276,2068]),(false,[]),(false,[196,324,2116]),(false,[2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_2_2_1 : frontier 4 2 f2436_state_r8_1_2_2_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_2_1 : cutEval 4 f2436_state_r8_1_2_2_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_2_2_2_1]
  rfl
def f2436_state_r8_1_2_2_2_2 : CutState := ⟨13,[9224,8720,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[273,1041,2065,4113]),(false,[289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,268]),(false,[148,276,2068]),(false,[8228]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_2_2_2 : frontier 4 2 f2436_state_r8_1_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_2_2 : cutEval 4 f2436_state_r8_1_2_2_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_2_2_2_2]
  rfl
def f2436_state_r8_1_2_2_2_3 : CutState := ⟨13,[8720,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,268,1036,8204]),(false,[148,276,2068]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r8_1_2_2_2_3 : frontier 4 1 f2436_state_r8_1_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_2_3 : cutEval 4 f2436_state_r8_1_2_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_2_2_3]
  rfl
def f2436_state_r8_1_2_2_2 : CutState := ⟨14,[8720,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,268,1036,8204]),(false,[148,276,2068]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r8_1_2_2_2 : frontier 4 1 f2436_state_r8_1_2_2_2 = [f2436_state_r8_1_2_2_2_0, f2436_state_r8_1_2_2_2_1, f2436_state_r8_1_2_2_2_2, f2436_state_r8_1_2_2_2_3] := by decide +kernel
theorem f2436_done_r8_1_2_2_2 : cutEval 4 f2436_state_r8_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_2_2]
  simp [f2436_done_r8_1_2_2_2_0, f2436_done_r8_1_2_2_2_1, f2436_done_r8_1_2_2_2_2, f2436_done_r8_1_2_2_2_3]
def f2436_state_r8_1_2_2_3 : CutState := ⟨14,[8736,4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,8204]),(false,[8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_1_2_2_3 : frontier 4 6 f2436_state_r8_1_2_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_3 : cutEval 4 f2436_state_r8_1_2_2_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_2_2_3]
  rfl
def f2436_state_r8_1_2_2_4 : CutState := ⟨14,[4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,8204]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_2_2_4 : frontier 4 1 f2436_state_r8_1_2_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_2_2_4 : cutEval 4 f2436_state_r8_1_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_2_4]
  rfl
def f2436_state_r8_1_2_2 : CutState := ⟨15,[4612,2568,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9218,9220,9224]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,8204]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_2_2 : frontier 4 1 f2436_state_r8_1_2_2 = [f2436_state_r8_1_2_2_0, f2436_state_r8_1_2_2_1, f2436_state_r8_1_2_2_2, f2436_state_r8_1_2_2_3, f2436_state_r8_1_2_2_4] := by decide +kernel
theorem f2436_done_r8_1_2_2 : cutEval 4 f2436_state_r8_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_2]
  simp [f2436_done_r8_1_2_2_0, f2436_done_r8_1_2_2_1, f2436_done_r8_1_2_2_2, f2436_done_r8_1_2_2_3, f2436_done_r8_1_2_2_4]
end ShanDenseSearch
