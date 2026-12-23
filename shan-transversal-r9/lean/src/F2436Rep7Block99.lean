import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block98
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_2_2_0_2 : CutState := ⟨12,[6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[])],0,11⟩
theorem f2436_children_r7_1_3_2_2_0_2 : frontier 4 1 f2436_state_r7_1_3_2_2_0_2 = [f2436_state_r7_1_3_2_2_0_2_0, f2436_state_r7_1_3_2_2_0_2_1, f2436_state_r7_1_3_2_2_0_2_2, f2436_state_r7_1_3_2_2_0_2_3, f2436_state_r7_1_3_2_2_0_2_4] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2 : cutEval 4 f2436_state_r7_1_3_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0_2]
  simp [f2436_done_r7_1_3_2_2_0_2_0, f2436_done_r7_1_3_2_2_0_2_1, f2436_done_r7_1_3_2_2_0_2_2, f2436_done_r7_1_3_2_2_0_2_3, f2436_done_r7_1_3_2_2_0_2_4]
def f2436_state_r7_1_3_2_2_0_3 : CutState := ⟨12,[9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_3_2_2_0_3 : frontier 4 1 f2436_state_r7_1_3_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_3 : cutEval 4 f2436_state_r7_1_3_2_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0_3]
  rfl
def f2436_state_r7_1_3_2_2_0 : CutState := ⟨13,[9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(false,[145,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_3_2_2_0 : frontier 4 1 f2436_state_r7_1_3_2_2_0 = [f2436_state_r7_1_3_2_2_0_0, f2436_state_r7_1_3_2_2_0_1, f2436_state_r7_1_3_2_2_0_2, f2436_state_r7_1_3_2_2_0_3] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0 : cutEval 4 f2436_state_r7_1_3_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0]
  simp [f2436_done_r7_1_3_2_2_0_0, f2436_done_r7_1_3_2_2_0_1, f2436_done_r7_1_3_2_2_0_2, f2436_done_r7_1_3_2_2_0_3]
def f2436_state_r7_1_3_2_2_1 : CutState := ⟨13,[9218,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,4108]),(false,[148]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_3_2_2_1 : frontier 4 1 f2436_state_r7_1_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_1 : cutEval 4 f2436_state_r7_1_3_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_1]
  rfl
def f2436_state_r7_1_3_2_2_2 : CutState := ⟨13,[9224,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_1_3_2_2_2 : frontier 4 6 f2436_state_r7_1_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_2 : cutEval 4 f2436_state_r7_1_3_2_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_1_3_2_2_2]
  rfl
def f2436_state_r7_1_3_2_2_3 : CutState := ⟨13,[9248,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_3_2_2_3 : frontier 4 1 f2436_state_r7_1_3_2_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_3 : cutEval 4 f2436_state_r7_1_3_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_3]
  rfl
def f2436_state_r7_1_3_2_2_4 : CutState := ⟨13,[8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_1_3_2_2_4 : frontier 4 1 f2436_state_r7_1_3_2_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_4 : cutEval 4 f2436_state_r7_1_3_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_4]
  rfl
def f2436_state_r7_1_3_2_2 : CutState := ⟨14,[8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_1_3_2_2 : frontier 4 1 f2436_state_r7_1_3_2_2 = [f2436_state_r7_1_3_2_2_0, f2436_state_r7_1_3_2_2_1, f2436_state_r7_1_3_2_2_2, f2436_state_r7_1_3_2_2_3, f2436_state_r7_1_3_2_2_4] := by decide +kernel
theorem f2436_done_r7_1_3_2_2 : cutEval 4 f2436_state_r7_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2]
  simp [f2436_done_r7_1_3_2_2_0, f2436_done_r7_1_3_2_2_1, f2436_done_r7_1_3_2_2_2, f2436_done_r7_1_3_2_2_3, f2436_done_r7_1_3_2_2_4]
end ShanDenseSearch
