import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block142
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_4_3_0_3 : CutState := ⟨13,[9232,8705,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,273,2065,4113]),(false,[289,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[292,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r8_1_4_3_0_3 : frontier 4 4 f2436_state_r8_1_4_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_0_3 : cutEval 4 f2436_state_r8_1_4_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_3_0_3]
  rfl
def f2436_state_r8_1_4_3_0_4 : CutState := ⟨13,[9248,8705,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[273,1041,2065,4113]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530]),(false,[162,4130]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,4132]),(false,[8260]),(false,[592]),(false,[224,4192])],1,11⟩
theorem f2436_children_r8_1_4_3_0_4 : frontier 4 2 f2436_state_r8_1_4_3_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_0_4 : cutEval 4 f2436_state_r8_1_4_3_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_4_3_0_4]
  rfl
def f2436_state_r8_1_4_3_0_5 : CutState := ⟨13,[8705,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_1_4_3_0_5 : frontier 4 1 f2436_state_r8_1_4_3_0_5 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_0_5 : cutEval 4 f2436_state_r8_1_4_3_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_0_5]
  rfl
def f2436_state_r8_1_4_3_0 : CutState := ⟨14,[8705,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_1_4_3_0 : frontier 4 1 f2436_state_r8_1_4_3_0 = [f2436_state_r8_1_4_3_0_0, f2436_state_r8_1_4_3_0_1, f2436_state_r8_1_4_3_0_2, f2436_state_r8_1_4_3_0_3, f2436_state_r8_1_4_3_0_4, f2436_state_r8_1_4_3_0_5] := by decide +kernel
theorem f2436_done_r8_1_4_3_0 : cutEval 4 f2436_state_r8_1_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_0]
  simp [f2436_done_r8_1_4_3_0_0, f2436_done_r8_1_4_3_0_1, f2436_done_r8_1_4_3_0_2, f2436_done_r8_1_4_3_0_3, f2436_done_r8_1_4_3_0_4, f2436_done_r8_1_4_3_0_5]
def f2436_state_r8_1_4_3_1 : CutState := ⟨14,[8706,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_1_4_3_1 : frontier 4 3 f2436_state_r8_1_4_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_1 : cutEval 4 f2436_state_r8_1_4_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_4_3_1]
  rfl
def f2436_state_r8_1_4_3_2_0 : CutState := ⟨13,[9217,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[292,4132]),(false,[324]),(false,[592,2128,4176]),(false,[1120,4192])],1,11⟩
theorem f2436_children_r8_1_4_3_2_0 : frontier 4 5 f2436_state_r8_1_4_3_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_0 : cutEval 4 f2436_state_r8_1_4_3_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_4_3_2_0]
  rfl
def f2436_state_r8_1_4_3_2_1 : CutState := ⟨13,[9218,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r8_1_4_3_2_1 : frontier 4 1 f2436_state_r8_1_4_3_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_1 : cutEval 4 f2436_state_r8_1_4_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_1]
  rfl
def f2436_state_r8_1_4_3_2_2_0 : CutState := ⟨12,[10241,9224,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,1057,4129]),(false,[138]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[324,2116]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r8_1_4_3_2_2_0 : frontier 4 4 f2436_state_r8_1_4_3_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_2_0 : cutEval 4 f2436_state_r8_1_4_3_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_3_2_2_0]
  rfl
end ShanDenseSearch
