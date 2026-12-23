import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_0_4_1_1_1 : CutState := ⟨12,[10256,8708,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[8226]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[4116]),(false,[292]),(false,[196,324,2116]),(false,[592,4176]),(false,[])],0,11⟩
theorem f2436_children_r10_1_0_4_1_1_1 : frontier 4 4 f2436_state_r10_1_0_4_1_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_1_1_1 : cutEval 4 f2436_state_r10_1_0_4_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_0_4_1_1_1]
  rfl
def f2436_state_r10_1_0_4_1_1_2 : CutState := ⟨12,[8708,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r10_1_0_4_1_1_2 : frontier 4 1 f2436_state_r10_1_0_4_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_1_1_2 : cutEval 4 f2436_state_r10_1_0_4_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_4_1_1_2]
  rfl
def f2436_state_r10_1_0_4_1_1 : CutState := ⟨13,[8708,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r10_1_0_4_1_1 : frontier 4 1 f2436_state_r10_1_0_4_1_1 = [f2436_state_r10_1_0_4_1_1_0, f2436_state_r10_1_0_4_1_1_1, f2436_state_r10_1_0_4_1_1_2] := by decide +kernel
theorem f2436_done_r10_1_0_4_1_1 : cutEval 4 f2436_state_r10_1_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_4_1_1]
  simp [f2436_done_r10_1_0_4_1_1_0, f2436_done_r10_1_0_4_1_1_1, f2436_done_r10_1_0_4_1_1_2]
def f2436_state_r10_1_0_4_1_2 : CutState := ⟨13,[8720,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r10_1_0_4_1_2 : frontier 4 2 f2436_state_r10_1_0_4_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_1_2 : cutEval 4 f2436_state_r10_1_0_4_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_0_4_1_2]
  rfl
def f2436_state_r10_1_0_4_1_3 : CutState := ⟨13,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r10_1_0_4_1_3 : frontier 4 1 f2436_state_r10_1_0_4_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_1_3 : cutEval 4 f2436_state_r10_1_0_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_4_1_3]
  rfl
def f2436_state_r10_1_0_4_1 : CutState := ⟨14,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r10_1_0_4_1 : frontier 4 1 f2436_state_r10_1_0_4_1 = [f2436_state_r10_1_0_4_1_0, f2436_state_r10_1_0_4_1_1, f2436_state_r10_1_0_4_1_2, f2436_state_r10_1_0_4_1_3] := by decide +kernel
theorem f2436_done_r10_1_0_4_1 : cutEval 4 f2436_state_r10_1_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_4_1]
  simp [f2436_done_r10_1_0_4_1_0, f2436_done_r10_1_0_4_1_1, f2436_done_r10_1_0_4_1_2, f2436_done_r10_1_0_4_1_3]
def f2436_state_r10_1_0_4_2 : CutState := ⟨14,[4624,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[4132]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r10_1_0_4_2 : frontier 4 3 f2436_state_r10_1_0_4_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_2 : cutEval 4 f2436_state_r10_1_0_4_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_0_4_2]
  rfl
def f2436_state_r10_1_0_4_3 : CutState := ⟨14,[2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r10_1_0_4_3 : frontier 4 1 f2436_state_r10_1_0_4_3 = [] := by decide +kernel
theorem f2436_done_r10_1_0_4_3 : cutEval 4 f2436_state_r10_1_0_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_4_3]
  rfl
end ShanDenseSearch
