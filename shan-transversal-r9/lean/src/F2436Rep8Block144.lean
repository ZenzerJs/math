import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block143
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_4_3_2_2_1 : CutState := ⟨12,[10256,9224,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r8_1_4_3_2_2_1 : frontier 4 3 f2436_state_r8_1_4_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_2_1 : cutEval 4 f2436_state_r8_1_4_3_2_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_4_3_2_2_1]
  rfl
def f2436_state_r8_1_4_3_2_2_2 : CutState := ⟨12,[9224,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r8_1_4_3_2_2_2 : frontier 4 1 f2436_state_r8_1_4_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_2_2 : cutEval 4 f2436_state_r8_1_4_3_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_2_2]
  rfl
def f2436_state_r8_1_4_3_2_2 : CutState := ⟨13,[9224,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r8_1_4_3_2_2 : frontier 4 1 f2436_state_r8_1_4_3_2_2 = [f2436_state_r8_1_4_3_2_2_0, f2436_state_r8_1_4_3_2_2_1, f2436_state_r8_1_4_3_2_2_2] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_2 : cutEval 4 f2436_state_r8_1_4_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_2]
  simp [f2436_done_r8_1_4_3_2_2_0, f2436_done_r8_1_4_3_2_2_1, f2436_done_r8_1_4_3_2_2_2]
def f2436_state_r8_1_4_3_2_3_0 : CutState := ⟨12,[10241,9232,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,4113]),(false,[289,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[292]),(false,[324,2116]),(false,[592,2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r8_1_4_3_2_3_0 : frontier 4 4 f2436_state_r8_1_4_3_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_3_0 : cutEval 4 f2436_state_r8_1_4_3_2_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_3_2_3_0]
  rfl
def f2436_state_r8_1_4_3_2_3_1 : CutState := ⟨12,[10248,9232,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[289,1057,4129,8225]),(false,[138,1034]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[2068,4116]),(false,[292]),(false,[324,2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r8_1_4_3_2_3_1 : frontier 4 4 f2436_state_r8_1_4_3_2_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_3_1 : cutEval 4 f2436_state_r8_1_4_3_2_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_3_2_3_1]
  rfl
def f2436_state_r8_1_4_3_2_3_2 : CutState := ⟨12,[9232,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[292]),(false,[324,2116,4164]),(false,[592,2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r8_1_4_3_2_3_2 : frontier 4 1 f2436_state_r8_1_4_3_2_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_3_2 : cutEval 4 f2436_state_r8_1_4_3_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_3_2]
  rfl
def f2436_state_r8_1_4_3_2_3 : CutState := ⟨13,[9232,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,529,2065,4113]),(false,[289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[292]),(false,[324,2116,4164]),(false,[592,2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r8_1_4_3_2_3 : frontier 4 1 f2436_state_r8_1_4_3_2_3 = [f2436_state_r8_1_4_3_2_3_0, f2436_state_r8_1_4_3_2_3_1, f2436_state_r8_1_4_3_2_3_2] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_3 : cutEval 4 f2436_state_r8_1_4_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_3]
  simp [f2436_done_r8_1_4_3_2_3_0, f2436_done_r8_1_4_3_2_3_1, f2436_done_r8_1_4_3_2_3_2]
def f2436_state_r8_1_4_3_2_4 : CutState := ⟨13,[9248,8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[273,529,1041,2065,4113,8209]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[]),(false,[164,292,4132]),(false,[324,2116,4164]),(false,[592]),(false,[224,4192])],1,11⟩
theorem f2436_children_r8_1_4_3_2_4 : frontier 4 1 f2436_state_r8_1_4_3_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_4 : cutEval 4 f2436_state_r8_1_4_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_4]
  rfl
end ShanDenseSearch
