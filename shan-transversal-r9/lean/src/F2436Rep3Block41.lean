import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block39
import F2436Rep3Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_3_1_1 : CutState := ⟨13,[6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_1_1 : frontier 4 1 f2436_state_r3_0_2_3_1_1 = [f2436_state_r3_0_2_3_1_1_0, f2436_state_r3_0_2_3_1_1_1, f2436_state_r3_0_2_3_1_1_2] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1 : cutEval 4 f2436_state_r3_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1]
  simp [f2436_done_r3_0_2_3_1_1_0, f2436_done_r3_0_2_3_1_1_1, f2436_done_r3_0_2_3_1_1_2]
def f2436_state_r3_0_2_3_1_2 : CutState := ⟨13,[6160,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_3_1_2 : frontier 4 2 f2436_state_r3_0_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_2 : cutEval 4 f2436_state_r3_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_1_2]
  rfl
def f2436_state_r3_0_2_3_1_3 : CutState := ⟨13,[6176,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_1_3 : frontier 4 2 f2436_state_r3_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_3 : cutEval 4 f2436_state_r3_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_1_3]
  rfl
def f2436_state_r3_0_2_3_1_4 : CutState := ⟨13,[8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_0_2_3_1_4 : frontier 4 1 f2436_state_r3_0_2_3_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_4 : cutEval 4 f2436_state_r3_0_2_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_4]
  rfl
def f2436_state_r3_0_2_3_1 : CutState := ⟨14,[8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_0_2_3_1 : frontier 4 1 f2436_state_r3_0_2_3_1 = [f2436_state_r3_0_2_3_1_0, f2436_state_r3_0_2_3_1_1, f2436_state_r3_0_2_3_1_2, f2436_state_r3_0_2_3_1_3, f2436_state_r3_0_2_3_1_4] := by decide +kernel
theorem f2436_done_r3_0_2_3_1 : cutEval 4 f2436_state_r3_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1]
  simp [f2436_done_r3_0_2_3_1_0, f2436_done_r3_0_2_3_1_1, f2436_done_r3_0_2_3_1_2, f2436_done_r3_0_2_3_1_3, f2436_done_r3_0_2_3_1_4]
def f2436_state_r3_0_2_3_2_0_0_0 : CutState := ⟨11,[145,10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[276,4116]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_2_0_0_0 : frontier 4 2 f2436_state_r3_0_2_3_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0_0 : cutEval 4 f2436_state_r3_0_2_3_2_0_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_2_0_0_0]
  rfl
def f2436_state_r3_0_2_3_2_0_0_1 : CutState := ⟨11,[529,10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[324,2116]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_2_0_0_1 : frontier 4 3 f2436_state_r3_0_2_3_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0_1 : cutEval 4 f2436_state_r3_0_2_3_2_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_2_0_0_1]
  rfl
def f2436_state_r3_0_2_3_2_0_0_2 : CutState := ⟨11,[1041,10256,6146,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,1034]),(false,[530]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[324,2116,4164]),(false,[208]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_2_0_0_2 : frontier 4 2 f2436_state_r3_0_2_3_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_2_0_0_2 : cutEval 4 f2436_state_r3_0_2_3_2_0_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_2_0_0_2]
  rfl
end ShanDenseSearch
