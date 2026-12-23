import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_3_0 : CutState := ⟨14,[8705,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_0_2_3_0 : frontier 4 1 f2436_state_r3_0_2_3_0 = [f2436_state_r3_0_2_3_0_0, f2436_state_r3_0_2_3_0_1, f2436_state_r3_0_2_3_0_2, f2436_state_r3_0_2_3_0_3, f2436_state_r3_0_2_3_0_4] := by decide +kernel
theorem f2436_done_r3_0_2_3_0 : cutEval 4 f2436_state_r3_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_0]
  simp [f2436_done_r3_0_2_3_0_0, f2436_done_r3_0_2_3_0_1, f2436_done_r3_0_2_3_0_2, f2436_done_r3_0_2_3_0_3, f2436_done_r3_0_2_3_0_4]
def f2436_state_r3_0_2_3_1_0 : CutState := ⟨13,[6146,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[194,322]),(false,[140,1036,2060]),(false,[532]),(false,[548]),(false,[]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_1_0 : frontier 4 3 f2436_state_r3_0_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_0 : cutEval 4 f2436_state_r3_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_1_0]
  rfl
def f2436_state_r3_0_2_3_1_1_0_0 : CutState := ⟨11,[145,10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,1034,2058]),(false,[274,4114]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_0_0 : frontier 4 2 f2436_state_r3_0_2_3_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0_0 : cutEval 4 f2436_state_r3_0_2_3_1_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_1_1_0_0]
  rfl
def f2436_state_r3_0_2_3_1_1_0_1 : CutState := ⟨11,[529,10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,4114]),(false,[290,2082]),(false,[322,2114]),(false,[140,1036]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_0_1 : frontier 4 4 f2436_state_r3_0_2_3_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0_1 : cutEval 4 f2436_state_r3_0_2_3_1_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_3_1_1_0_1]
  rfl
def f2436_state_r3_0_2_3_1_1_0_2 : CutState := ⟨11,[1041,10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,1034,2058]),(false,[146,274,4114]),(false,[290,2082]),(false,[322,2114,4162]),(false,[140,1036]),(false,[532]),(false,[8228]),(false,[8260]),(false,[208]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_0_2 : frontier 4 2 f2436_state_r3_0_2_3_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0_2 : cutEval 4 f2436_state_r3_0_2_3_1_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_3_1_1_0_2]
  rfl
def f2436_state_r3_0_2_3_1_1_0_3 : CutState := ⟨11,[4113,10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,1034,2058]),(false,[146,274]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_0_3 : frontier 4 4 f2436_state_r3_0_2_3_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0_3 : cutEval 4 f2436_state_r3_0_2_3_1_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_3_1_1_0_3]
  rfl
def f2436_state_r3_0_2_3_1_1_0_4 : CutState := ⟨11,[10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,4114]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_3_1_1_0_4 : frontier 4 1 f2436_state_r3_0_2_3_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0_4 : cutEval 4 f2436_state_r3_0_2_3_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_0_4]
  rfl
def f2436_state_r3_0_2_3_1_1_0 : CutState := ⟨12,[10256,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,4114]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_3_1_1_0 : frontier 4 1 f2436_state_r3_0_2_3_1_1_0 = [f2436_state_r3_0_2_3_1_1_0_0, f2436_state_r3_0_2_3_1_1_0_1, f2436_state_r3_0_2_3_1_1_0_2, f2436_state_r3_0_2_3_1_1_0_3, f2436_state_r3_0_2_3_1_1_0_4] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_0 : cutEval 4 f2436_state_r3_0_2_3_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_0]
  simp [f2436_done_r3_0_2_3_1_1_0_0, f2436_done_r3_0_2_3_1_1_0_1, f2436_done_r3_0_2_3_1_1_0_2, f2436_done_r3_0_2_3_1_1_0_3, f2436_done_r3_0_2_3_1_1_0_4]
end ShanDenseSearch
