import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block25
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_2_3_0_2 : CutState := ⟨12,[10256,8705,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,4114]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[8228]),(false,[8260]),(false,[208]),(false,[])],0,11⟩
theorem f2436_children_r14_0_2_2_3_0_2 : frontier 4 4 f2436_state_r14_0_2_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_0_2 : cutEval 4 f2436_state_r14_0_2_2_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_2_3_0_2]
  rfl
def f2436_state_r14_0_2_2_3_0_3 : CutState := ⟨12,[10272,8705,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[274,2066,8210]),(false,[162,546,1058,4130]),(false,[8258]),(false,[140,1036,2060]),(false,[276,2068,8212]),(false,[164,548,1060,4132]),(false,[8260]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_2_3_0_3 : frontier 4 4 f2436_state_r14_0_2_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_0_3 : cutEval 4 f2436_state_r14_0_2_2_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_2_3_0_3]
  rfl
def f2436_state_r14_0_2_2_3_0_4 : CutState := ⟨12,[8705,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[8260]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_3_0_4 : frontier 4 1 f2436_state_r14_0_2_2_3_0_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_0_4 : cutEval 4 f2436_state_r14_0_2_2_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_3_0_4]
  rfl
def f2436_state_r14_0_2_2_3_0 : CutState := ⟨13,[8705,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[8260]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_3_0 : frontier 4 1 f2436_state_r14_0_2_2_3_0 = [f2436_state_r14_0_2_2_3_0_0, f2436_state_r14_0_2_2_3_0_1, f2436_state_r14_0_2_2_3_0_2, f2436_state_r14_0_2_2_3_0_3, f2436_state_r14_0_2_2_3_0_4] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_0 : cutEval 4 f2436_state_r14_0_2_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_3_0]
  simp [f2436_done_r14_0_2_2_3_0_0, f2436_done_r14_0_2_2_3_0_1, f2436_done_r14_0_2_2_3_0_2, f2436_done_r14_0_2_2_3_0_3, f2436_done_r14_0_2_2_3_0_4]
def f2436_state_r14_0_2_2_3_1 : CutState := ⟨13,[8706,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114]),(false,[162,1058,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_3_1 : frontier 4 6 f2436_state_r14_0_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_1 : cutEval 4 f2436_state_r14_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r14_0_2_2_3_1]
  rfl
def f2436_state_r14_0_2_2_3_2 : CutState := ⟨13,[8708,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,1060,4132]),(false,[196,324,2116,4164]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_3_2 : frontier 4 5 f2436_state_r14_0_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_2 : cutEval 4 f2436_state_r14_0_2_2_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_2_3_2]
  rfl
def f2436_state_r14_0_2_2_3_3 : CutState := ⟨13,[8736,4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[162,1058,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[8212]),(false,[164,1060,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_3_3 : frontier 4 2 f2436_state_r14_0_2_2_3_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_3 : cutEval 4 f2436_state_r14_0_2_2_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_0_2_2_3_3]
  rfl
def f2436_state_r14_0_2_2_3_4 : CutState := ⟨13,[4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208]),(false,[1120])],2,11⟩
theorem f2436_children_r14_0_2_2_3_4 : frontier 4 1 f2436_state_r14_0_2_2_3_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_3_4 : cutEval 4 f2436_state_r14_0_2_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_3_4]
  rfl
end ShanDenseSearch
