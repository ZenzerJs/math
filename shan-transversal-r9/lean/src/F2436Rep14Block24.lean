import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block22
import F2436Rep14Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_2_1 : CutState := ⟨14,[4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_2_1 : frontier 4 1 f2436_state_r14_0_2_2_1 = [f2436_state_r14_0_2_2_1_0, f2436_state_r14_0_2_2_1_1, f2436_state_r14_0_2_2_1_2, f2436_state_r14_0_2_2_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_2_1 : cutEval 4 f2436_state_r14_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1]
  simp [f2436_done_r14_0_2_2_1_0, f2436_done_r14_0_2_2_1_1, f2436_done_r14_0_2_2_1_2, f2436_done_r14_0_2_2_1_3]
def f2436_state_r14_0_2_2_2_0 : CutState := ⟨13,[8705,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,546,1058,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,1060,8228]),(false,[8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_2_2_0 : frontier 4 5 f2436_state_r14_0_2_2_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_0 : cutEval 4 f2436_state_r14_0_2_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_2_2_0]
  rfl
def f2436_state_r14_0_2_2_2_1_0 : CutState := ⟨12,[10244,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[]),(false,[1060]),(false,[]),(false,[208,336,2128,8272]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_2_2_1_0 : frontier 4 1 f2436_state_r14_0_2_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_0 : cutEval 4 f2436_state_r14_0_2_2_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_2_1_0]
  rfl
def f2436_state_r14_0_2_2_2_1_1 : CutState := ⟨12,[10256,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,4114]),(false,[]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_2_2_1_1 : frontier 4 1 f2436_state_r14_0_2_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_1 : cutEval 4 f2436_state_r14_0_2_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_2_1_1]
  rfl
def f2436_state_r14_0_2_2_2_1_2_0 : CutState := ⟨11,[145,10272,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,2058,4106]),(false,[2066]),(false,[162,4130]),(false,[4162]),(false,[140,1036]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128,8272]),(false,[])],0,10⟩
theorem f2436_children_r14_0_2_2_2_1_2_0 : frontier 4 3 f2436_state_r14_0_2_2_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_2_0 : cutEval 4 f2436_state_r14_0_2_2_2_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_2_2_1_2_0]
  rfl
def f2436_state_r14_0_2_2_2_1_2_1 : CutState := ⟨11,[4113,10272,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,2058,4106]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128,8272]),(false,[1120])],0,10⟩
theorem f2436_children_r14_0_2_2_2_1_2_1 : frontier 4 4 f2436_state_r14_0_2_2_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_2_1 : cutEval 4 f2436_state_r14_0_2_2_2_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_2_2_1_2_1]
  rfl
def f2436_state_r14_0_2_2_2_1_2_2 : CutState := ⟨11,[8209,10272,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,2058,4106]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[1060]),(false,[8260]),(false,[2128]),(false,[1120])],0,10⟩
theorem f2436_children_r14_0_2_2_2_1_2_2 : frontier 4 3 f2436_state_r14_0_2_2_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_2_2 : cutEval 4 f2436_state_r14_0_2_2_2_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_2_2_1_2_2]
  rfl
def f2436_state_r14_0_2_2_2_1_2_3 : CutState := ⟨11,[10272,8706,4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,2058,4106]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128,8272]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_2_2_1_2_3 : frontier 4 3 f2436_state_r14_0_2_2_2_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_2_1_2_3 : cutEval 4 f2436_state_r14_0_2_2_2_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_2_2_1_2_3]
  rfl
end ShanDenseSearch
