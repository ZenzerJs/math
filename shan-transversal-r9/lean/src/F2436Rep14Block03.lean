import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block01
import F2436Rep14Block02
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_0_0 : CutState := ⟨14,[4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_0_0 : frontier 4 1 f2436_state_r14_0_2_0_0 = [f2436_state_r14_0_2_0_0_0, f2436_state_r14_0_2_0_0_1, f2436_state_r14_0_2_0_0_2, f2436_state_r14_0_2_0_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_0 : cutEval 4 f2436_state_r14_0_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0]
  simp [f2436_done_r14_0_2_0_0_0, f2436_done_r14_0_2_0_0_1, f2436_done_r14_0_2_0_0_2, f2436_done_r14_0_2_0_0_3]
def f2436_state_r14_0_2_0_1_0 : CutState := ⟨13,[8706,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_1_0 : frontier 4 5 f2436_state_r14_0_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_0 : cutEval 4 f2436_state_r14_0_2_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_0_1_0]
  rfl
def f2436_state_r14_0_2_0_1_1_0 : CutState := ⟨12,[10242,8720,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[276,2068]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_0_1_1_0 : frontier 4 4 f2436_state_r14_0_2_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_1_0 : cutEval 4 f2436_state_r14_0_2_0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_1_1_0]
  rfl
def f2436_state_r14_0_2_0_1_1_1 : CutState := ⟨12,[10244,8720,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[]),(false,[]),(false,[140,1036]),(false,[148,276,1044]),(false,[1060]),(false,[196]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_0_1_1_1 : frontier 4 1 f2436_state_r14_0_2_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_1_1 : cutEval 4 f2436_state_r14_0_2_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_1_1]
  rfl
def f2436_state_r14_0_2_0_1_1_2 : CutState := ⟨12,[10272,8720,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[276,2068]),(false,[1060]),(false,[196]),(false,[336,2128]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_0_1_1_2 : frontier 4 4 f2436_state_r14_0_2_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_1_2 : cutEval 4 f2436_state_r14_0_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_1_1_2]
  rfl
def f2436_state_r14_0_2_0_1_1_3 : CutState := ⟨12,[8720,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_1_1_3 : frontier 4 1 f2436_state_r14_0_2_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_1_3 : cutEval 4 f2436_state_r14_0_2_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_1_3]
  rfl
def f2436_state_r14_0_2_0_1_1 : CutState := ⟨13,[8720,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_1_1 : frontier 4 1 f2436_state_r14_0_2_0_1_1 = [f2436_state_r14_0_2_0_1_1_0, f2436_state_r14_0_2_0_1_1_1, f2436_state_r14_0_2_0_1_1_2, f2436_state_r14_0_2_0_1_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_1 : cutEval 4 f2436_state_r14_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_1]
  simp [f2436_done_r14_0_2_0_1_1_0, f2436_done_r14_0_2_0_1_1_1, f2436_done_r14_0_2_0_1_1_2, f2436_done_r14_0_2_0_1_1_3]
def f2436_state_r14_0_2_0_1_2_0 : CutState := ⟨12,[10242,8736,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[292,2084]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_1_2_0 : frontier 4 4 f2436_state_r14_0_2_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_2_0 : cutEval 4 f2436_state_r14_0_2_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_1_2_0]
  rfl
end ShanDenseSearch
