import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block11
import F2436Rep14Block13
import F2436Rep14Block14
import F2436Rep14Block15
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_1 : CutState := ⟨14,[4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_1_1 : frontier 4 1 f2436_state_r14_0_2_1_1 = [f2436_state_r14_0_2_1_1_0, f2436_state_r14_0_2_1_1_1, f2436_state_r14_0_2_1_1_2, f2436_state_r14_0_2_1_1_3, f2436_state_r14_0_2_1_1_4] := by decide +kernel
theorem f2436_done_r14_0_2_1_1 : cutEval 4 f2436_state_r14_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1]
  simp [f2436_done_r14_0_2_1_1_0, f2436_done_r14_0_2_1_1_1, f2436_done_r14_0_2_1_1_2, f2436_done_r14_0_2_1_1_3, f2436_done_r14_0_2_1_1_4]
def f2436_state_r14_0_2_1_2_0_0_0 : CutState := ⟨11,[145,10242,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138,4106]),(false,[530,1042,4114]),(false,[162,546,4130]),(false,[]),(false,[140,2060]),(false,[276,2068,8212]),(false,[2084,8228]),(false,[8260]),(false,[1104,8272]),(false,[224,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_0_0_0 : frontier 4 4 f2436_state_r14_0_2_1_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_0_0 : cutEval 4 f2436_state_r14_0_2_1_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_2_0_0_0]
  rfl
def f2436_state_r14_0_2_1_2_0_0_1 : CutState := ⟨11,[1041,10242,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,4106]),(false,[146,530,4114]),(false,[546,1058,4130]),(false,[]),(false,[140,2060]),(false,[276,2068,8212]),(false,[292,2084,8228]),(false,[8260]),(false,[208,8272]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_0_0_1 : frontier 4 3 f2436_state_r14_0_2_1_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_0_1 : cutEval 4 f2436_state_r14_0_2_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_2_0_0_1]
  rfl
def f2436_state_r14_0_2_1_2_0_0_2 : CutState := ⟨11,[4113,10242,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,4106]),(false,[146,530,1042]),(false,[162,1058,4130]),(false,[]),(false,[140,2060]),(false,[276,2068,8212]),(false,[2084,8228]),(false,[8260]),(false,[208,1104,8272]),(false,[8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_0_0_2 : frontier 4 4 f2436_state_r14_0_2_1_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_0_2 : cutEval 4 f2436_state_r14_0_2_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_2_0_0_2]
  rfl
def f2436_state_r14_0_2_1_2_0_0_3 : CutState := ⟨11,[10242,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[]),(false,[140,2060]),(false,[276,2068,8212]),(false,[292,2084,8228]),(false,[8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_0_0_3 : frontier 4 1 f2436_state_r14_0_2_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_0_3 : cutEval 4 f2436_state_r14_0_2_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_0_0_3]
  rfl
def f2436_state_r14_0_2_1_2_0_0 : CutState := ⟨12,[10242,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[]),(false,[140,2060]),(false,[276,2068,8212]),(false,[292,2084,8228]),(false,[8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_0_0 : frontier 4 1 f2436_state_r14_0_2_1_2_0_0 = [f2436_state_r14_0_2_1_2_0_0_0, f2436_state_r14_0_2_1_2_0_0_1, f2436_state_r14_0_2_1_2_0_0_2, f2436_state_r14_0_2_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_0 : cutEval 4 f2436_state_r14_0_2_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_0_0]
  simp [f2436_done_r14_0_2_1_2_0_0_0, f2436_done_r14_0_2_1_2_0_0_1, f2436_done_r14_0_2_1_2_0_0_2, f2436_done_r14_0_2_1_2_0_0_3]
def f2436_state_r14_0_2_1_2_0_1 : CutState := ⟨12,[10244,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,2058,4106]),(false,[2066]),(false,[2082]),(false,[]),(false,[140]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_0_1 : frontier 4 1 f2436_state_r14_0_2_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_1 : cutEval 4 f2436_state_r14_0_2_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_0_1]
  rfl
def f2436_state_r14_0_2_1_2_0_2 : CutState := ⟨12,[10256,8705,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,2058,4106]),(false,[146,530,1042,4114]),(false,[2082]),(false,[]),(false,[140,2060]),(false,[148,276,1044]),(false,[292,2084,8228]),(false,[8260]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_0_2 : frontier 4 5 f2436_state_r14_0_2_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_0_2 : cutEval 4 f2436_state_r14_0_2_1_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_1_2_0_2]
  rfl
end ShanDenseSearch
