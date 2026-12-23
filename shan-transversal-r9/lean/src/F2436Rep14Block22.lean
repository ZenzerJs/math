import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block10
import F2436Rep14Block16
import F2436Rep14Block17
import F2436Rep14Block19
import F2436Rep14Block20
import F2436Rep14Block21
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_2 : CutState := ⟨14,[4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_1_2 : frontier 4 1 f2436_state_r14_0_2_1_2 = [f2436_state_r14_0_2_1_2_0, f2436_state_r14_0_2_1_2_1, f2436_state_r14_0_2_1_2_2, f2436_state_r14_0_2_1_2_3, f2436_state_r14_0_2_1_2_4] := by decide +kernel
theorem f2436_done_r14_0_2_1_2 : cutEval 4 f2436_state_r14_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2]
  simp [f2436_done_r14_0_2_1_2_0, f2436_done_r14_0_2_1_2_1, f2436_done_r14_0_2_1_2_2, f2436_done_r14_0_2_1_2_3, f2436_done_r14_0_2_1_2_4]
def f2436_state_r14_0_2_1_3 : CutState := ⟨14,[1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,11⟩
theorem f2436_children_r14_0_2_1_3 : frontier 4 1 f2436_state_r14_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_3 : cutEval 4 f2436_state_r14_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_3]
  rfl
def f2436_state_r14_0_2_1 : CutState := ⟨15,[1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,11⟩
theorem f2436_children_r14_0_2_1 : frontier 4 1 f2436_state_r14_0_2_1 = [f2436_state_r14_0_2_1_0, f2436_state_r14_0_2_1_1, f2436_state_r14_0_2_1_2, f2436_state_r14_0_2_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_1 : cutEval 4 f2436_state_r14_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1]
  simp [f2436_done_r14_0_2_1_0, f2436_done_r14_0_2_1_1, f2436_done_r14_0_2_1_2, f2436_done_r14_0_2_1_3]
def f2436_state_r14_0_2_2_0 : CutState := ⟨14,[4609,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[10242,10244,10256,10272]),(false,[145,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_2_0 : frontier 4 5 f2436_state_r14_0_2_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_0 : cutEval 4 f2436_state_r14_0_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_2_0]
  rfl
def f2436_state_r14_0_2_2_1_0 : CutState := ⟨13,[8705,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[]),(false,[208,336,2128,8272]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_2_1_0 : frontier 4 6 f2436_state_r14_0_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_0 : cutEval 4 f2436_state_r14_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r14_0_2_2_1_0]
  rfl
def f2436_state_r14_0_2_2_1_1_0 : CutState := ⟨12,[10242,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[1058]),(false,[]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[]),(false,[2116]),(false,[208,336,2128,8272]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_2_1_1_0 : frontier 4 1 f2436_state_r14_0_2_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_0 : cutEval 4 f2436_state_r14_0_2_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_1_0]
  rfl
def f2436_state_r14_0_2_2_1_1_1 : CutState := ⟨12,[10256,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[2116,4164]),(false,[208,336]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_2_1_1_1 : frontier 4 1 f2436_state_r14_0_2_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_1 : cutEval 4 f2436_state_r14_0_2_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_1_1]
  rfl
def f2436_state_r14_0_2_2_1_1_2_0 : CutState := ⟨11,[145,10272,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,4132]),(false,[4164]),(false,[336,2128,8272]),(false,[])],0,10⟩
theorem f2436_children_r14_0_2_2_1_1_2_0 : frontier 4 3 f2436_state_r14_0_2_2_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_2_0 : cutEval 4 f2436_state_r14_0_2_2_1_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_2_1_1_2_0]
  rfl
end ShanDenseSearch
