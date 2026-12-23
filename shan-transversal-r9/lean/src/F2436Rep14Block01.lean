import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block00
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_1_2 : CutState := ⟨15,[1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8736]),(true,[10242,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r14_0_1_2 : frontier 4 6 f2436_state_r14_0_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_1_2 : cutEval 4 f2436_state_r14_0_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r14_0_1_2]
  rfl
def f2436_state_r14_0_1_3 : CutState := ⟨15,[1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],3,11⟩
theorem f2436_children_r14_0_1_3 : frontier 4 6 f2436_state_r14_0_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_1_3 : cutEval 4 f2436_state_r14_0_1_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r14_0_1_3]
  rfl
def f2436_state_r14_0_1_4 : CutState := ⟨15,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r14_0_1_4 : frontier 4 1 f2436_state_r14_0_1_4 = [] := by decide +kernel
theorem f2436_done_r14_0_1_4 : cutEval 4 f2436_state_r14_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_1_4]
  rfl
def f2436_state_r14_0_1 : CutState := ⟨16,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r14_0_1 : frontier 4 1 f2436_state_r14_0_1 = [f2436_state_r14_0_1_0, f2436_state_r14_0_1_1, f2436_state_r14_0_1_2, f2436_state_r14_0_1_3, f2436_state_r14_0_1_4] := by decide +kernel
theorem f2436_done_r14_0_1 : cutEval 4 f2436_state_r14_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_1]
  simp [f2436_done_r14_0_1_0, f2436_done_r14_0_1_1, f2436_done_r14_0_1_2, f2436_done_r14_0_1_3, f2436_done_r14_0_1_4]
def f2436_state_r14_0_2_0_0_0 : CutState := ⟨13,[8708,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_0_0 : frontier 4 5 f2436_state_r14_0_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_0 : cutEval 4 f2436_state_r14_0_2_0_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_0_0_0]
  rfl
def f2436_state_r14_0_2_0_0_1_0 : CutState := ⟨12,[10242,8720,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,1034]),(false,[146,274,1042]),(false,[1058]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_0_0_1_0 : frontier 4 1 f2436_state_r14_0_2_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_1_0 : cutEval 4 f2436_state_r14_0_2_0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_1_0]
  rfl
def f2436_state_r14_0_2_0_0_1_1 : CutState := ⟨12,[10244,8720,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[274,2066]),(false,[8226]),(false,[]),(false,[140,524,1036,4108]),(false,[148,1044,4116]),(false,[548,1060]),(false,[4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_0_0_1_1 : frontier 4 4 f2436_state_r14_0_2_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_1_1 : cutEval 4 f2436_state_r14_0_2_0_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_0_1_1]
  rfl
def f2436_state_r14_0_2_0_0_1_2 : CutState := ⟨12,[10272,8720,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[274,2066]),(false,[1058]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[548,1060]),(false,[4164]),(false,[336,2128]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_0_0_1_2 : frontier 4 5 f2436_state_r14_0_2_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_1_2 : cutEval 4 f2436_state_r14_0_2_0_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_0_0_1_2]
  rfl
end ShanDenseSearch
