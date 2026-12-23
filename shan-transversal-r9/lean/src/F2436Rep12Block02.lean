import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_1_0_1_1 : CutState := ⟨13,[6160,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[290]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r12_0_1_0_1_1 : frontier 4 3 f2436_state_r12_0_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_1_0_1_1 : cutEval 4 f2436_state_r12_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_1_0_1_1]
  rfl
def f2436_state_r12_0_1_0_1_2 : CutState := ⟨13,[6176,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,266,1034,8202]),(false,[274]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r12_0_1_0_1_2 : frontier 4 4 f2436_state_r12_0_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_1_0_1_2 : cutEval 4 f2436_state_r12_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_1_0_1_2]
  rfl
def f2436_state_r12_0_1_0_1_3 : CutState := ⟨13,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r12_0_1_0_1_3 : frontier 4 1 f2436_state_r12_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_1_0_1_3 : cutEval 4 f2436_state_r12_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1_0_1_3]
  rfl
def f2436_state_r12_0_1_0_1 : CutState := ⟨14,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r12_0_1_0_1 : frontier 4 1 f2436_state_r12_0_1_0_1 = [f2436_state_r12_0_1_0_1_0, f2436_state_r12_0_1_0_1_1, f2436_state_r12_0_1_0_1_2, f2436_state_r12_0_1_0_1_3] := by decide +kernel
theorem f2436_done_r12_0_1_0_1 : cutEval 4 f2436_state_r12_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1_0_1]
  simp [f2436_done_r12_0_1_0_1_0, f2436_done_r12_0_1_0_1_1, f2436_done_r12_0_1_0_1_2, f2436_done_r12_0_1_0_1_3]
def f2436_state_r12_0_1_0_2 : CutState := ⟨14,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r12_0_1_0_2 : frontier 4 1 f2436_state_r12_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_1_0_2 : cutEval 4 f2436_state_r12_0_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1_0_2]
  rfl
def f2436_state_r12_0_1_0 : CutState := ⟨15,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r12_0_1_0 : frontier 4 1 f2436_state_r12_0_1_0 = [f2436_state_r12_0_1_0_0, f2436_state_r12_0_1_0_1, f2436_state_r12_0_1_0_2] := by decide +kernel
theorem f2436_done_r12_0_1_0 : cutEval 4 f2436_state_r12_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1_0]
  simp [f2436_done_r12_0_1_0_0, f2436_done_r12_0_1_0_1, f2436_done_r12_0_1_0_2]
def f2436_state_r12_0_1_1 : CutState := ⟨15,[2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r12_0_1_1 : frontier 4 4 f2436_state_r12_0_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_1_1 : cutEval 4 f2436_state_r12_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_1_1]
  rfl
def f2436_state_r12_0_1_2 : CutState := ⟨15,[2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[6146,6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_0_1_2 : frontier 4 4 f2436_state_r12_0_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_1_2 : cutEval 4 f2436_state_r12_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_1_2]
  rfl
end ShanDenseSearch
