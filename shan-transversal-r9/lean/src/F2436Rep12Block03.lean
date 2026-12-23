import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block02
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_1_3 : CutState := ⟨15,[2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[6146,6148,6152,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_0_1_3 : frontier 4 7 f2436_state_r12_0_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_1_3 : cutEval 4 f2436_state_r12_0_1_3 = false := by
  rw [← frontier_correct 4 7, f2436_children_r12_0_1_3]
  rfl
def f2436_state_r12_0_1_4 : CutState := ⟨15,[2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[6146,6148,6152,6160]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r12_0_1_4 : frontier 4 7 f2436_state_r12_0_1_4 = [] := by decide +kernel
theorem f2436_done_r12_0_1_4 : cutEval 4 f2436_state_r12_0_1_4 = false := by
  rw [← frontier_correct 4 7, f2436_children_r12_0_1_4]
  rfl
def f2436_state_r12_0_1_5 : CutState := ⟨15,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r12_0_1_5 : frontier 4 1 f2436_state_r12_0_1_5 = [] := by decide +kernel
theorem f2436_done_r12_0_1_5 : cutEval 4 f2436_state_r12_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1_5]
  rfl
def f2436_state_r12_0_1 : CutState := ⟨16,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4612,4616]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r12_0_1 : frontier 4 1 f2436_state_r12_0_1 = [f2436_state_r12_0_1_0, f2436_state_r12_0_1_1, f2436_state_r12_0_1_2, f2436_state_r12_0_1_3, f2436_state_r12_0_1_4, f2436_state_r12_0_1_5] := by decide +kernel
theorem f2436_done_r12_0_1 : cutEval 4 f2436_state_r12_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_1]
  simp [f2436_done_r12_0_1_0, f2436_done_r12_0_1_1, f2436_done_r12_0_1_2, f2436_done_r12_0_1_3, f2436_done_r12_0_1_4, f2436_done_r12_0_1_5]
def f2436_state_r12_0_2_0_0_0 : CutState := ⟨13,[6148,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[162,290,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[532]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r12_0_2_0_0_0 : frontier 4 2 f2436_state_r12_0_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_0 : cutEval 4 f2436_state_r12_0_2_0_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_0_0_0]
  rfl
def f2436_state_r12_0_2_0_0_1_0 : CutState := ⟨12,[10244,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[274,8210]),(false,[290,8226]),(false,[]),(false,[140,524,1036]),(false,[532,4116]),(false,[548,4132]),(false,[4164]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r12_0_2_0_0_1_0 : frontier 4 3 f2436_state_r12_0_2_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_0 : cutEval 4 f2436_state_r12_0_2_0_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_0_0_1_0]
  rfl
def f2436_state_r12_0_2_0_0_1_1_0 : CutState := ⟨11,[145,10256,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,1034]),(false,[274,1042,4114]),(false,[290,8226]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,4116]),(false,[2084]),(false,[2116]),(false,[336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r12_0_2_0_0_1_1_0 : frontier 4 4 f2436_state_r12_0_2_0_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_1_0 : cutEval 4 f2436_state_r12_0_2_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_1_0]
  rfl
def f2436_state_r12_0_2_0_0_1_1_1 : CutState := ⟨11,[1041,10256,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,1034]),(false,[146,274,4114]),(false,[290]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,4116]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_0_0_1_1_1 : frontier 4 4 f2436_state_r12_0_2_0_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_1_1 : cutEval 4 f2436_state_r12_0_2_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_1_1]
  rfl
end ShanDenseSearch
