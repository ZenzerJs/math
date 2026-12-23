import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block03
import F2436Rep12Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_0_0_1 : CutState := ⟨13,[6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_0_2_0_0_1 : frontier 4 1 f2436_state_r12_0_2_0_0_1 = [f2436_state_r12_0_2_0_0_1_0, f2436_state_r12_0_2_0_0_1_1, f2436_state_r12_0_2_0_0_1_2, f2436_state_r12_0_2_0_0_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1 : cutEval 4 f2436_state_r12_0_2_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0_1]
  simp [f2436_done_r12_0_2_0_0_1_0, f2436_done_r12_0_2_0_0_1_1, f2436_done_r12_0_2_0_0_1_2, f2436_done_r12_0_2_0_0_1_3]
def f2436_state_r12_0_2_0_0_2 : CutState := ⟨13,[6160,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r12_0_2_0_0_2 : frontier 4 6 f2436_state_r12_0_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_2 : cutEval 4 f2436_state_r12_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_0_2_0_0_2]
  rfl
def f2436_state_r12_0_2_0_0_3 : CutState := ⟨13,[6176,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_2_0_0_3 : frontier 4 6 f2436_state_r12_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_3 : cutEval 4 f2436_state_r12_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_0_2_0_0_3]
  rfl
def f2436_state_r12_0_2_0_0_4 : CutState := ⟨13,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_0_0_4 : frontier 4 1 f2436_state_r12_0_2_0_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_4 : cutEval 4 f2436_state_r12_0_2_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0_4]
  rfl
def f2436_state_r12_0_2_0_0 : CutState := ⟨14,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_0_0 : frontier 4 1 f2436_state_r12_0_2_0_0 = [f2436_state_r12_0_2_0_0_0, f2436_state_r12_0_2_0_0_1, f2436_state_r12_0_2_0_0_2, f2436_state_r12_0_2_0_0_3, f2436_state_r12_0_2_0_0_4] := by decide +kernel
theorem f2436_done_r12_0_2_0_0 : cutEval 4 f2436_state_r12_0_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0]
  simp [f2436_done_r12_0_2_0_0_0, f2436_done_r12_0_2_0_0_1, f2436_done_r12_0_2_0_0_2, f2436_done_r12_0_2_0_0_3, f2436_done_r12_0_2_0_0_4]
def f2436_state_r12_0_2_0_1 : CutState := ⟨14,[4612,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_0_1 : frontier 4 3 f2436_state_r12_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_1 : cutEval 4 f2436_state_r12_0_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_0_1]
  rfl
def f2436_state_r12_0_2_0_2 : CutState := ⟨14,[4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r12_0_2_0_2 : frontier 4 4 f2436_state_r12_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_2 : cutEval 4 f2436_state_r12_0_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_2]
  rfl
def f2436_state_r12_0_2_0_3 : CutState := ⟨14,[2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_0_2_0_3 : frontier 4 1 f2436_state_r12_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_3 : cutEval 4 f2436_state_r12_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_3]
  rfl
end ShanDenseSearch
