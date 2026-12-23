import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block83
import F2436Rep3Block84
import F2436Rep3Block85
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_2_1_1_4 : CutState := ⟨13,[6176,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_1_2_1_1_4 : frontier 4 4 f2436_state_r3_1_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_1_4 : cutEval 4 f2436_state_r3_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_1_1_4]
  rfl
def f2436_state_r3_1_2_1_1_5 : CutState := ⟨13,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_1_2_1_1_5 : frontier 4 1 f2436_state_r3_1_2_1_1_5 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_1_5 : cutEval 4 f2436_state_r3_1_2_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_1_5]
  rfl
def f2436_state_r3_1_2_1_1 : CutState := ⟨14,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_1_2_1_1 : frontier 4 1 f2436_state_r3_1_2_1_1 = [f2436_state_r3_1_2_1_1_0, f2436_state_r3_1_2_1_1_1, f2436_state_r3_1_2_1_1_2, f2436_state_r3_1_2_1_1_3, f2436_state_r3_1_2_1_1_4, f2436_state_r3_1_2_1_1_5] := by decide +kernel
theorem f2436_done_r3_1_2_1_1 : cutEval 4 f2436_state_r3_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_1]
  simp [f2436_done_r3_1_2_1_1_0, f2436_done_r3_1_2_1_1_1, f2436_done_r3_1_2_1_1_2, f2436_done_r3_1_2_1_1_3, f2436_done_r3_1_2_1_1_4, f2436_done_r3_1_2_1_1_5]
def f2436_state_r3_1_2_1_2 : CutState := ⟨14,[8720,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_1_2_1_2 : frontier 4 6 f2436_state_r3_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_2 : cutEval 4 f2436_state_r3_1_2_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r3_1_2_1_2]
  rfl
def f2436_state_r3_1_2_1_3 : CutState := ⟨14,[8736,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r3_1_2_1_3 : frontier 4 6 f2436_state_r3_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_3 : cutEval 4 f2436_state_r3_1_2_1_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r3_1_2_1_3]
  rfl
def f2436_state_r3_1_2_1_4 : CutState := ⟨14,[4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r3_1_2_1_4 : frontier 4 1 f2436_state_r3_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_1_4 : cutEval 4 f2436_state_r3_1_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1_4]
  rfl
def f2436_state_r3_1_2_1 : CutState := ⟨15,[4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r3_1_2_1 : frontier 4 1 f2436_state_r3_1_2_1 = [f2436_state_r3_1_2_1_0, f2436_state_r3_1_2_1_1, f2436_state_r3_1_2_1_2, f2436_state_r3_1_2_1_3, f2436_state_r3_1_2_1_4] := by decide +kernel
theorem f2436_done_r3_1_2_1 : cutEval 4 f2436_state_r3_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_1]
  simp [f2436_done_r3_1_2_1_0, f2436_done_r3_1_2_1_1, f2436_done_r3_1_2_1_2, f2436_done_r3_1_2_1_3, f2436_done_r3_1_2_1_4]
def f2436_state_r3_1_2_2_0_0 : CutState := ⟨13,[6145,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041]),(false,[161,289,1057]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r3_1_2_2_0_0 : frontier 4 2 f2436_state_r3_1_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_2_2_0_0 : cutEval 4 f2436_state_r3_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_2_2_0_0]
  rfl
end ShanDenseSearch
