import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block40
import F2436Rep2Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_2_1_0_2 : CutState := ⟨12,[10272,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138,522,1034]),(false,[]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140]),(false,[276,2068]),(false,[164,292]),(false,[196,324,2116]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_1_2_2_1_0_2 : frontier 4 4 f2436_state_r2_1_2_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_2 : cutEval 4 f2436_state_r2_1_2_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_1_2_2_1_0_2]
  rfl
def f2436_state_r2_1_2_2_1_0_3 : CutState := ⟨12,[6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_2_1_0_3 : frontier 4 1 f2436_state_r2_1_2_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_3 : cutEval 4 f2436_state_r2_1_2_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0_3]
  rfl
def f2436_state_r2_1_2_2_1_0 : CutState := ⟨13,[6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_2_1_0 : frontier 4 1 f2436_state_r2_1_2_2_1_0 = [f2436_state_r2_1_2_2_1_0_0, f2436_state_r2_1_2_2_1_0_1, f2436_state_r2_1_2_2_1_0_2, f2436_state_r2_1_2_2_1_0_3] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0 : cutEval 4 f2436_state_r2_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0]
  simp [f2436_done_r2_1_2_2_1_0_0, f2436_done_r2_1_2_2_1_0_1, f2436_done_r2_1_2_2_1_0_2, f2436_done_r2_1_2_2_1_0_3]
def f2436_state_r2_1_2_2_1_1 : CutState := ⟨13,[9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_2_1_1 : frontier 4 1 f2436_state_r2_1_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_1 : cutEval 4 f2436_state_r2_1_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_1]
  rfl
def f2436_state_r2_1_2_2_1 : CutState := ⟨14,[9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_2_1 : frontier 4 1 f2436_state_r2_1_2_2_1 = [f2436_state_r2_1_2_2_1_0, f2436_state_r2_1_2_2_1_1] := by decide +kernel
theorem f2436_done_r2_1_2_2_1 : cutEval 4 f2436_state_r2_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1]
  simp [f2436_done_r2_1_2_2_1_0, f2436_done_r2_1_2_2_1_1]
def f2436_state_r2_1_2_2_2 : CutState := ⟨14,[4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_1_2_2_2 : frontier 4 1 f2436_state_r2_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_2 : cutEval 4 f2436_state_r2_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_2]
  rfl
def f2436_state_r2_1_2_2 : CutState := ⟨15,[4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(true,[6145,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_1_2_2 : frontier 4 1 f2436_state_r2_1_2_2 = [f2436_state_r2_1_2_2_0, f2436_state_r2_1_2_2_1, f2436_state_r2_1_2_2_2] := by decide +kernel
theorem f2436_done_r2_1_2_2 : cutEval 4 f2436_state_r2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2]
  simp [f2436_done_r2_1_2_2_0, f2436_done_r2_1_2_2_1, f2436_done_r2_1_2_2_2]
def f2436_state_r2_1_2_3_0 : CutState := ⟨14,[9217,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,8258]),(false,[140,1036,2060]),(false,[276,2068,4116,8212]),(false,[292,2084,4132,8228]),(false,[324,8260]),(false,[1104]),(false,[1120])],2,11⟩
theorem f2436_children_r2_1_2_3_0 : frontier 4 5 f2436_state_r2_1_2_3_0 = [] := by decide +kernel
theorem f2436_done_r2_1_2_3_0 : cutEval 4 f2436_state_r2_1_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_1_2_3_0]
  rfl
end ShanDenseSearch
