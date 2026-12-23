import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block61
import F2436Rep0Block63
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_2_0_3 : CutState := ⟨14,[9248,8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10244,10256]),(false,[145,273,1041,2065,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[276,8212]),(false,[164,292,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_1_2_0_3 : frontier 4 4 f2436_state_r0_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_3 : cutEval 4 f2436_state_r0_1_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_0_3]
  rfl
def f2436_state_r0_1_2_0_4 : CutState := ⟨14,[8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_2_0_4 : frontier 4 1 f2436_state_r0_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_4 : cutEval 4 f2436_state_r0_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_4]
  rfl
def f2436_state_r0_1_2_0 : CutState := ⟨15,[8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_2_0 : frontier 4 1 f2436_state_r0_1_2_0 = [f2436_state_r0_1_2_0_0, f2436_state_r0_1_2_0_1, f2436_state_r0_1_2_0_2, f2436_state_r0_1_2_0_3, f2436_state_r0_1_2_0_4] := by decide +kernel
theorem f2436_done_r0_1_2_0 : cutEval 4 f2436_state_r0_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0]
  simp [f2436_done_r0_1_2_0_0, f2436_done_r0_1_2_0_1, f2436_done_r0_1_2_0_2, f2436_done_r0_1_2_0_3, f2436_done_r0_1_2_0_4]
def f2436_state_r0_1_2_1 : CutState := ⟨15,[8706,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_2_1 : frontier 4 4 f2436_state_r0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r0_1_2_1 : cutEval 4 f2436_state_r0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_1]
  rfl
def f2436_state_r0_1_2_2_0_0_0 : CutState := ⟨12,[10256,6145,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[324]),(false,[208,336,1104]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r0_1_2_2_0_0_0 : frontier 4 4 f2436_state_r0_1_2_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_0_0 : cutEval 4 f2436_state_r0_1_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_2_0_0_0]
  rfl
def f2436_state_r0_1_2_2_0_0_1 : CutState := ⟨12,[10272,6145,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546,1058]),(false,[]),(false,[140,1036,2060,4108]),(false,[276,2068]),(false,[164,292,4132]),(false,[324]),(false,[336,2128,8272]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r0_1_2_2_0_0_1 : frontier 4 4 f2436_state_r0_1_2_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_0_1 : cutEval 4 f2436_state_r0_1_2_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_2_0_0_1]
  rfl
def f2436_state_r0_1_2_2_0_0_2 : CutState := ⟨12,[6145,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r0_1_2_2_0_0_2 : frontier 4 1 f2436_state_r0_1_2_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_0_2 : cutEval 4 f2436_state_r0_1_2_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_0_0_2]
  rfl
def f2436_state_r0_1_2_2_0_0 : CutState := ⟨13,[6145,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r0_1_2_2_0_0 : frontier 4 1 f2436_state_r0_1_2_2_0_0 = [f2436_state_r0_1_2_2_0_0_0, f2436_state_r0_1_2_2_0_0_1, f2436_state_r0_1_2_2_0_0_2] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_0 : cutEval 4 f2436_state_r0_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_0_0]
  simp [f2436_done_r0_1_2_2_0_0_0, f2436_done_r0_1_2_2_0_0_1, f2436_done_r0_1_2_2_0_0_2]
end ShanDenseSearch
