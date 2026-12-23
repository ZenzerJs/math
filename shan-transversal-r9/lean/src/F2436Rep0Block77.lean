import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_4_0 : CutState := ⟨15,[8705,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_1_4_0 : frontier 4 4 f2436_state_r0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r0_1_4_0 : cutEval 4 f2436_state_r0_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_4_0]
  rfl
def f2436_state_r0_1_4_1_0 : CutState := ⟨14,[9217,8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_1_4_1_0 : frontier 4 6 f2436_state_r0_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r0_1_4_1_0 : cutEval 4 f2436_state_r0_1_4_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_1_4_1_0]
  rfl
def f2436_state_r0_1_4_1_1 : CutState := ⟨14,[9220,8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,524,2060,4108]),(false,[]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_1_4_1_1 : frontier 4 1 f2436_state_r0_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r0_1_4_1_1 : cutEval 4 f2436_state_r0_1_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_4_1_1]
  rfl
def f2436_state_r0_1_4_1_2 : CutState := ⟨14,[9224,8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,524,2060,4108]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r0_1_4_1_2 : frontier 4 3 f2436_state_r0_1_4_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_4_1_2 : cutEval 4 f2436_state_r0_1_4_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_4_1_2]
  rfl
def f2436_state_r0_1_4_1_3 : CutState := ⟨14,[9232,8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10244,10248]),(false,[145,273,529,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[8260]),(false,[208,336,2128]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r0_1_4_1_3 : frontier 4 1 f2436_state_r0_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r0_1_4_1_3 : cutEval 4 f2436_state_r0_1_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_4_1_3]
  rfl
def f2436_state_r0_1_4_1_4 : CutState := ⟨14,[8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_1_4_1_4 : frontier 4 1 f2436_state_r0_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r0_1_4_1_4 : cutEval 4 f2436_state_r0_1_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_4_1_4]
  rfl
def f2436_state_r0_1_4_1 : CutState := ⟨15,[8706,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_1_4_1 : frontier 4 1 f2436_state_r0_1_4_1 = [f2436_state_r0_1_4_1_0, f2436_state_r0_1_4_1_1, f2436_state_r0_1_4_1_2, f2436_state_r0_1_4_1_3, f2436_state_r0_1_4_1_4] := by decide +kernel
theorem f2436_done_r0_1_4_1 : cutEval 4 f2436_state_r0_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_4_1]
  simp [f2436_done_r0_1_4_1_0, f2436_done_r0_1_4_1_1, f2436_done_r0_1_4_1_2, f2436_done_r0_1_4_1_3, f2436_done_r0_1_4_1_4]
def f2436_state_r0_1_4_2_0_0 : CutState := ⟨13,[6145,9217,8708,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529]),(false,[161,545]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[324]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r0_1_4_2_0_0 : frontier 4 5 f2436_state_r0_1_4_2_0_0 = [] := by decide +kernel
theorem f2436_done_r0_1_4_2_0_0 : cutEval 4 f2436_state_r0_1_4_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_4_2_0_0]
  rfl
end ShanDenseSearch
