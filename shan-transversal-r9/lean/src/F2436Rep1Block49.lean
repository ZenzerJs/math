import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block48
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_4_0_1_4 : CutState := ⟨13,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r1_1_4_0_1_4 : frontier 4 1 f2436_state_r1_1_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r1_1_4_0_1_4 : cutEval 4 f2436_state_r1_1_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_4_0_1_4]
  rfl
def f2436_state_r1_1_4_0_1 : CutState := ⟨14,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r1_1_4_0_1 : frontier 4 1 f2436_state_r1_1_4_0_1 = [f2436_state_r1_1_4_0_1_0, f2436_state_r1_1_4_0_1_1, f2436_state_r1_1_4_0_1_2, f2436_state_r1_1_4_0_1_3, f2436_state_r1_1_4_0_1_4] := by decide +kernel
theorem f2436_done_r1_1_4_0_1 : cutEval 4 f2436_state_r1_1_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_4_0_1]
  simp [f2436_done_r1_1_4_0_1_0, f2436_done_r1_1_4_0_1_1, f2436_done_r1_1_4_0_1_2, f2436_done_r1_1_4_0_1_3, f2436_done_r1_1_4_0_1_4]
def f2436_state_r1_1_4_0_2 : CutState := ⟨14,[8712,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r1_1_4_0_2 : frontier 4 3 f2436_state_r1_1_4_0_2 = [] := by decide +kernel
theorem f2436_done_r1_1_4_0_2 : cutEval 4 f2436_state_r1_1_4_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_4_0_2]
  rfl
def f2436_state_r1_1_4_0_3 : CutState := ⟨14,[8720,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224]),(true,[10241,10244,10248]),(false,[145,273,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r1_1_4_0_3 : frontier 4 3 f2436_state_r1_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r1_1_4_0_3 : cutEval 4 f2436_state_r1_1_4_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_4_0_3]
  rfl
def f2436_state_r1_1_4_0_4 : CutState := ⟨14,[4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r1_1_4_0_4 : frontier 4 1 f2436_state_r1_1_4_0_4 = [] := by decide +kernel
theorem f2436_done_r1_1_4_0_4 : cutEval 4 f2436_state_r1_1_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_4_0_4]
  rfl
def f2436_state_r1_1_4_0 : CutState := ⟨15,[4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9217,9218,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r1_1_4_0 : frontier 4 1 f2436_state_r1_1_4_0 = [f2436_state_r1_1_4_0_0, f2436_state_r1_1_4_0_1, f2436_state_r1_1_4_0_2, f2436_state_r1_1_4_0_3, f2436_state_r1_1_4_0_4] := by decide +kernel
theorem f2436_done_r1_1_4_0 : cutEval 4 f2436_state_r1_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_4_0]
  simp [f2436_done_r1_1_4_0_0, f2436_done_r1_1_4_0_1, f2436_done_r1_1_4_0_2, f2436_done_r1_1_4_0_3, f2436_done_r1_1_4_0_4]
def f2436_state_r1_1_4_1 : CutState := ⟨15,[4640,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9224]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120,2144])],3,11⟩
theorem f2436_children_r1_1_4_1 : frontier 4 4 f2436_state_r1_1_4_1 = [] := by decide +kernel
theorem f2436_done_r1_1_4_1 : cutEval 4 f2436_state_r1_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_1_4_1]
  rfl
def f2436_state_r1_1_4_2 : CutState := ⟨15,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem f2436_children_r1_1_4_2 : frontier 4 1 f2436_state_r1_1_4_2 = [] := by decide +kernel
theorem f2436_done_r1_1_4_2 : cutEval 4 f2436_state_r1_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_4_2]
  rfl
end ShanDenseSearch
