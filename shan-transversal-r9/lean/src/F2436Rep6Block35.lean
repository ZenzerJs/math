import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_0_1_4 : CutState := ⟨14,[9248,8708,2561,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,8272]),(false,[224,352,608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_0_1_4 : frontier 4 3 f2436_state_r6_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r6_1_0_1_4 : cutEval 4 f2436_state_r6_1_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_0_1_4]
  rfl
def f2436_state_r6_1_0_1_5 : CutState := ⟨14,[8708,2561,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_1_0_1_5 : frontier 4 1 f2436_state_r6_1_0_1_5 = [] := by decide +kernel
theorem f2436_done_r6_1_0_1_5 : cutEval 4 f2436_state_r6_1_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_0_1_5]
  rfl
def f2436_state_r6_1_0_1 : CutState := ⟨15,[8708,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_1_0_1 : frontier 4 1 f2436_state_r6_1_0_1 = [f2436_state_r6_1_0_1_0, f2436_state_r6_1_0_1_1, f2436_state_r6_1_0_1_2, f2436_state_r6_1_0_1_3, f2436_state_r6_1_0_1_4, f2436_state_r6_1_0_1_5] := by decide +kernel
theorem f2436_done_r6_1_0_1 : cutEval 4 f2436_state_r6_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_0_1]
  simp [f2436_done_r6_1_0_1_0, f2436_done_r6_1_0_1_1, f2436_done_r6_1_0_1_2, f2436_done_r6_1_0_1_3, f2436_done_r6_1_0_1_4, f2436_done_r6_1_0_1_5]
def f2436_state_r6_1_0_2_0_0 : CutState := ⟨13,[6152,9217,8712,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578]),(false,[140,268,1036]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_0_2_0_0 : frontier 4 2 f2436_state_r6_1_0_2_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_0_2_0_0 : cutEval 4 f2436_state_r6_1_0_2_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_1_0_2_0_0]
  rfl
def f2436_state_r6_1_0_2_0_1 : CutState := ⟨13,[6160,9217,8712,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[164,292,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_0_2_0_1 : frontier 4 5 f2436_state_r6_1_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_0_2_0_1 : cutEval 4 f2436_state_r6_1_0_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_0_2_0_1]
  rfl
def f2436_state_r6_1_0_2_0_2 : CutState := ⟨13,[6176,9217,8712,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,4113]),(false,[161,289]),(false,[138,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,8228]),(false,[]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_1_0_2_0_2 : frontier 4 5 f2436_state_r6_1_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_0_2_0_2 : cutEval 4 f2436_state_r6_1_0_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_0_2_0_2]
  rfl
def f2436_state_r6_1_0_2_0_3 : CutState := ⟨13,[9217,8712,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_0_2_0_3 : frontier 4 1 f2436_state_r6_1_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_0_2_0_3 : cutEval 4 f2436_state_r6_1_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_0_2_0_3]
  rfl
def f2436_state_r6_1_0_2_0 : CutState := ⟨14,[9217,8712,2561,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_0_2_0 : frontier 4 1 f2436_state_r6_1_0_2_0 = [f2436_state_r6_1_0_2_0_0, f2436_state_r6_1_0_2_0_1, f2436_state_r6_1_0_2_0_2, f2436_state_r6_1_0_2_0_3] := by decide +kernel
theorem f2436_done_r6_1_0_2_0 : cutEval 4 f2436_state_r6_1_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_0_2_0]
  simp [f2436_done_r6_1_0_2_0_0, f2436_done_r6_1_0_2_0_1, f2436_done_r6_1_0_2_0_2, f2436_done_r6_1_0_2_0_3]
end ShanDenseSearch
