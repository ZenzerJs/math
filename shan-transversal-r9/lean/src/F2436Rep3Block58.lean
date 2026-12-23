import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block05
import F2436Rep3Block11
import F2436Rep3Block44
import F2436Rep3Block50
import F2436Rep3Block57
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0 : CutState := ⟨17,[2305,7,56,73,896,3200,12416,5376],[(true,[8450,8452,8456,8464,8480]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r3_0 : frontier 4 1 f2436_state_r3_0 = [f2436_state_r3_0_0, f2436_state_r3_0_1, f2436_state_r3_0_2, f2436_state_r3_0_3, f2436_state_r3_0_4, f2436_state_r3_0_5] := by decide +kernel
theorem f2436_done_r3_0 : cutEval 4 f2436_state_r3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0]
  simp [f2436_done_r3_0_0, f2436_done_r3_0_1, f2436_done_r3_0_2, f2436_done_r3_0_3, f2436_done_r3_0_4, f2436_done_r3_0_5]
def f2436_state_r3_1_0_0_0 : CutState := ⟨14,[8706,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r3_1_0_0_0 : frontier 4 3 f2436_state_r3_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_0 : cutEval 4 f2436_state_r3_1_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_0_0_0]
  rfl
def f2436_state_r3_1_0_0_1 : CutState := ⟨14,[8708,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r3_1_0_0_1 : frontier 4 1 f2436_state_r3_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_1 : cutEval 4 f2436_state_r3_1_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_0_1]
  rfl
def f2436_state_r3_1_0_0_2 : CutState := ⟨14,[8712,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r3_1_0_0_2 : frontier 4 6 f2436_state_r3_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_2 : cutEval 4 f2436_state_r3_1_0_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r3_1_0_0_2]
  rfl
def f2436_state_r3_1_0_0_3_0 : CutState := ⟨13,[6148,8720,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,4114]),(false,[546]),(false,[]),(false,[140,268,524,1036,8204]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r3_1_0_0_3_0 : frontier 4 1 f2436_state_r3_1_0_0_3_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_3_0 : cutEval 4 f2436_state_r3_1_0_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_0_3_0]
  rfl
def f2436_state_r3_1_0_0_3_1 : CutState := ⟨13,[6152,8720,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090]),(false,[140,268,524,1036,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[208,336,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r3_1_0_0_3_1 : frontier 4 2 f2436_state_r3_1_0_0_3_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_3_1 : cutEval 4 f2436_state_r3_1_0_0_3_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_0_0_3_1]
  rfl
def f2436_state_r3_1_0_0_3_2 : CutState := ⟨13,[6160,8720,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276]),(false,[]),(false,[]),(false,[208,336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r3_1_0_0_3_2 : frontier 4 1 f2436_state_r3_1_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_3_2 : cutEval 4 f2436_state_r3_1_0_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_0_3_2]
  rfl
def f2436_state_r3_1_0_0_3_3_0 : CutState := ⟨12,[10244,6176,8720,4609,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[8226]),(false,[]),(false,[140,268,524,1036,4108]),(false,[148,276,4116]),(false,[]),(false,[]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],0,11⟩
theorem f2436_children_r3_1_0_0_3_3_0 : frontier 4 1 f2436_state_r3_1_0_0_3_3_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_0_3_3_0 : cutEval 4 f2436_state_r3_1_0_0_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_0_3_3_0]
  rfl
end ShanDenseSearch
