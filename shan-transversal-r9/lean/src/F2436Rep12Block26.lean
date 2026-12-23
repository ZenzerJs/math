import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block06
import F2436Rep12Block08
import F2436Rep12Block12
import F2436Rep12Block19
import F2436Rep12Block25
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2 : CutState := ⟨16,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r12_0_2 : frontier 4 1 f2436_state_r12_0_2 = [f2436_state_r12_0_2_0, f2436_state_r12_0_2_1, f2436_state_r12_0_2_2, f2436_state_r12_0_2_3, f2436_state_r12_0_2_4, f2436_state_r12_0_2_5] := by decide +kernel
theorem f2436_done_r12_0_2 : cutEval 4 f2436_state_r12_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2]
  simp [f2436_done_r12_0_2_0, f2436_done_r12_0_2_1, f2436_done_r12_0_2_2, f2436_done_r12_0_2_3, f2436_done_r12_0_2_4, f2436_done_r12_0_2_5]
def f2436_state_r12_0_3_0_0_0 : CutState := ⟨13,[6148,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,4114]),(false,[290]),(false,[194,4162]),(false,[140,268,524,1036,8204]),(false,[532]),(false,[]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r12_0_3_0_0_0 : frontier 4 1 f2436_state_r12_0_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_0_0 : cutEval 4 f2436_state_r12_0_3_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_0_0_0]
  rfl
def f2436_state_r12_0_3_0_0_1 : CutState := ⟨13,[6152,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[352,2144])],1,11⟩
theorem f2436_children_r12_0_3_0_0_1 : frontier 4 2 f2436_state_r12_0_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_0_1 : cutEval 4 f2436_state_r12_0_3_0_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_3_0_0_1]
  rfl
def f2436_state_r12_0_3_0_0_2 : CutState := ⟨13,[6160,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,290]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_0_3_0_0_2 : frontier 4 4 f2436_state_r12_0_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_0_2 : cutEval 4 f2436_state_r12_0_3_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_0_0_2]
  rfl
def f2436_state_r12_0_3_0_0_3 : CutState := ⟨13,[6176,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_3_0_0_3 : frontier 4 6 f2436_state_r12_0_3_0_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_0_3 : cutEval 4 f2436_state_r12_0_3_0_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_0_3_0_0_3]
  rfl
def f2436_state_r12_0_3_0_0_4 : CutState := ⟨13,[4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_3_0_0_4 : frontier 4 1 f2436_state_r12_0_3_0_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_0_4 : cutEval 4 f2436_state_r12_0_3_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_0_0_4]
  rfl
def f2436_state_r12_0_3_0_0 : CutState := ⟨14,[4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_3_0_0 : frontier 4 1 f2436_state_r12_0_3_0_0 = [f2436_state_r12_0_3_0_0_0, f2436_state_r12_0_3_0_0_1, f2436_state_r12_0_3_0_0_2, f2436_state_r12_0_3_0_0_3, f2436_state_r12_0_3_0_0_4] := by decide +kernel
theorem f2436_done_r12_0_3_0_0 : cutEval 4 f2436_state_r12_0_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_0_0]
  simp [f2436_done_r12_0_3_0_0_0, f2436_done_r12_0_3_0_0_1, f2436_done_r12_0_3_0_0_2, f2436_done_r12_0_3_0_0_3, f2436_done_r12_0_3_0_0_4]
def f2436_state_r12_0_3_0_1 : CutState := ⟨14,[4624,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r12_0_3_0_1 : frontier 4 3 f2436_state_r12_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_3_0_1 : cutEval 4 f2436_state_r12_0_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_3_0_1]
  rfl
end ShanDenseSearch
