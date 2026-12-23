import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_0_4_0 : CutState := ⟨14,[4609,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r12_1_0_4_0 : frontier 4 6 f2436_state_r12_1_0_4_0 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_0 : cutEval 4 f2436_state_r12_1_0_4_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_1_0_4_0]
  rfl
def f2436_state_r12_1_0_4_1_0 : CutState := ⟨13,[6145,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041]),(false,[161,1057]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r12_1_0_4_1_0 : frontier 4 6 f2436_state_r12_1_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_1_0 : cutEval 4 f2436_state_r12_1_0_4_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_1_0_4_1_0]
  rfl
def f2436_state_r12_1_0_4_1_1 : CutState := ⟨13,[6148,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r12_1_0_4_1_1 : frontier 4 1 f2436_state_r12_1_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_1_1 : cutEval 4 f2436_state_r12_1_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_4_1_1]
  rfl
def f2436_state_r12_1_0_4_1_2 : CutState := ⟨13,[6160,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,1041]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[162,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,4132]),(false,[196,324,2116,8260]),(false,[592]),(false,[224,4192])],1,11⟩
theorem f2436_children_r12_1_0_4_1_2 : frontier 4 2 f2436_state_r12_1_0_4_1_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_1_2 : cutEval 4 f2436_state_r12_1_0_4_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_0_4_1_2]
  rfl
def f2436_state_r12_1_0_4_1_3 : CutState := ⟨13,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r12_1_0_4_1_3 : frontier 4 1 f2436_state_r12_1_0_4_1_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_1_3 : cutEval 4 f2436_state_r12_1_0_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_4_1_3]
  rfl
def f2436_state_r12_1_0_4_1 : CutState := ⟨14,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r12_1_0_4_1 : frontier 4 1 f2436_state_r12_1_0_4_1 = [f2436_state_r12_1_0_4_1_0, f2436_state_r12_1_0_4_1_1, f2436_state_r12_1_0_4_1_2, f2436_state_r12_1_0_4_1_3] := by decide +kernel
theorem f2436_done_r12_1_0_4_1 : cutEval 4 f2436_state_r12_1_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_4_1]
  simp [f2436_done_r12_1_0_4_1_0, f2436_done_r12_1_0_4_1_1, f2436_done_r12_1_0_4_1_2, f2436_done_r12_1_0_4_1_3]
def f2436_state_r12_1_0_4_2 : CutState := ⟨14,[4624,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[4132]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r12_1_0_4_2 : frontier 4 3 f2436_state_r12_1_0_4_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_2 : cutEval 4 f2436_state_r12_1_0_4_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_0_4_2]
  rfl
def f2436_state_r12_1_0_4_3 : CutState := ⟨14,[2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r12_1_0_4_3 : frontier 4 1 f2436_state_r12_1_0_4_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_4_3 : cutEval 4 f2436_state_r12_1_0_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_4_3]
  rfl
end ShanDenseSearch
