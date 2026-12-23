import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block58
import F2436Rep6Block60
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_4_2_3_0 : CutState := ⟨13,[6145,9232,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,529]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r6_1_4_2_3_0 : frontier 4 1 f2436_state_r6_1_4_2_3_0 = [f2436_state_r6_1_4_2_3_0_0, f2436_state_r6_1_4_2_3_0_1] := by decide +kernel
theorem f2436_done_r6_1_4_2_3_0 : cutEval 4 f2436_state_r6_1_4_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_3_0]
  simp [f2436_done_r6_1_4_2_3_0_0, f2436_done_r6_1_4_2_3_0_1]
def f2436_state_r6_1_4_2_3_1 : CutState := ⟨13,[6160,9232,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,529]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[292]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r6_1_4_2_3_1 : frontier 4 1 f2436_state_r6_1_4_2_3_1 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_3_1 : cutEval 4 f2436_state_r6_1_4_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_3_1]
  rfl
def f2436_state_r6_1_4_2_3_2 : CutState := ⟨13,[9232,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,529,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r6_1_4_2_3_2 : frontier 4 1 f2436_state_r6_1_4_2_3_2 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_3_2 : cutEval 4 f2436_state_r6_1_4_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_3_2]
  rfl
def f2436_state_r6_1_4_2_3 : CutState := ⟨14,[9232,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10248]),(false,[145,273,529,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r6_1_4_2_3 : frontier 4 1 f2436_state_r6_1_4_2_3 = [f2436_state_r6_1_4_2_3_0, f2436_state_r6_1_4_2_3_1, f2436_state_r6_1_4_2_3_2] := by decide +kernel
theorem f2436_done_r6_1_4_2_3 : cutEval 4 f2436_state_r6_1_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_3]
  simp [f2436_done_r6_1_4_2_3_0, f2436_done_r6_1_4_2_3_1, f2436_done_r6_1_4_2_3_2]
def f2436_state_r6_1_4_2_4 : CutState := ⟨14,[9248,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,352,4192])],2,11⟩
theorem f2436_children_r6_1_4_2_4 : frontier 4 1 f2436_state_r6_1_4_2_4 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_4 : cutEval 4 f2436_state_r6_1_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_4]
  rfl
def f2436_state_r6_1_4_2_5 : CutState := ⟨14,[8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r6_1_4_2_5 : frontier 4 1 f2436_state_r6_1_4_2_5 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_5 : cutEval 4 f2436_state_r6_1_4_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_5]
  rfl
def f2436_state_r6_1_4_2 : CutState := ⟨15,[8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r6_1_4_2 : frontier 4 1 f2436_state_r6_1_4_2 = [f2436_state_r6_1_4_2_0, f2436_state_r6_1_4_2_1, f2436_state_r6_1_4_2_2, f2436_state_r6_1_4_2_3, f2436_state_r6_1_4_2_4, f2436_state_r6_1_4_2_5] := by decide +kernel
theorem f2436_done_r6_1_4_2 : cutEval 4 f2436_state_r6_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2]
  simp [f2436_done_r6_1_4_2_0, f2436_done_r6_1_4_2_1, f2436_done_r6_1_4_2_2, f2436_done_r6_1_4_2_3, f2436_done_r6_1_4_2_4, f2436_done_r6_1_4_2_5]
def f2436_state_r6_1_4_3_0 : CutState := ⟨14,[9217,8712,2592,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(true,[10244,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[324,8260]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r6_1_4_3_0 : frontier 4 3 f2436_state_r6_1_4_3_0 = [] := by decide +kernel
theorem f2436_done_r6_1_4_3_0 : cutEval 4 f2436_state_r6_1_4_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_4_3_0]
  rfl
end ShanDenseSearch
