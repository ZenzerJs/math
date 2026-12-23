import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block137
import F2436Rep8Block138
import F2436Rep8Block139
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_4_0_1 : CutState := ⟨14,[8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_1_4_0_1 : frontier 4 1 f2436_state_r8_1_4_0_1 = [f2436_state_r8_1_4_0_1_0, f2436_state_r8_1_4_0_1_1, f2436_state_r8_1_4_0_1_2, f2436_state_r8_1_4_0_1_3, f2436_state_r8_1_4_0_1_4, f2436_state_r8_1_4_0_1_5] := by decide +kernel
theorem f2436_done_r8_1_4_0_1 : cutEval 4 f2436_state_r8_1_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1]
  simp [f2436_done_r8_1_4_0_1_0, f2436_done_r8_1_4_0_1_1, f2436_done_r8_1_4_0_1_2, f2436_done_r8_1_4_0_1_3, f2436_done_r8_1_4_0_1_4, f2436_done_r8_1_4_0_1_5]
def f2436_state_r8_1_4_0_2 : CutState := ⟨14,[8712,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_4_0_2 : frontier 4 5 f2436_state_r8_1_4_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_2 : cutEval 4 f2436_state_r8_1_4_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_4_0_2]
  rfl
def f2436_state_r8_1_4_0_3 : CutState := ⟨14,[8720,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10244,10248]),(false,[145,273,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_4_0_3 : frontier 4 3 f2436_state_r8_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_3 : cutEval 4 f2436_state_r8_1_4_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_4_0_3]
  rfl
def f2436_state_r8_1_4_0_4 : CutState := ⟨14,[4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_1_4_0_4 : frontier 4 1 f2436_state_r8_1_4_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_4 : cutEval 4 f2436_state_r8_1_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_4]
  rfl
def f2436_state_r8_1_4_0 : CutState := ⟨15,[4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_1_4_0 : frontier 4 1 f2436_state_r8_1_4_0 = [f2436_state_r8_1_4_0_0, f2436_state_r8_1_4_0_1, f2436_state_r8_1_4_0_2, f2436_state_r8_1_4_0_3, f2436_state_r8_1_4_0_4] := by decide +kernel
theorem f2436_done_r8_1_4_0 : cutEval 4 f2436_state_r8_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0]
  simp [f2436_done_r8_1_4_0_0, f2436_done_r8_1_4_0_1, f2436_done_r8_1_4_0_2, f2436_done_r8_1_4_0_3, f2436_done_r8_1_4_0_4]
def f2436_state_r8_1_4_1_0 : CutState := ⟨14,[8705,4610,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,1034,8202]),(false,[]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_1_4_1_0 : frontier 4 1 f2436_state_r8_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_4_1_0 : cutEval 4 f2436_state_r8_1_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_1_0]
  rfl
def f2436_state_r8_1_4_1_1 : CutState := ⟨14,[8708,4610,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_1_4_1_1 : frontier 4 5 f2436_state_r8_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_1_1 : cutEval 4 f2436_state_r8_1_4_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_4_1_1]
  rfl
def f2436_state_r8_1_4_1_2 : CutState := ⟨14,[8712,4610,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_4_1_2 : frontier 4 6 f2436_state_r8_1_4_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_1_2 : cutEval 4 f2436_state_r8_1_4_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_4_1_2]
  rfl
end ShanDenseSearch
