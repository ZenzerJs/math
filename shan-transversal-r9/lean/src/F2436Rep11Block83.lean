import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block82
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_3_4_0_1_2 : CutState := ⟨12,[9224,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592]),(false,[352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_3_4_0_1_2 : frontier 4 1 f2436_state_r11_1_3_4_0_1_2 = [f2436_state_r11_1_3_4_0_1_2_0, f2436_state_r11_1_3_4_0_1_2_1, f2436_state_r11_1_3_4_0_1_2_2, f2436_state_r11_1_3_4_0_1_2_3] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_2 : cutEval 4 f2436_state_r11_1_3_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_1_2]
  simp [f2436_done_r11_1_3_4_0_1_2_0, f2436_done_r11_1_3_4_0_1_2_1, f2436_done_r11_1_3_4_0_1_2_2, f2436_done_r11_1_3_4_0_1_2_3]
def f2436_state_r11_1_3_4_0_1_3 : CutState := ⟨12,[9248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[2116,4164]),(false,[592]),(false,[224,352])],0,11⟩
theorem f2436_children_r11_1_3_4_0_1_3 : frontier 4 1 f2436_state_r11_1_3_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_3 : cutEval 4 f2436_state_r11_1_3_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_1_3]
  rfl
def f2436_state_r11_1_3_4_0_1_4 : CutState := ⟨12,[8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_1_3_4_0_1_4 : frontier 4 1 f2436_state_r11_1_3_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_4 : cutEval 4 f2436_state_r11_1_3_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_1_4]
  rfl
def f2436_state_r11_1_3_4_0_1 : CutState := ⟨13,[8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_1_3_4_0_1 : frontier 4 1 f2436_state_r11_1_3_4_0_1 = [f2436_state_r11_1_3_4_0_1_0, f2436_state_r11_1_3_4_0_1_1, f2436_state_r11_1_3_4_0_1_2, f2436_state_r11_1_3_4_0_1_3, f2436_state_r11_1_3_4_0_1_4] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1 : cutEval 4 f2436_state_r11_1_3_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_1]
  simp [f2436_done_r11_1_3_4_0_1_0, f2436_done_r11_1_3_4_0_1_1, f2436_done_r11_1_3_4_0_1_2, f2436_done_r11_1_3_4_0_1_3, f2436_done_r11_1_3_4_0_1_4]
def f2436_state_r11_1_3_4_0_2 : CutState := ⟨13,[8712,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_1_3_4_0_2 : frontier 4 6 f2436_state_r11_1_3_4_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_2 : cutEval 4 f2436_state_r11_1_3_4_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r11_1_3_4_0_2]
  rfl
def f2436_state_r11_1_3_4_0_3 : CutState := ⟨13,[4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r11_1_3_4_0_3 : frontier 4 1 f2436_state_r11_1_3_4_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_3 : cutEval 4 f2436_state_r11_1_3_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_3]
  rfl
def f2436_state_r11_1_3_4_0 : CutState := ⟨14,[4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9217,9218,9224,9248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r11_1_3_4_0 : frontier 4 1 f2436_state_r11_1_3_4_0 = [f2436_state_r11_1_3_4_0_0, f2436_state_r11_1_3_4_0_1, f2436_state_r11_1_3_4_0_2, f2436_state_r11_1_3_4_0_3] := by decide +kernel
theorem f2436_done_r11_1_3_4_0 : cutEval 4 f2436_state_r11_1_3_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0]
  simp [f2436_done_r11_1_3_4_0_0, f2436_done_r11_1_3_4_0_1, f2436_done_r11_1_3_4_0_2, f2436_done_r11_1_3_4_0_3]
def f2436_state_r11_1_3_4_1 : CutState := ⟨14,[4624,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9224]),(false,[145,1041,2065]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r11_1_3_4_1 : frontier 4 1 f2436_state_r11_1_3_4_1 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_1 : cutEval 4 f2436_state_r11_1_3_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_1]
  rfl
end ShanDenseSearch
