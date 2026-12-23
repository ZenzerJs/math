import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_3_3 : CutState := ⟨15,[2576,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r11_1_3_3 : frontier 4 4 f2436_state_r11_1_3_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_3 : cutEval 4 f2436_state_r11_1_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_3]
  rfl
def f2436_state_r11_1_3_4_0_0 : CutState := ⟨13,[8706,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_1_3_4_0_0 : frontier 4 1 f2436_state_r11_1_3_4_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_0 : cutEval 4 f2436_state_r11_1_3_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_0]
  rfl
def f2436_state_r11_1_3_4_0_1_0 : CutState := ⟨12,[9217,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,2065]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_3_4_0_1_0 : frontier 4 5 f2436_state_r11_1_3_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_0 : cutEval 4 f2436_state_r11_1_3_4_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_3_4_0_1_0]
  rfl
def f2436_state_r11_1_3_4_0_1_1 : CutState := ⟨12,[9218,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_3_4_0_1_1 : frontier 4 1 f2436_state_r11_1_3_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_1 : cutEval 4 f2436_state_r11_1_3_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_4_0_1_1]
  rfl
def f2436_state_r11_1_3_4_0_1_2_0 : CutState := ⟨11,[145,9224,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116]),(false,[592]),(false,[352,8288])],0,10⟩
theorem f2436_children_r11_1_3_4_0_1_2_0 : frontier 4 4 f2436_state_r11_1_3_4_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_2_0 : cutEval 4 f2436_state_r11_1_3_4_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_4_0_1_2_0]
  rfl
def f2436_state_r11_1_3_4_0_1_2_1 : CutState := ⟨11,[1041,9224,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592]),(false,[352,1120,8288])],0,10⟩
theorem f2436_children_r11_1_3_4_0_1_2_1 : frontier 4 4 f2436_state_r11_1_3_4_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_2_1 : cutEval 4 f2436_state_r11_1_3_4_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_4_0_1_2_1]
  rfl
def f2436_state_r11_1_3_4_0_1_2_2 : CutState := ⟨11,[2065,9224,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[522,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292]),(false,[2116]),(false,[592]),(false,[352,1120,8288])],0,10⟩
theorem f2436_children_r11_1_3_4_0_1_2_2 : frontier 4 4 f2436_state_r11_1_3_4_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_2_2 : cutEval 4 f2436_state_r11_1_3_4_0_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_4_0_1_2_2]
  rfl
def f2436_state_r11_1_3_4_0_1_2_3 : CutState := ⟨11,[9224,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592]),(false,[352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_3_4_0_1_2_3 : frontier 4 3 f2436_state_r11_1_3_4_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_4_0_1_2_3 : cutEval 4 f2436_state_r11_1_3_4_0_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_3_4_0_1_2_3]
  rfl
end ShanDenseSearch
