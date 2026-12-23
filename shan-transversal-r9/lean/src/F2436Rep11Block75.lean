import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block74
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_3_3_4 : CutState := ⟨13,[4616,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r11_1_2_3_3_4 : frontier 4 1 f2436_state_r11_1_2_3_3_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_3_4 : cutEval 4 f2436_state_r11_1_2_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_3_4]
  rfl
def f2436_state_r11_1_2_3_3 : CutState := ⟨14,[4616,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r11_1_2_3_3 : frontier 4 1 f2436_state_r11_1_2_3_3 = [f2436_state_r11_1_2_3_3_0, f2436_state_r11_1_2_3_3_1, f2436_state_r11_1_2_3_3_2, f2436_state_r11_1_2_3_3_3, f2436_state_r11_1_2_3_3_4] := by decide +kernel
theorem f2436_done_r11_1_2_3_3 : cutEval 4 f2436_state_r11_1_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_3]
  simp [f2436_done_r11_1_2_3_3_0, f2436_done_r11_1_2_3_3_1, f2436_done_r11_1_2_3_3_2, f2436_done_r11_1_2_3_3_3, f2436_done_r11_1_2_3_3_4]
def f2436_state_r11_1_2_3_4 : CutState := ⟨14,[2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,11⟩
theorem f2436_children_r11_1_2_3_4 : frontier 4 1 f2436_state_r11_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_4 : cutEval 4 f2436_state_r11_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_4]
  rfl
def f2436_state_r11_1_2_3 : CutState := ⟨15,[2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,11⟩
theorem f2436_children_r11_1_2_3 : frontier 4 1 f2436_state_r11_1_2_3 = [f2436_state_r11_1_2_3_0, f2436_state_r11_1_2_3_1, f2436_state_r11_1_2_3_2, f2436_state_r11_1_2_3_3, f2436_state_r11_1_2_3_4] := by decide +kernel
theorem f2436_done_r11_1_2_3 : cutEval 4 f2436_state_r11_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3]
  simp [f2436_done_r11_1_2_3_0, f2436_done_r11_1_2_3_1, f2436_done_r11_1_2_3_2, f2436_done_r11_1_2_3_3, f2436_done_r11_1_2_3_4]
def f2436_state_r11_1_2_4_0_0 : CutState := ⟨13,[8706,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[8228]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_1_2_4_0_0 : frontier 4 1 f2436_state_r11_1_2_4_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_4_0_0 : cutEval 4 f2436_state_r11_1_2_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_4_0_0]
  rfl
def f2436_state_r11_1_2_4_0_1_0 : CutState := ⟨12,[9217,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_2_4_0_1_0 : frontier 4 4 f2436_state_r11_1_2_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_4_0_1_0 : cutEval 4 f2436_state_r11_1_2_4_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_4_0_1_0]
  rfl
def f2436_state_r11_1_2_4_0_1_1 : CutState := ⟨12,[9218,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r11_1_2_4_0_1_1 : frontier 4 1 f2436_state_r11_1_2_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_4_0_1_1 : cutEval 4 f2436_state_r11_1_2_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_4_0_1_1]
  rfl
def f2436_state_r11_1_2_4_0_1_2_0 : CutState := ⟨11,[145,9232,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r11_1_2_4_0_1_2_0 : frontier 4 5 f2436_state_r11_1_2_4_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_4_0_1_2_0 : cutEval 4 f2436_state_r11_1_2_4_0_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_2_4_0_1_2_0]
  rfl
end ShanDenseSearch
