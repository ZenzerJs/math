import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block16
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_0_3 : CutState := ⟨14,[9248,8705,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,2082,4130]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_0_2_0_3 : frontier 4 6 f2436_state_r0_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_0_3 : cutEval 4 f2436_state_r0_0_2_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_2_0_3]
  rfl
def f2436_state_r0_0_2_0_4 : CutState := ⟨14,[8705,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_2_0_4 : frontier 4 1 f2436_state_r0_0_2_0_4 = [] := by decide +kernel
theorem f2436_done_r0_0_2_0_4 : cutEval 4 f2436_state_r0_0_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_0_4]
  rfl
def f2436_state_r0_0_2_0 : CutState := ⟨15,[8705,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_2_0 : frontier 4 1 f2436_state_r0_0_2_0 = [f2436_state_r0_0_2_0_0, f2436_state_r0_0_2_0_1, f2436_state_r0_0_2_0_2, f2436_state_r0_0_2_0_3, f2436_state_r0_0_2_0_4] := by decide +kernel
theorem f2436_done_r0_0_2_0 : cutEval 4 f2436_state_r0_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_0]
  simp [f2436_done_r0_0_2_0_0, f2436_done_r0_0_2_0_1, f2436_done_r0_0_2_0_2, f2436_done_r0_0_2_0_3, f2436_done_r0_0_2_0_4]
def f2436_state_r0_0_2_1_0_0_0 : CutState := ⟨12,[10244,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[274,2066]),(false,[290,2082]),(false,[322]),(false,[140,524,1036]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r0_0_2_1_0_0_0 : frontier 4 4 f2436_state_r0_0_2_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_0 : cutEval 4 f2436_state_r0_0_2_1_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_0]
  rfl
def f2436_state_r0_0_2_1_0_0_1_0 : CutState := ⟨11,[145,10256,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,1034]),(false,[274,1042,4114]),(false,[290,2082]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[336]),(false,[])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_1_0 : frontier 4 2 f2436_state_r0_0_2_1_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_1_0 : cutEval 4 f2436_state_r0_0_2_1_0_0_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_1_0_0_1_0]
  rfl
def f2436_state_r0_0_2_1_0_0_1_1 : CutState := ⟨11,[529,10256,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[290,2082]),(false,[194,322]),(false,[140,524,1036]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_1_1 : frontier 4 4 f2436_state_r0_0_2_1_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_1_1 : cutEval 4 f2436_state_r0_0_2_1_0_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_1_1]
  rfl
def f2436_state_r0_0_2_1_0_0_1_2 : CutState := ⟨11,[4113,10256,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,1034]),(false,[146,274,1042]),(false,[290,2082]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_1_2 : frontier 4 4 f2436_state_r0_0_2_1_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_1_2 : cutEval 4 f2436_state_r0_0_2_1_0_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_1_2]
  rfl
def f2436_state_r0_0_2_1_0_0_1_3 : CutState := ⟨11,[10256,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[290,2082]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_1_0_0_1_3 : frontier 4 2 f2436_state_r0_0_2_1_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_1_3 : cutEval 4 f2436_state_r0_0_2_1_0_0_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_1_0_0_1_3]
  rfl
end ShanDenseSearch
