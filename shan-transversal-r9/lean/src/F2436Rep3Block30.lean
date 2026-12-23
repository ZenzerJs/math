import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block29
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_2_0_1_1 : CutState := ⟨12,[10244,6152,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[2066]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_0_1_1 : frontier 4 1 f2436_state_r3_0_2_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_1_1 : cutEval 4 f2436_state_r3_0_2_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_0_1_1]
  rfl
def f2436_state_r3_0_2_2_0_1_2 : CutState := ⟨12,[10256,6152,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[146,530,1042,4114]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,276,1044]),(false,[292,2084,8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_0_1_2 : frontier 4 4 f2436_state_r3_0_2_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_1_2 : cutEval 4 f2436_state_r3_0_2_2_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_0_1_2]
  rfl
def f2436_state_r3_0_2_2_0_1_3 : CutState := ⟨12,[10272,6152,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[2066]),(false,[162,546,1058,4130]),(false,[]),(false,[140,1036]),(false,[276,2068,8212]),(false,[164,292,1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_2_0_1_3 : frontier 4 4 f2436_state_r3_0_2_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_1_3 : cutEval 4 f2436_state_r3_0_2_2_0_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_0_1_3]
  rfl
def f2436_state_r3_0_2_2_0_1_4 : CutState := ⟨12,[6152,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_0_1_4 : frontier 4 1 f2436_state_r3_0_2_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_1_4 : cutEval 4 f2436_state_r3_0_2_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_0_1_4]
  rfl
def f2436_state_r3_0_2_2_0_1 : CutState := ⟨13,[6152,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_0_1 : frontier 4 1 f2436_state_r3_0_2_2_0_1 = [f2436_state_r3_0_2_2_0_1_0, f2436_state_r3_0_2_2_0_1_1, f2436_state_r3_0_2_2_0_1_2, f2436_state_r3_0_2_2_0_1_3, f2436_state_r3_0_2_2_0_1_4] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_1 : cutEval 4 f2436_state_r3_0_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_0_1]
  simp [f2436_done_r3_0_2_2_0_1_0, f2436_done_r3_0_2_2_0_1_1, f2436_done_r3_0_2_2_0_1_2, f2436_done_r3_0_2_2_0_1_3, f2436_done_r3_0_2_2_0_1_4]
def f2436_state_r3_0_2_2_0_2 : CutState := ⟨13,[6160,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[164,292,2084]),(false,[8260]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_0_2 : frontier 4 3 f2436_state_r3_0_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_2 : cutEval 4 f2436_state_r3_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_0_2]
  rfl
def f2436_state_r3_0_2_2_0_3 : CutState := ⟨13,[6176,8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[162,546,1058]),(false,[]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[8260]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_2_0_3 : frontier 4 4 f2436_state_r3_0_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_3 : cutEval 4 f2436_state_r3_0_2_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_0_3]
  rfl
def f2436_state_r3_0_2_2_0_4 : CutState := ⟨13,[8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_0_2_2_0_4 : frontier 4 1 f2436_state_r3_0_2_2_0_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_0_4 : cutEval 4 f2436_state_r3_0_2_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_0_4]
  rfl
end ShanDenseSearch
