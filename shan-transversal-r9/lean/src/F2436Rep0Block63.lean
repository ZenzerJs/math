import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block61
import F2436Rep0Block62
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_2_0_1_1_1_4 : CutState := ⟨11,[4113,10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522]),(false,[8210]),(false,[162,1058]),(false,[8258]),(false,[140,524]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336]),(false,[352])],0,10⟩
theorem f2436_children_r0_1_2_0_1_1_1_4 : frontier 4 2 f2436_state_r0_1_2_0_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_4 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_2_0_1_1_1_4]
  rfl
def f2436_state_r0_1_2_0_1_1_1_5 : CutState := ⟨11,[10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,4129]),(false,[138,522,1034]),(false,[8210]),(false,[162,546,1058]),(false,[578,1090,8258]),(false,[140,524]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_1_2_0_1_1_1_5 : frontier 4 1 f2436_state_r0_1_2_0_1_1_1_5 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1_5 : cutEval 4 f2436_state_r0_1_2_0_1_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_1_5]
  rfl
def f2436_state_r0_1_2_0_1_1_1 : CutState := ⟨12,[10272,6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522,1034]),(false,[8210]),(false,[162,546,1058]),(false,[578,1090,8258]),(false,[140,524]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_1_2_0_1_1_1 : frontier 4 1 f2436_state_r0_1_2_0_1_1_1 = [f2436_state_r0_1_2_0_1_1_1_0, f2436_state_r0_1_2_0_1_1_1_1, f2436_state_r0_1_2_0_1_1_1_2, f2436_state_r0_1_2_0_1_1_1_3, f2436_state_r0_1_2_0_1_1_1_4, f2436_state_r0_1_2_0_1_1_1_5] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_1 : cutEval 4 f2436_state_r0_1_2_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_1]
  simp [f2436_done_r0_1_2_0_1_1_1_0, f2436_done_r0_1_2_0_1_1_1_1, f2436_done_r0_1_2_0_1_1_1_2, f2436_done_r0_1_2_0_1_1_1_3, f2436_done_r0_1_2_0_1_1_1_4, f2436_done_r0_1_2_0_1_1_1_5]
def f2436_state_r0_1_2_0_1_1_2 : CutState := ⟨12,[6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[578,1090,8258]),(false,[140,524]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_2_0_1_1_2 : frontier 4 1 f2436_state_r0_1_2_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1_2 : cutEval 4 f2436_state_r0_1_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1_2]
  rfl
def f2436_state_r0_1_2_0_1_1 : CutState := ⟨13,[6152,9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[578,1090,8258]),(false,[140,524]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_2_0_1_1 : frontier 4 1 f2436_state_r0_1_2_0_1_1 = [f2436_state_r0_1_2_0_1_1_0, f2436_state_r0_1_2_0_1_1_1, f2436_state_r0_1_2_0_1_1_2] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_1 : cutEval 4 f2436_state_r0_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_1]
  simp [f2436_done_r0_1_2_0_1_1_0, f2436_done_r0_1_2_0_1_1_1, f2436_done_r0_1_2_0_1_1_2]
def f2436_state_r0_1_2_0_1_2 : CutState := ⟨13,[9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[578,1090,8258]),(false,[140,524,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_1_2_0_1_2 : frontier 4 1 f2436_state_r0_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_1_2 : cutEval 4 f2436_state_r0_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1_2]
  rfl
def f2436_state_r0_1_2_0_1 : CutState := ⟨14,[9220,8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[578,1090,8258]),(false,[140,524,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_1_2_0_1 : frontier 4 1 f2436_state_r0_1_2_0_1 = [f2436_state_r0_1_2_0_1_0, f2436_state_r0_1_2_0_1_1, f2436_state_r0_1_2_0_1_2] := by decide +kernel
theorem f2436_done_r0_1_2_0_1 : cutEval 4 f2436_state_r0_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_0_1]
  simp [f2436_done_r0_1_2_0_1_0, f2436_done_r0_1_2_0_1_1, f2436_done_r0_1_2_0_1_2]
def f2436_state_r0_1_2_0_2 : CutState := ⟨14,[9232,8705,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10244,10272]),(false,[145,273,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_2_0_2 : frontier 4 4 f2436_state_r0_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_0_2 : cutEval 4 f2436_state_r0_1_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_0_2]
  rfl
end ShanDenseSearch
