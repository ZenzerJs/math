import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block90
import F2436Rep8Block91
import F2436Rep8Block92
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_3_3_2 : CutState := ⟨13,[9220,8720,4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[1058,8226]),(false,[322,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[]),(false,[196,324,2116,4164]),(false,[2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r8_0_4_3_3_2 : frontier 4 1 f2436_state_r8_0_4_3_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_3_3_2 : cutEval 4 f2436_state_r8_0_4_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3_3_2]
  rfl
def f2436_state_r8_0_4_3_3_3 : CutState := ⟨13,[9224,8720,4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r8_0_4_3_3_3 : frontier 4 3 f2436_state_r8_0_4_3_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_3_3_3 : cutEval 4 f2436_state_r8_0_4_3_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_4_3_3_3]
  rfl
def f2436_state_r8_0_4_3_3_4 : CutState := ⟨13,[9248,8720,4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[]),(false,[322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[]),(false,[324,2116,4164,8260]),(false,[]),(false,[])],1,11⟩
theorem f2436_children_r8_0_4_3_3_4 : frontier 4 1 f2436_state_r8_0_4_3_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_3_3_4 : cutEval 4 f2436_state_r8_0_4_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3_3_4]
  rfl
def f2436_state_r8_0_4_3_3_5 : CutState := ⟨13,[8720,4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,324,2116,4164,8260]),(false,[2128,4176]),(false,[1120])],2,11⟩
theorem f2436_children_r8_0_4_3_3_5 : frontier 4 1 f2436_state_r8_0_4_3_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_4_3_3_5 : cutEval 4 f2436_state_r8_0_4_3_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3_3_5]
  rfl
def f2436_state_r8_0_4_3_3 : CutState := ⟨14,[8720,4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,324,2116,4164,8260]),(false,[2128,4176]),(false,[1120])],2,11⟩
theorem f2436_children_r8_0_4_3_3 : frontier 4 1 f2436_state_r8_0_4_3_3 = [f2436_state_r8_0_4_3_3_0, f2436_state_r8_0_4_3_3_1, f2436_state_r8_0_4_3_3_2, f2436_state_r8_0_4_3_3_3, f2436_state_r8_0_4_3_3_4, f2436_state_r8_0_4_3_3_5] := by decide +kernel
theorem f2436_done_r8_0_4_3_3 : cutEval 4 f2436_state_r8_0_4_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3_3]
  simp [f2436_done_r8_0_4_3_3_0, f2436_done_r8_0_4_3_3_1, f2436_done_r8_0_4_3_3_2, f2436_done_r8_0_4_3_3_3, f2436_done_r8_0_4_3_3_4, f2436_done_r8_0_4_3_3_5]
def f2436_state_r8_0_4_3_4 : CutState := ⟨14,[4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r8_0_4_3_4 : frontier 4 1 f2436_state_r8_0_4_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_3_4 : cutEval 4 f2436_state_r8_0_4_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3_4]
  rfl
def f2436_state_r8_0_4_3 : CutState := ⟨15,[4616,2592,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r8_0_4_3 : frontier 4 1 f2436_state_r8_0_4_3 = [f2436_state_r8_0_4_3_0, f2436_state_r8_0_4_3_1, f2436_state_r8_0_4_3_2, f2436_state_r8_0_4_3_3, f2436_state_r8_0_4_3_4] := by decide +kernel
theorem f2436_done_r8_0_4_3 : cutEval 4 f2436_state_r8_0_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_3]
  simp [f2436_done_r8_0_4_3_0, f2436_done_r8_0_4_3_1, f2436_done_r8_0_4_3_2, f2436_done_r8_0_4_3_3, f2436_done_r8_0_4_3_4]
def f2436_state_r8_0_4_4_0 : CutState := ⟨14,[8705,4624,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,1058,4130]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,1060,4132]),(false,[8260]),(false,[2128]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_0_4_4_0 : frontier 4 4 f2436_state_r8_0_4_4_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_4_0 : cutEval 4 f2436_state_r8_0_4_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_4_4_0]
  rfl
end ShanDenseSearch
