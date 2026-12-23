import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block39
import F2436Rep9Block41
import F2436Rep9Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_4_3_2 : CutState := ⟨13,[9220,4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_4_3_2 : frontier 4 3 f2436_state_r9_0_2_4_3_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_2 : cutEval 4 f2436_state_r9_0_2_4_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_4_3_2]
  rfl
def f2436_state_r9_0_2_4_3_3 : CutState := ⟨13,[9232,4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[290,1058,8226]),(false,[322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[292,1060,8228]),(false,[324,2116,4164,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_4_3_3 : frontier 4 4 f2436_state_r9_0_2_4_3_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_3 : cutEval 4 f2436_state_r9_0_2_4_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_3_3]
  rfl
def f2436_state_r9_0_2_4_3_4 : CutState := ⟨13,[9248,4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530]),(false,[162,290,4130]),(false,[322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,292,4132]),(false,[324,2116,4164,8260]),(false,[]),(false,[224])],1,11⟩
theorem f2436_children_r9_0_2_4_3_4 : frontier 4 2 f2436_state_r9_0_2_4_3_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_4 : cutEval 4 f2436_state_r9_0_2_4_3_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_2_4_3_4]
  rfl
def f2436_state_r9_0_2_4_3_5 : CutState := ⟨13,[4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_4_3_5 : frontier 4 1 f2436_state_r9_0_2_4_3_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_5 : cutEval 4 f2436_state_r9_0_2_4_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_3_5]
  rfl
def f2436_state_r9_0_2_4_3 : CutState := ⟨14,[4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_4_3 : frontier 4 1 f2436_state_r9_0_2_4_3 = [f2436_state_r9_0_2_4_3_0, f2436_state_r9_0_2_4_3_1, f2436_state_r9_0_2_4_3_2, f2436_state_r9_0_2_4_3_3, f2436_state_r9_0_2_4_3_4, f2436_state_r9_0_2_4_3_5] := by decide +kernel
theorem f2436_done_r9_0_2_4_3 : cutEval 4 f2436_state_r9_0_2_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_3]
  simp [f2436_done_r9_0_2_4_3_0, f2436_done_r9_0_2_4_3_1, f2436_done_r9_0_2_4_3_2, f2436_done_r9_0_2_4_3_3, f2436_done_r9_0_2_4_3_4, f2436_done_r9_0_2_4_3_5]
def f2436_state_r9_0_2_4_4 : CutState := ⟨14,[2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_0_2_4_4 : frontier 4 1 f2436_state_r9_0_2_4_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_4 : cutEval 4 f2436_state_r9_0_2_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_4]
  rfl
def f2436_state_r9_0_2_4 : CutState := ⟨15,[2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_0_2_4 : frontier 4 1 f2436_state_r9_0_2_4 = [f2436_state_r9_0_2_4_0, f2436_state_r9_0_2_4_1, f2436_state_r9_0_2_4_2, f2436_state_r9_0_2_4_3, f2436_state_r9_0_2_4_4] := by decide +kernel
theorem f2436_done_r9_0_2_4 : cutEval 4 f2436_state_r9_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4]
  simp [f2436_done_r9_0_2_4_0, f2436_done_r9_0_2_4_1, f2436_done_r9_0_2_4_2, f2436_done_r9_0_2_4_3, f2436_done_r9_0_2_4_4]
def f2436_state_r9_0_2_5 : CutState := ⟨15,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r9_0_2_5 : frontier 4 1 f2436_state_r9_0_2_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_5 : cutEval 4 f2436_state_r9_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_5]
  rfl
end ShanDenseSearch
