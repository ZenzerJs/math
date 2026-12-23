import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_3_4 : CutState := ⟨14,[9248,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_4 : frontier 4 3 f2436_state_r6_0_2_3_4 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_4 : cutEval 4 f2436_state_r6_0_2_3_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_3_4]
  rfl
def f2436_state_r6_0_2_3_5 : CutState := ⟨14,[8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[2128,4176]),(false,[608])],3,11⟩
theorem f2436_children_r6_0_2_3_5 : frontier 4 1 f2436_state_r6_0_2_3_5 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_5 : cutEval 4 f2436_state_r6_0_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3_5]
  rfl
def f2436_state_r6_0_2_3 : CutState := ⟨15,[8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[2128,4176]),(false,[608])],3,11⟩
theorem f2436_children_r6_0_2_3 : frontier 4 1 f2436_state_r6_0_2_3 = [f2436_state_r6_0_2_3_0, f2436_state_r6_0_2_3_1, f2436_state_r6_0_2_3_2, f2436_state_r6_0_2_3_3, f2436_state_r6_0_2_3_4, f2436_state_r6_0_2_3_5] := by decide +kernel
theorem f2436_done_r6_0_2_3 : cutEval 4 f2436_state_r6_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3]
  simp [f2436_done_r6_0_2_3_0, f2436_done_r6_0_2_3_1, f2436_done_r6_0_2_3_2, f2436_done_r6_0_2_3_3, f2436_done_r6_0_2_3_4, f2436_done_r6_0_2_3_5]
def f2436_state_r6_0_2_4_0_0_0_0 : CutState := ⟨11,[145,10242,6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[4129]),(false,[138,266,1034,4106]),(false,[530,1042]),(false,[162,290,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[292,2084]),(false,[324]),(false,[592]),(false,[2144,4192])],0,10⟩
theorem f2436_children_r6_0_2_4_0_0_0_0 : frontier 4 4 f2436_state_r6_0_2_4_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_0_0 : cutEval 4 f2436_state_r6_0_2_4_0_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_2_4_0_0_0_0]
  rfl
def f2436_state_r6_0_2_4_0_0_0_1 : CutState := ⟨11,[529,10242,6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,4106]),(false,[1042]),(false,[162,290,4130]),(false,[194,322]),(false,[268,1036,4108,8204]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[]),(false,[2144,4192])],0,10⟩
theorem f2436_children_r6_0_2_4_0_0_0_1 : frontier 4 3 f2436_state_r6_0_2_4_0_0_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_0_1 : cutEval 4 f2436_state_r6_0_2_4_0_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_4_0_0_0_1]
  rfl
def f2436_state_r6_0_2_4_0_0_0_2 : CutState := ⟨11,[10242,6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,4106]),(false,[530,1042]),(false,[162,290,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[592]),(false,[2144,4192])],0,11⟩
theorem f2436_children_r6_0_2_4_0_0_0_2 : frontier 4 4 f2436_state_r6_0_2_4_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_0_2 : cutEval 4 f2436_state_r6_0_2_4_0_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_2_4_0_0_0_2]
  rfl
def f2436_state_r6_0_2_4_0_0_0 : CutState := ⟨12,[10242,6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106]),(false,[530,1042]),(false,[162,290,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[592]),(false,[2144,4192])],0,11⟩
theorem f2436_children_r6_0_2_4_0_0_0 : frontier 4 1 f2436_state_r6_0_2_4_0_0_0 = [f2436_state_r6_0_2_4_0_0_0_0, f2436_state_r6_0_2_4_0_0_0_1, f2436_state_r6_0_2_4_0_0_0_2] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_0 : cutEval 4 f2436_state_r6_0_2_4_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_0_0_0]
  simp [f2436_done_r6_0_2_4_0_0_0_0, f2436_done_r6_0_2_4_0_0_0_1, f2436_done_r6_0_2_4_0_0_0_2]
def f2436_state_r6_0_2_4_0_0_1 : CutState := ⟨12,[10244,6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[532,1044]),(false,[164,292,4132]),(false,[196,324]),(false,[592]),(false,[2144,4192])],0,11⟩
theorem f2436_children_r6_0_2_4_0_0_1 : frontier 4 5 f2436_state_r6_0_2_4_0_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_1 : cutEval 4 f2436_state_r6_0_2_4_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_4_0_0_1]
  rfl
end ShanDenseSearch
