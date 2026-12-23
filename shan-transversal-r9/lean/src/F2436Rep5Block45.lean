import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_4_2_0 : CutState := ⟨14,[8705,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_4_2_0 : frontier 4 3 f2436_state_r5_0_4_2_0 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_0 : cutEval 4 f2436_state_r5_0_4_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_4_2_0]
  rfl
def f2436_state_r5_0_4_2_1 : CutState := ⟨14,[8706,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[548,1060]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_4_2_1 : frontier 4 6 f2436_state_r5_0_4_2_1 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_1 : cutEval 4 f2436_state_r5_0_4_2_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_0_4_2_1]
  rfl
def f2436_state_r5_0_4_2_2 : CutState := ⟨14,[8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_4_2_2 : frontier 4 6 f2436_state_r5_0_4_2_2 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_2 : cutEval 4 f2436_state_r5_0_4_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_0_4_2_2]
  rfl
def f2436_state_r5_0_4_2_3_0 : CutState := ⟨13,[9217,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_2_3_0 : frontier 4 6 f2436_state_r5_0_4_2_3_0 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_3_0 : cutEval 4 f2436_state_r5_0_4_2_3_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_0_4_2_3_0]
  rfl
def f2436_state_r5_0_4_2_3_1 : CutState := ⟨13,[9218,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,2066]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548,1060]),(false,[324,8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_2_3_1 : frontier 4 3 f2436_state_r5_0_4_2_3_1 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_3_1 : cutEval 4 f2436_state_r5_0_4_2_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_4_2_3_1]
  rfl
def f2436_state_r5_0_4_2_3_2 : CutState := ⟨13,[9220,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546,1058]),(false,[322,8258]),(false,[140,268,4108]),(false,[148,276,2068]),(false,[548]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_2_3_2 : frontier 4 3 f2436_state_r5_0_4_2_3_2 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_3_2 : cutEval 4 f2436_state_r5_0_4_2_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_4_2_3_2]
  rfl
def f2436_state_r5_0_4_2_3_3 : CutState := ⟨13,[9224,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_2_3_3 : frontier 4 2 f2436_state_r5_0_4_2_3_3 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_3_3 : cutEval 4 f2436_state_r5_0_4_2_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_0_4_2_3_3]
  rfl
def f2436_state_r5_0_4_2_3_4 : CutState := ⟨13,[8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608])],2,11⟩
theorem f2436_children_r5_0_4_2_3_4 : frontier 4 1 f2436_state_r5_0_4_2_3_4 = [] := by decide +kernel
theorem f2436_done_r5_0_4_2_3_4 : cutEval 4 f2436_state_r5_0_4_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_2_3_4]
  rfl
end ShanDenseSearch
