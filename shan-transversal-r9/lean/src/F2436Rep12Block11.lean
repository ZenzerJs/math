import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block09
import F2436Rep12Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_2_0_3_3 : CutState := ⟨12,[6176,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,1058,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r12_0_2_2_0_3_3 : frontier 4 1 f2436_state_r12_0_2_2_0_3_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_3_3 : cutEval 4 f2436_state_r12_0_2_2_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_3_3]
  rfl
def f2436_state_r12_0_2_2_0_3 : CutState := ⟨13,[6176,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,1058,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r12_0_2_2_0_3 : frontier 4 1 f2436_state_r12_0_2_2_0_3 = [f2436_state_r12_0_2_2_0_3_0, f2436_state_r12_0_2_2_0_3_1, f2436_state_r12_0_2_2_0_3_2, f2436_state_r12_0_2_2_0_3_3] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_3 : cutEval 4 f2436_state_r12_0_2_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_3]
  simp [f2436_done_r12_0_2_2_0_3_0, f2436_done_r12_0_2_2_0_3_1, f2436_done_r12_0_2_2_0_3_2, f2436_done_r12_0_2_2_0_3_3]
def f2436_state_r12_0_2_2_0_4 : CutState := ⟨13,[4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_0_4 : frontier 4 1 f2436_state_r12_0_2_2_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_4 : cutEval 4 f2436_state_r12_0_2_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_4]
  rfl
def f2436_state_r12_0_2_2_0 : CutState := ⟨14,[4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_0 : frontier 4 1 f2436_state_r12_0_2_2_0 = [f2436_state_r12_0_2_2_0_0, f2436_state_r12_0_2_2_0_1, f2436_state_r12_0_2_2_0_2, f2436_state_r12_0_2_2_0_3, f2436_state_r12_0_2_2_0_4] := by decide +kernel
theorem f2436_done_r12_0_2_2_0 : cutEval 4 f2436_state_r12_0_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0]
  simp [f2436_done_r12_0_2_2_0_0, f2436_done_r12_0_2_2_0_1, f2436_done_r12_0_2_2_0_2, f2436_done_r12_0_2_2_0_3, f2436_done_r12_0_2_2_0_4]
def f2436_state_r12_0_2_2_1_0 : CutState := ⟨13,[6148,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036]),(false,[148,532,1044]),(false,[164,548,1060]),(false,[]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_1_0 : frontier 4 2 f2436_state_r12_0_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_1_0 : cutEval 4 f2436_state_r12_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_2_1_0]
  rfl
def f2436_state_r12_0_2_2_1_1 : CutState := ⟨13,[6160,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[162,290,2082]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044]),(false,[164,548,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_1_1 : frontier 4 5 f2436_state_r12_0_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_1_1 : cutEval 4 f2436_state_r12_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_1_1]
  rfl
def f2436_state_r12_0_2_2_1_2 : CutState := ⟨13,[6176,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,1034]),(false,[146,274,2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,2068,4116]),(false,[164,548,1060]),(false,[2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r12_0_2_2_1_2 : frontier 4 5 f2436_state_r12_0_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_1_2 : cutEval 4 f2436_state_r12_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_1_2]
  rfl
def f2436_state_r12_0_2_2_1_3 : CutState := ⟨13,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_1_3 : frontier 4 1 f2436_state_r12_0_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_1_3 : cutEval 4 f2436_state_r12_0_2_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_1_3]
  rfl
end ShanDenseSearch
