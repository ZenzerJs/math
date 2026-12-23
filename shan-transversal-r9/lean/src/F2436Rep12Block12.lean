import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block11
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_2_1 : CutState := ⟨14,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_1 : frontier 4 1 f2436_state_r12_0_2_2_1 = [f2436_state_r12_0_2_2_1_0, f2436_state_r12_0_2_2_1_1, f2436_state_r12_0_2_2_1_2, f2436_state_r12_0_2_2_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_2_1 : cutEval 4 f2436_state_r12_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_1]
  simp [f2436_done_r12_0_2_2_1_0, f2436_done_r12_0_2_2_1_1, f2436_done_r12_0_2_2_1_2, f2436_done_r12_0_2_2_1_3]
def f2436_state_r12_0_2_2_2_0 : CutState := ⟨13,[6146,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,1036]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_2_0 : frontier 4 2 f2436_state_r12_0_2_2_2_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_2_0 : cutEval 4 f2436_state_r12_0_2_2_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_2_2_0]
  rfl
def f2436_state_r12_0_2_2_2_1 : CutState := ⟨13,[6160,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042]),(false,[162,546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_2_1 : frontier 4 5 f2436_state_r12_0_2_2_2_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_2_1 : cutEval 4 f2436_state_r12_0_2_2_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_2_1]
  rfl
def f2436_state_r12_0_2_2_2_2 : CutState := ⟨13,[6176,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,1034,4106]),(false,[146,530,2066,4114]),(false,[162,546,1058]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r12_0_2_2_2_2 : frontier 4 5 f2436_state_r12_0_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_2_2 : cutEval 4 f2436_state_r12_0_2_2_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_2_2]
  rfl
def f2436_state_r12_0_2_2_2_3 : CutState := ⟨13,[4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_2_3 : frontier 4 1 f2436_state_r12_0_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_2_3 : cutEval 4 f2436_state_r12_0_2_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_2_3]
  rfl
def f2436_state_r12_0_2_2_2 : CutState := ⟨14,[4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_2_2 : frontier 4 1 f2436_state_r12_0_2_2_2 = [f2436_state_r12_0_2_2_2_0, f2436_state_r12_0_2_2_2_1, f2436_state_r12_0_2_2_2_2, f2436_state_r12_0_2_2_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_2_2 : cutEval 4 f2436_state_r12_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_2]
  simp [f2436_done_r12_0_2_2_2_0, f2436_done_r12_0_2_2_2_1, f2436_done_r12_0_2_2_2_2, f2436_done_r12_0_2_2_2_3]
def f2436_state_r12_0_2_2_3 : CutState := ⟨14,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],3,11⟩
theorem f2436_children_r12_0_2_2_3 : frontier 4 1 f2436_state_r12_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_3 : cutEval 4 f2436_state_r12_0_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_3]
  rfl
def f2436_state_r12_0_2_2 : CutState := ⟨15,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],3,11⟩
theorem f2436_children_r12_0_2_2 : frontier 4 1 f2436_state_r12_0_2_2 = [f2436_state_r12_0_2_2_0, f2436_state_r12_0_2_2_1, f2436_state_r12_0_2_2_2, f2436_state_r12_0_2_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_2 : cutEval 4 f2436_state_r12_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2]
  simp [f2436_done_r12_0_2_2_0, f2436_done_r12_0_2_2_1, f2436_done_r12_0_2_2_2, f2436_done_r12_0_2_2_3]
end ShanDenseSearch
