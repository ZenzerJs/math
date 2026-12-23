import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block09
import F2436Rep10Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_2_2_1_4 : CutState := ⟨13,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_2_2_1_4 : frontier 4 1 f2436_state_r10_0_2_2_1_4 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_1_4 : cutEval 4 f2436_state_r10_0_2_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_1_4]
  rfl
def f2436_state_r10_0_2_2_1 : CutState := ⟨14,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_2_2_1 : frontier 4 1 f2436_state_r10_0_2_2_1 = [f2436_state_r10_0_2_2_1_0, f2436_state_r10_0_2_2_1_1, f2436_state_r10_0_2_2_1_2, f2436_state_r10_0_2_2_1_3, f2436_state_r10_0_2_2_1_4] := by decide +kernel
theorem f2436_done_r10_0_2_2_1 : cutEval 4 f2436_state_r10_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_1]
  simp [f2436_done_r10_0_2_2_1_0, f2436_done_r10_0_2_2_1_1, f2436_done_r10_0_2_2_1_2, f2436_done_r10_0_2_2_1_3, f2436_done_r10_0_2_2_1_4]
def f2436_state_r10_0_2_2_2_0 : CutState := ⟨13,[8705,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_2_0 : frontier 4 4 f2436_state_r10_0_2_2_2_0 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_0 : cutEval 4 f2436_state_r10_0_2_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_2_0]
  rfl
def f2436_state_r10_0_2_2_2_1_0_0 : CutState := ⟨11,[145,10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,1034,4106]),(false,[2066]),(false,[]),(false,[]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r10_0_2_2_2_1_0_0 : frontier 4 1 f2436_state_r10_0_2_2_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_0 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1_0_0]
  rfl
def f2436_state_r10_0_2_2_2_1_0_1 : CutState := ⟨11,[529,10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[1034,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r10_0_2_2_2_1_0_1 : frontier 4 4 f2436_state_r10_0_2_2_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_1 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_2_1_0_1]
  rfl
def f2436_state_r10_0_2_2_2_1_0_2 : CutState := ⟨11,[1041,10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[]),(false,[]),(false,[140,1036]),(false,[]),(false,[1060]),(false,[]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r10_0_2_2_2_1_0_2 : frontier 4 1 f2436_state_r10_0_2_2_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_2 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1_0_2]
  rfl
def f2436_state_r10_0_2_2_2_1_0_3 : CutState := ⟨11,[4113,10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r10_0_2_2_2_1_0_3 : frontier 4 4 f2436_state_r10_0_2_2_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_3 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_2_1_0_3]
  rfl
def f2436_state_r10_0_2_2_2_1_0_4 : CutState := ⟨11,[8209,10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r10_0_2_2_2_1_0_4 : frontier 4 3 f2436_state_r10_0_2_2_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_4 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_0_2_2_2_1_0_4]
  rfl
end ShanDenseSearch
