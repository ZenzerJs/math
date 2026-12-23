import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_2_0_2_0 : CutState := ⟨12,[10242,6160,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042]),(false,[162,290,546,4130]),(false,[194,4162]),(false,[140,1036,4108]),(false,[276,8212]),(false,[292,2084]),(false,[2116]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_2_0_2_0 : frontier 4 5 f2436_state_r12_0_2_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_2_0 : cutEval 4 f2436_state_r12_0_2_2_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_0_2_0]
  rfl
def f2436_state_r12_0_2_2_0_2_1 : CutState := ⟨12,[10244,6160,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[274,8210]),(false,[290,2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,276,532,1044]),(false,[164,292,548,4132]),(false,[196,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_2_0_2_1 : frontier 4 5 f2436_state_r12_0_2_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_2_1 : cutEval 4 f2436_state_r12_0_2_2_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_0_2_1]
  rfl
def f2436_state_r12_0_2_2_0_2_2 : CutState := ⟨12,[10272,6160,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[274,8210]),(false,[162,290,546,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[276,8212]),(false,[164,292,548,4132]),(false,[196,2116,4164]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_2_0_2_2 : frontier 4 1 f2436_state_r12_0_2_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_2_2 : cutEval 4 f2436_state_r12_0_2_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_2_2]
  rfl
def f2436_state_r12_0_2_2_0_2_3 : CutState := ⟨12,[6160,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_0_2_3 : frontier 4 1 f2436_state_r12_0_2_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_2_3 : cutEval 4 f2436_state_r12_0_2_2_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_2_3]
  rfl
def f2436_state_r12_0_2_2_0_2 : CutState := ⟨13,[6160,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_2_0_2 : frontier 4 1 f2436_state_r12_0_2_2_0_2 = [f2436_state_r12_0_2_2_0_2_0, f2436_state_r12_0_2_2_0_2_1, f2436_state_r12_0_2_2_0_2_2, f2436_state_r12_0_2_2_0_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_2 : cutEval 4 f2436_state_r12_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_2]
  simp [f2436_done_r12_0_2_2_0_2_0, f2436_done_r12_0_2_2_0_2_1, f2436_done_r12_0_2_2_0_2_2, f2436_done_r12_0_2_2_0_2_3]
def f2436_state_r12_0_2_2_0_3_0 : CutState := ⟨12,[10242,6176,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,4114]),(false,[162,290,546,1058]),(false,[194,4162]),(false,[140,1036,4108]),(false,[276,2068]),(false,[292,8228]),(false,[2116]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_2_0_3_0 : frontier 4 5 f2436_state_r12_0_2_2_0_3_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_3_0 : cutEval 4 f2436_state_r12_0_2_2_0_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_0_3_0]
  rfl
def f2436_state_r12_0_2_2_0_3_1 : CutState := ⟨12,[10244,6176,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[274,2066]),(false,[290,8226]),(false,[2114]),(false,[140,1036,4108]),(false,[148,276,532,4116]),(false,[164,292,548,1060]),(false,[196,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_2_0_3_1 : frontier 4 5 f2436_state_r12_0_2_2_0_3_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_3_1 : cutEval 4 f2436_state_r12_0_2_2_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_0_3_1]
  rfl
def f2436_state_r12_0_2_2_0_3_2 : CutState := ⟨12,[10256,6176,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,4114]),(false,[290,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,4116]),(false,[292,8228]),(false,[196,2116,4164]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_2_0_3_2 : frontier 4 1 f2436_state_r12_0_2_2_0_3_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_3_2 : cutEval 4 f2436_state_r12_0_2_2_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_2_0_3_2]
  rfl
end ShanDenseSearch
