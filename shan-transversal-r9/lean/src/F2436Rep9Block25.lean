import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_2_0_2_0_1 : CutState := ⟨11,[1041,10242,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,1034,4106]),(false,[146,274,530]),(false,[162,546,1058]),(false,[]),(false,[140]),(false,[276,2068]),(false,[2084]),(false,[2116]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r9_0_2_2_0_2_0_1 : frontier 4 3 f2436_state_r9_0_2_2_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_0_1 : cutEval 4 f2436_state_r9_0_2_2_0_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_2_0_2_0_1]
  rfl
def f2436_state_r9_0_2_2_0_2_0_2 : CutState := ⟨11,[8209,10242,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034,4106]),(false,[146,274,530,1042]),(false,[290,546,1058]),(false,[]),(false,[140,4108]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r9_0_2_2_0_2_0_2 : frontier 4 3 f2436_state_r9_0_2_2_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_0_2 : cutEval 4 f2436_state_r9_0_2_2_0_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_2_0_2_0_2]
  rfl
def f2436_state_r9_0_2_2_0_2_0_3 : CutState := ⟨11,[10242,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042]),(false,[162,290,546,1058]),(false,[]),(false,[140,4108]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_0_2_0_3 : frontier 4 1 f2436_state_r9_0_2_2_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_0_3 : cutEval 4 f2436_state_r9_0_2_2_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2_0_3]
  rfl
def f2436_state_r9_0_2_2_0_2_0 : CutState := ⟨12,[10242,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042]),(false,[162,290,546,1058]),(false,[]),(false,[140,4108]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_0_2_0 : frontier 4 1 f2436_state_r9_0_2_2_0_2_0 = [f2436_state_r9_0_2_2_0_2_0_0, f2436_state_r9_0_2_2_0_2_0_1, f2436_state_r9_0_2_2_0_2_0_2, f2436_state_r9_0_2_2_0_2_0_3] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_0 : cutEval 4 f2436_state_r9_0_2_2_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2_0]
  simp [f2436_done_r9_0_2_2_0_2_0_0, f2436_done_r9_0_2_2_0_2_0_1, f2436_done_r9_0_2_2_0_2_0_2, f2436_done_r9_0_2_2_0_2_0_3]
def f2436_state_r9_0_2_2_0_2_1 : CutState := ⟨12,[10256,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042]),(false,[290,8226]),(false,[]),(false,[140,4108]),(false,[148,276,532,4116]),(false,[292,2084]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_0_2_1 : frontier 4 1 f2436_state_r9_0_2_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_1 : cutEval 4 f2436_state_r9_0_2_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2_1]
  rfl
def f2436_state_r9_0_2_2_0_2_2 : CutState := ⟨12,[10272,9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[274,8210]),(false,[162,290,546,1058]),(false,[]),(false,[140,4108]),(false,[276,2068]),(false,[164,292,548,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_2_0_2_2 : frontier 4 1 f2436_state_r9_0_2_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_2 : cutEval 4 f2436_state_r9_0_2_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2_2]
  rfl
def f2436_state_r9_0_2_2_0_2_3 : CutState := ⟨12,[9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r9_0_2_2_0_2_3 : frontier 4 1 f2436_state_r9_0_2_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2_3 : cutEval 4 f2436_state_r9_0_2_2_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2_3]
  rfl
def f2436_state_r9_0_2_2_0_2 : CutState := ⟨13,[9220,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r9_0_2_2_0_2 : frontier 4 1 f2436_state_r9_0_2_2_0_2 = [f2436_state_r9_0_2_2_0_2_0, f2436_state_r9_0_2_2_0_2_1, f2436_state_r9_0_2_2_0_2_2, f2436_state_r9_0_2_2_0_2_3] := by decide +kernel
theorem f2436_done_r9_0_2_2_0_2 : cutEval 4 f2436_state_r9_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_0_2]
  simp [f2436_done_r9_0_2_2_0_2_0, f2436_done_r9_0_2_2_0_2_1, f2436_done_r9_0_2_2_0_2_2, f2436_done_r9_0_2_2_0_2_3]
end ShanDenseSearch
