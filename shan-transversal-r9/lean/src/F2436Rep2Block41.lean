import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_2_1_0_0 : CutState := ⟨12,[10241,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[324,2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_1_0_0 : frontier 4 1 f2436_state_r2_1_2_2_1_0_0 = [f2436_state_r2_1_2_2_1_0_0_0, f2436_state_r2_1_2_2_1_0_0_1, f2436_state_r2_1_2_2_1_0_0_2, f2436_state_r2_1_2_2_1_0_0_3, f2436_state_r2_1_2_2_1_0_0_4, f2436_state_r2_1_2_2_1_0_0_5] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_0 : cutEval 4 f2436_state_r2_1_2_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0_0]
  simp [f2436_done_r2_1_2_2_1_0_0_0, f2436_done_r2_1_2_2_1_0_0_1, f2436_done_r2_1_2_2_1_0_0_2, f2436_done_r2_1_2_2_1_0_0_3, f2436_done_r2_1_2_2_1_0_0_4, f2436_done_r2_1_2_2_1_0_0_5]
def f2436_state_r2_1_2_2_1_0_1_0 : CutState := ⟨11,[145,10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[530,1042]),(false,[]),(false,[194]),(false,[140]),(false,[276]),(false,[292,2084]),(false,[196,324,2116]),(false,[336]),(false,[])],0,10⟩
theorem f2436_children_r2_1_2_2_1_0_1_0 : frontier 4 1 f2436_state_r2_1_2_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_0 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0_1_0]
  rfl
def f2436_state_r2_1_2_2_1_0_1_1 : CutState := ⟨11,[273,10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[]),(false,[1090]),(false,[140]),(false,[148]),(false,[292,2084]),(false,[196,324,2116]),(false,[208]),(false,[2144])],0,10⟩
theorem f2436_children_r2_1_2_2_1_0_1_1 : frontier 4 2 f2436_state_r2_1_2_2_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_1 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_1_2_2_1_0_1_1]
  rfl
def f2436_state_r2_1_2_2_1_0_1_2 : CutState := ⟨11,[529,10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[146,1042]),(false,[]),(false,[578,1090]),(false,[140]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r2_1_2_2_1_0_1_2 : frontier 4 3 f2436_state_r2_1_2_2_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_2 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_1_0_1_2]
  rfl
def f2436_state_r2_1_2_2_1_0_1_3 : CutState := ⟨11,[1041,10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081,4129,8225]),(false,[138,522,1034]),(false,[146,530]),(false,[]),(false,[578,1090]),(false,[140]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r2_1_2_2_1_0_1_3 : frontier 4 3 f2436_state_r2_1_2_2_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_3 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_1_0_1_3]
  rfl
def f2436_state_r2_1_2_2_1_0_1_4 : CutState := ⟨11,[4113,10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,8225]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[]),(false,[194,1090]),(false,[140]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[352])],0,10⟩
theorem f2436_children_r2_1_2_2_1_0_1_4 : frontier 4 3 f2436_state_r2_1_2_2_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_4 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_2_1_0_1_4]
  rfl
def f2436_state_r2_1_2_2_1_0_1_5 : CutState := ⟨11,[10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[]),(false,[194,578,1090]),(false,[140]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_1_0_1_5 : frontier 4 1 f2436_state_r2_1_2_2_1_0_1_5 = [] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1_5 : cutEval 4 f2436_state_r2_1_2_2_1_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0_1_5]
  rfl
def f2436_state_r2_1_2_2_1_0_1 : CutState := ⟨12,[10256,6152,9220,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[]),(false,[194,578,1090]),(false,[140]),(false,[148,276]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_1_2_2_1_0_1 : frontier 4 1 f2436_state_r2_1_2_2_1_0_1 = [f2436_state_r2_1_2_2_1_0_1_0, f2436_state_r2_1_2_2_1_0_1_1, f2436_state_r2_1_2_2_1_0_1_2, f2436_state_r2_1_2_2_1_0_1_3, f2436_state_r2_1_2_2_1_0_1_4, f2436_state_r2_1_2_2_1_0_1_5] := by decide +kernel
theorem f2436_done_r2_1_2_2_1_0_1 : cutEval 4 f2436_state_r2_1_2_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_2_1_0_1]
  simp [f2436_done_r2_1_2_2_1_0_1_0, f2436_done_r2_1_2_2_1_0_1_1, f2436_done_r2_1_2_2_1_0_1_2, f2436_done_r2_1_2_2_1_0_1_3, f2436_done_r2_1_2_2_1_0_1_4, f2436_done_r2_1_2_2_1_0_1_5]
end ShanDenseSearch
