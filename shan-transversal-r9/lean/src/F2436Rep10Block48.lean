import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_2_2_1_1_1_3 : CutState := ⟨11,[1041,10256,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[]),(false,[])],0,10⟩
theorem f2436_children_r10_1_2_2_1_1_1_3 : frontier 4 1 f2436_state_r10_1_2_2_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_1_3 : cutEval 4 f2436_state_r10_1_2_2_1_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_1_1_3]
  rfl
def f2436_state_r10_1_2_2_1_1_1_4 : CutState := ⟨11,[4113,10256,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,2081,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148]),(false,[2084]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r10_1_2_2_1_1_1_4 : frontier 4 3 f2436_state_r10_1_2_2_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_1_4 : cutEval 4 f2436_state_r10_1_2_2_1_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_2_2_1_1_1_4]
  rfl
def f2436_state_r10_1_2_2_1_1_1_5 : CutState := ⟨11,[10256,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[2084]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_1_1_1_5 : frontier 4 1 f2436_state_r10_1_2_2_1_1_1_5 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_1_5 : cutEval 4 f2436_state_r10_1_2_2_1_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_1_1_5]
  rfl
def f2436_state_r10_1_2_2_1_1_1 : CutState := ⟨12,[10256,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[2084]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_1_1_1 : frontier 4 1 f2436_state_r10_1_2_2_1_1_1 = [f2436_state_r10_1_2_2_1_1_1_0, f2436_state_r10_1_2_2_1_1_1_1, f2436_state_r10_1_2_2_1_1_1_2, f2436_state_r10_1_2_2_1_1_1_3, f2436_state_r10_1_2_2_1_1_1_4, f2436_state_r10_1_2_2_1_1_1_5] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_1 : cutEval 4 f2436_state_r10_1_2_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_1_1]
  simp [f2436_done_r10_1_2_2_1_1_1_0, f2436_done_r10_1_2_2_1_1_1_1, f2436_done_r10_1_2_2_1_1_1_2, f2436_done_r10_1_2_2_1_1_1_3, f2436_done_r10_1_2_2_1_1_1_4, f2436_done_r10_1_2_2_1_1_1_5]
def f2436_state_r10_1_2_2_1_1_2 : CutState := ⟨12,[10272,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[1058]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r10_1_2_2_1_1_2 : frontier 4 4 f2436_state_r10_1_2_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_2 : cutEval 4 f2436_state_r10_1_2_2_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_2_2_1_1_2]
  rfl
def f2436_state_r10_1_2_2_1_1_3 : CutState := ⟨12,[8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_1_2_2_1_1_3 : frontier 4 1 f2436_state_r10_1_2_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1_3 : cutEval 4 f2436_state_r10_1_2_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_1_3]
  rfl
def f2436_state_r10_1_2_2_1_1 : CutState := ⟨13,[8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_1_2_2_1_1 : frontier 4 1 f2436_state_r10_1_2_2_1_1 = [f2436_state_r10_1_2_2_1_1_0, f2436_state_r10_1_2_2_1_1_1, f2436_state_r10_1_2_2_1_1_2, f2436_state_r10_1_2_2_1_1_3] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_1 : cutEval 4 f2436_state_r10_1_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_1]
  simp [f2436_done_r10_1_2_2_1_1_0, f2436_done_r10_1_2_2_1_1_1, f2436_done_r10_1_2_2_1_1_2, f2436_done_r10_1_2_2_1_1_3]
def f2436_state_r10_1_2_2_1_2 : CutState := ⟨13,[8720,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r10_1_2_2_1_2 : frontier 4 1 f2436_state_r10_1_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_1_2 : cutEval 4 f2436_state_r10_1_2_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_1_2]
  rfl
end ShanDenseSearch
