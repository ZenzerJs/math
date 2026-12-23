import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block65
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_2_2_0_1_1_2 : CutState := ⟨11,[529,10272,6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[522,1034]),(false,[8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[]),(false,[276,2068]),(false,[164,292]),(false,[324]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r0_1_2_2_0_1_1_2 : frontier 4 3 f2436_state_r0_1_2_2_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_1_2 : cutEval 4 f2436_state_r0_1_2_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_2_2_0_1_1_2]
  rfl
def f2436_state_r0_1_2_2_0_1_1_3 : CutState := ⟨11,[2065,10272,6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[522,1034]),(false,[8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,1036]),(false,[276]),(false,[164,292,4132]),(false,[324]),(false,[336]),(false,[352])],0,10⟩
theorem f2436_children_r0_1_2_2_0_1_1_3 : frontier 4 4 f2436_state_r0_1_2_2_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_1_3 : cutEval 4 f2436_state_r0_1_2_2_0_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_2_0_1_1_3]
  rfl
def f2436_state_r0_1_2_2_0_1_1_4 : CutState := ⟨11,[4113,10272,6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140]),(false,[276,2068]),(false,[164,292,4132]),(false,[324]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r0_1_2_2_0_1_1_4 : frontier 4 3 f2436_state_r0_1_2_2_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_1_4 : cutEval 4 f2436_state_r0_1_2_2_0_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_2_2_0_1_1_4]
  rfl
def f2436_state_r0_1_2_2_0_1_1_5 : CutState := ⟨11,[10272,6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[138,522,1034]),(false,[8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,1036]),(false,[276,2068]),(false,[164,292,4132]),(false,[324]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_1_2_2_0_1_1_5 : frontier 4 4 f2436_state_r0_1_2_2_0_1_1_5 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_1_5 : cutEval 4 f2436_state_r0_1_2_2_0_1_1_5 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_2_2_0_1_1_5]
  rfl
def f2436_state_r0_1_2_2_0_1_1 : CutState := ⟨12,[10272,6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545,4129]),(false,[138,522,1034]),(false,[8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,1036]),(false,[276,2068]),(false,[164,292,4132]),(false,[324]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_1_2_2_0_1_1 : frontier 4 1 f2436_state_r0_1_2_2_0_1_1 = [f2436_state_r0_1_2_2_0_1_1_0, f2436_state_r0_1_2_2_0_1_1_1, f2436_state_r0_1_2_2_0_1_1_2, f2436_state_r0_1_2_2_0_1_1_3, f2436_state_r0_1_2_2_0_1_1_4, f2436_state_r0_1_2_2_0_1_1_5] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_1 : cutEval 4 f2436_state_r0_1_2_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_0_1_1]
  simp [f2436_done_r0_1_2_2_0_1_1_0, f2436_done_r0_1_2_2_0_1_1_1, f2436_done_r0_1_2_2_0_1_1_2, f2436_done_r0_1_2_2_0_1_1_3, f2436_done_r0_1_2_2_0_1_1_4, f2436_done_r0_1_2_2_0_1_1_5]
def f2436_state_r0_1_2_2_0_1_2 : CutState := ⟨12,[6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_2_2_0_1_2 : frontier 4 1 f2436_state_r0_1_2_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1_2 : cutEval 4 f2436_state_r0_1_2_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_0_1_2]
  rfl
def f2436_state_r0_1_2_2_0_1 : CutState := ⟨13,[6152,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_2_2_0_1 : frontier 4 1 f2436_state_r0_1_2_2_0_1 = [f2436_state_r0_1_2_2_0_1_0, f2436_state_r0_1_2_2_0_1_1, f2436_state_r0_1_2_2_0_1_2] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_1 : cutEval 4 f2436_state_r0_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_0_1]
  simp [f2436_done_r0_1_2_2_0_1_0, f2436_done_r0_1_2_2_0_1_1, f2436_done_r0_1_2_2_0_1_2]
def f2436_state_r0_1_2_2_0_2_0_0 : CutState := ⟨11,[145,10272,6160,9217,8708,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,4129]),(false,[138,1034,4106]),(false,[8210]),(false,[546]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[324]),(false,[336,8272]),(false,[352])],0,10⟩
theorem f2436_children_r0_1_2_2_0_2_0_0 : frontier 4 2 f2436_state_r0_1_2_2_0_2_0_0 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_0_2_0_0 : cutEval 4 f2436_state_r0_1_2_2_0_2_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_2_2_0_2_0_0]
  rfl
end ShanDenseSearch
