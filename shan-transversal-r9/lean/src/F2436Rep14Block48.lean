import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block46
import F2436Rep14Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_1_0_2 : CutState := ⟨13,[8720,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_0_2 : frontier 4 4 f2436_state_r14_1_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_2 : cutEval 4 f2436_state_r14_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_2]
  rfl
def f2436_state_r14_1_2_1_0_3 : CutState := ⟨13,[8736,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_1_2_1_0_3 : frontier 4 4 f2436_state_r14_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_3 : cutEval 4 f2436_state_r14_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_3]
  rfl
def f2436_state_r14_1_2_1_0_4 : CutState := ⟨13,[4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_2_1_0_4 : frontier 4 1 f2436_state_r14_1_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_4 : cutEval 4 f2436_state_r14_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_4]
  rfl
def f2436_state_r14_1_2_1_0 : CutState := ⟨14,[4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_2_1_0 : frontier 4 1 f2436_state_r14_1_2_1_0 = [f2436_state_r14_1_2_1_0_0, f2436_state_r14_1_2_1_0_1, f2436_state_r14_1_2_1_0_2, f2436_state_r14_1_2_1_0_3, f2436_state_r14_1_2_1_0_4] := by decide +kernel
theorem f2436_done_r14_1_2_1_0 : cutEval 4 f2436_state_r14_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0]
  simp [f2436_done_r14_1_2_1_0_0, f2436_done_r14_1_2_1_0_1, f2436_done_r14_1_2_1_0_2, f2436_done_r14_1_2_1_0_3, f2436_done_r14_1_2_1_0_4]
def f2436_state_r14_1_2_1_1_0_0 : CutState := ⟨12,[10244,8705,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[8210]),(false,[8226]),(false,[8258]),(false,[140,4108]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_1_2_1_1_0_0 : frontier 4 4 f2436_state_r14_1_2_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_0_0 : cutEval 4 f2436_state_r14_1_2_1_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_1_0_0]
  rfl
def f2436_state_r14_1_2_1_1_0_1 : CutState := ⟨12,[10256,8705,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[146,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,4116]),(false,[2084]),(false,[]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_2_1_1_0_1 : frontier 4 2 f2436_state_r14_1_2_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_0_1 : cutEval 4 f2436_state_r14_1_2_1_1_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_2_1_1_0_1]
  rfl
def f2436_state_r14_1_2_1_1_0_2 : CutState := ⟨12,[10272,8705,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138]),(false,[8210]),(false,[162,1058]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,4132]),(false,[]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_1_2_1_1_0_2 : frontier 4 3 f2436_state_r14_1_2_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_0_2 : cutEval 4 f2436_state_r14_1_2_1_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_1_0_2]
  rfl
def f2436_state_r14_1_2_1_1_0_3 : CutState := ⟨12,[8705,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_1_0_3 : frontier 4 1 f2436_state_r14_1_2_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_0_3 : cutEval 4 f2436_state_r14_1_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_0_3]
  rfl
end ShanDenseSearch
