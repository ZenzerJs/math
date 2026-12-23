import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block40
import F2436Rep14Block41
import F2436Rep14Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_0_1_2_1_2 : CutState := ⟨12,[10272,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,1057]),(false,[138,4106,8202]),(false,[]),(false,[1058]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_1_0_1_2_1_2 : frontier 4 1 f2436_state_r14_1_0_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_2 : cutEval 4 f2436_state_r14_1_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_1_2]
  rfl
def f2436_state_r14_1_0_1_2_1_3 : CutState := ⟨12,[8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_0_1_2_1_3 : frontier 4 1 f2436_state_r14_1_0_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_3 : cutEval 4 f2436_state_r14_1_0_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_1_3]
  rfl
def f2436_state_r14_1_0_1_2_1 : CutState := ⟨13,[8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_0_1_2_1 : frontier 4 1 f2436_state_r14_1_0_1_2_1 = [f2436_state_r14_1_0_1_2_1_0, f2436_state_r14_1_0_1_2_1_1, f2436_state_r14_1_0_1_2_1_2, f2436_state_r14_1_0_1_2_1_3] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1 : cutEval 4 f2436_state_r14_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_1]
  simp [f2436_done_r14_1_0_1_2_1_0, f2436_done_r14_1_0_1_2_1_1, f2436_done_r14_1_0_1_2_1_2, f2436_done_r14_1_0_1_2_1_3]
def f2436_state_r14_1_0_1_2_2 : CutState := ⟨13,[8720,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_1_0_1_2_2 : frontier 4 5 f2436_state_r14_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_2 : cutEval 4 f2436_state_r14_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_1_0_1_2_2]
  rfl
def f2436_state_r14_1_0_1_2_3 : CutState := ⟨13,[4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_0_1_2_3 : frontier 4 1 f2436_state_r14_1_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_3 : cutEval 4 f2436_state_r14_1_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_3]
  rfl
def f2436_state_r14_1_0_1_2 : CutState := ⟨14,[4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_0_1_2 : frontier 4 1 f2436_state_r14_1_0_1_2 = [f2436_state_r14_1_0_1_2_0, f2436_state_r14_1_0_1_2_1, f2436_state_r14_1_0_1_2_2, f2436_state_r14_1_0_1_2_3] := by decide +kernel
theorem f2436_done_r14_1_0_1_2 : cutEval 4 f2436_state_r14_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2]
  simp [f2436_done_r14_1_0_1_2_0, f2436_done_r14_1_0_1_2_1, f2436_done_r14_1_0_1_2_2, f2436_done_r14_1_0_1_2_3]
def f2436_state_r14_1_0_1_3 : CutState := ⟨14,[1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r14_1_0_1_3 : frontier 4 1 f2436_state_r14_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_3 : cutEval 4 f2436_state_r14_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_3]
  rfl
def f2436_state_r14_1_0_1 : CutState := ⟨15,[1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624,4640]),(true,[8706,8708,8720,8736]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r14_1_0_1 : frontier 4 1 f2436_state_r14_1_0_1 = [f2436_state_r14_1_0_1_0, f2436_state_r14_1_0_1_1, f2436_state_r14_1_0_1_2, f2436_state_r14_1_0_1_3] := by decide +kernel
theorem f2436_done_r14_1_0_1 : cutEval 4 f2436_state_r14_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1]
  simp [f2436_done_r14_1_0_1_0, f2436_done_r14_1_0_1_1, f2436_done_r14_1_0_1_2, f2436_done_r14_1_0_1_3]
end ShanDenseSearch
