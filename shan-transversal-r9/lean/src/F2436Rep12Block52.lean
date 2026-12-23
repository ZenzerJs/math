import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_2_0_1_0 : CutState := ⟨13,[6152,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_1_2_0_1_0 : frontier 4 1 f2436_state_r12_1_2_0_1_0 = [f2436_state_r12_1_2_0_1_0_0, f2436_state_r12_1_2_0_1_0_1, f2436_state_r12_1_2_0_1_0_2, f2436_state_r12_1_2_0_1_0_3] := by decide +kernel
theorem f2436_done_r12_1_2_0_1_0 : cutEval 4 f2436_state_r12_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_0_1_0]
  simp [f2436_done_r12_1_2_0_1_0_0, f2436_done_r12_1_2_0_1_0_1, f2436_done_r12_1_2_0_1_0_2, f2436_done_r12_1_2_0_1_0_3]
def f2436_state_r12_1_2_0_1_1 : CutState := ⟨13,[6160,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[164,292,2084]),(false,[2116]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r12_1_2_0_1_1 : frontier 4 5 f2436_state_r12_1_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r12_1_2_0_1_1 : cutEval 4 f2436_state_r12_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_1_2_0_1_1]
  rfl
def f2436_state_r12_1_2_0_1_2 : CutState := ⟨13,[6176,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[164,292,8228]),(false,[2116]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_1_2_0_1_2 : frontier 4 5 f2436_state_r12_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r12_1_2_0_1_2 : cutEval 4 f2436_state_r12_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_1_2_0_1_2]
  rfl
def f2436_state_r12_1_2_0_1_3 : CutState := ⟨13,[4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_1_2_0_1_3 : frontier 4 1 f2436_state_r12_1_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r12_1_2_0_1_3 : cutEval 4 f2436_state_r12_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_0_1_3]
  rfl
def f2436_state_r12_1_2_0_1 : CutState := ⟨14,[4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_1_2_0_1 : frontier 4 1 f2436_state_r12_1_2_0_1 = [f2436_state_r12_1_2_0_1_0, f2436_state_r12_1_2_0_1_1, f2436_state_r12_1_2_0_1_2, f2436_state_r12_1_2_0_1_3] := by decide +kernel
theorem f2436_done_r12_1_2_0_1 : cutEval 4 f2436_state_r12_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_0_1]
  simp [f2436_done_r12_1_2_0_1_0, f2436_done_r12_1_2_0_1_1, f2436_done_r12_1_2_0_1_2, f2436_done_r12_1_2_0_1_3]
def f2436_state_r12_1_2_0_2 : CutState := ⟨14,[4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r12_1_2_0_2 : frontier 4 3 f2436_state_r12_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r12_1_2_0_2 : cutEval 4 f2436_state_r12_1_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_0_2]
  rfl
def f2436_state_r12_1_2_0_3 : CutState := ⟨14,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_1_2_0_3 : frontier 4 1 f2436_state_r12_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r12_1_2_0_3 : cutEval 4 f2436_state_r12_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_0_3]
  rfl
def f2436_state_r12_1_2_0 : CutState := ⟨15,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_1_2_0 : frontier 4 1 f2436_state_r12_1_2_0 = [f2436_state_r12_1_2_0_0, f2436_state_r12_1_2_0_1, f2436_state_r12_1_2_0_2, f2436_state_r12_1_2_0_3] := by decide +kernel
theorem f2436_done_r12_1_2_0 : cutEval 4 f2436_state_r12_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_0]
  simp [f2436_done_r12_1_2_0_0, f2436_done_r12_1_2_0_1, f2436_done_r12_1_2_0_2, f2436_done_r12_1_2_0_3]
end ShanDenseSearch
