import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_0_0_1 : CutState := ⟨13,[6160,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,8212]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r2_1_2_0_0_1 : frontier 4 6 f2436_state_r2_1_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_1 : cutEval 4 f2436_state_r2_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_1_2_0_0_1]
  rfl
def f2436_state_r2_1_2_0_0_2 : CutState := ⟨13,[6176,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,8228]),(false,[]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r2_1_2_0_0_2 : frontier 4 6 f2436_state_r2_1_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_2 : cutEval 4 f2436_state_r2_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_1_2_0_0_2]
  rfl
def f2436_state_r2_1_2_0_0_3 : CutState := ⟨13,[9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_0_0_3 : frontier 4 1 f2436_state_r2_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_3 : cutEval 4 f2436_state_r2_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_0_3]
  rfl
def f2436_state_r2_1_2_0_0 : CutState := ⟨14,[9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_0_0 : frontier 4 1 f2436_state_r2_1_2_0_0 = [f2436_state_r2_1_2_0_0_0, f2436_state_r2_1_2_0_0_1, f2436_state_r2_1_2_0_0_2, f2436_state_r2_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r2_1_2_0_0 : cutEval 4 f2436_state_r2_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_0]
  simp [f2436_done_r2_1_2_0_0_0, f2436_done_r2_1_2_0_0_1, f2436_done_r2_1_2_0_0_2, f2436_done_r2_1_2_0_0_3]
def f2436_state_r2_1_2_0_1 : CutState := ⟨14,[9218,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[194,578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_0_1 : frontier 4 3 f2436_state_r2_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_1 : cutEval 4 f2436_state_r2_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_0_1]
  rfl
def f2436_state_r2_1_2_0_2 : CutState := ⟨14,[9232,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10241,10244,10272]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[194,578,1090,4162]),(false,[524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292,8228]),(false,[2116,4164]),(false,[208,336,2128]),(false,[352,1120,8288])],2,11⟩
theorem f2436_children_r2_1_2_0_2 : frontier 4 6 f2436_state_r2_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_2 : cutEval 4 f2436_state_r2_1_2_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_1_2_0_2]
  rfl
def f2436_state_r2_1_2_0_3 : CutState := ⟨14,[9248,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[194,578,1090,4162]),(false,[524,1036,2060,4108]),(false,[276,8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r2_1_2_0_3 : frontier 4 6 f2436_state_r2_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_3 : cutEval 4 f2436_state_r2_1_2_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_1_2_0_3]
  rfl
def f2436_state_r2_1_2_0_4 : CutState := ⟨14,[4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_1_2_0_4 : frontier 4 1 f2436_state_r2_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_4 : cutEval 4 f2436_state_r2_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_4]
  rfl
end ShanDenseSearch
