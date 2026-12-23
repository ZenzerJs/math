import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block95
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_3 : CutState := ⟨16,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r3_1_3 : frontier 4 1 f2436_state_r3_1_3 = [f2436_state_r3_1_3_0, f2436_state_r3_1_3_1, f2436_state_r3_1_3_2] := by decide +kernel
theorem f2436_done_r3_1_3 : cutEval 4 f2436_state_r3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_3]
  simp [f2436_done_r3_1_3_0, f2436_done_r3_1_3_1, f2436_done_r3_1_3_2]
def f2436_state_r3_1_4_0_0 : CutState := ⟨14,[8706,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_4_0_0 : frontier 4 1 f2436_state_r3_1_4_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_0 : cutEval 4 f2436_state_r3_1_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_0]
  rfl
def f2436_state_r3_1_4_0_1_0 : CutState := ⟨13,[6148,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036]),(false,[148,276]),(false,[164]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_1_4_0_1_0 : frontier 4 1 f2436_state_r3_1_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_0 : cutEval 4 f2436_state_r3_1_4_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_0]
  rfl
def f2436_state_r3_1_4_0_1_1 : CutState := ⟨13,[6152,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_1_4_0_1_1 : frontier 4 5 f2436_state_r3_1_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_1 : cutEval 4 f2436_state_r3_1_4_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_1_4_0_1_1]
  rfl
def f2436_state_r3_1_4_0_1_2_0 : CutState := ⟨12,[10241,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],0,11⟩
theorem f2436_children_r3_1_4_0_1_2_0 : frontier 4 4 f2436_state_r3_1_4_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_0 : cutEval 4 f2436_state_r3_1_4_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_4_0_1_2_0]
  rfl
def f2436_state_r3_1_4_0_1_2_1_0 : CutState := ⟨11,[145,10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[1057,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[]),(false,[1090]),(false,[140,268,1036,4108]),(false,[276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r3_1_4_0_1_2_1_0 : frontier 4 1 f2436_state_r3_1_4_0_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1_0 : cutEval 4 f2436_state_r3_1_4_0_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_2_1_0]
  rfl
def f2436_state_r3_1_4_0_1_2_1_1 : CutState := ⟨11,[273,10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,522,1034]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[8272]),(false,[2144])],0,10⟩
theorem f2436_children_r3_1_4_0_1_2_1_1 : frontier 4 4 f2436_state_r3_1_4_0_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1_1 : cutEval 4 f2436_state_r3_1_4_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_4_0_1_2_1_1]
  rfl
def f2436_state_r3_1_4_0_1_2_1_2 : CutState := ⟨11,[1041,10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,2084]),(false,[2116]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r3_1_4_0_1_2_1_2 : frontier 4 3 f2436_state_r3_1_4_0_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1_2 : cutEval 4 f2436_state_r3_1_4_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_4_0_1_2_1_2]
  rfl
end ShanDenseSearch
