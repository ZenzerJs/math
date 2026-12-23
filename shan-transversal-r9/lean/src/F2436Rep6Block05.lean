import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_0_4_0_2 : CutState := ⟨13,[6176,9217,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r6_0_0_4_0_2 : frontier 4 1 f2436_state_r6_0_0_4_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_0_2 : cutEval 4 f2436_state_r6_0_0_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_0_2]
  rfl
def f2436_state_r6_0_0_4_0_3 : CutState := ⟨13,[9217,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_0_4_0_3 : frontier 4 1 f2436_state_r6_0_0_4_0_3 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_0_3 : cutEval 4 f2436_state_r6_0_0_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_0_3]
  rfl
def f2436_state_r6_0_0_4_0 : CutState := ⟨14,[9217,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_0_4_0 : frontier 4 1 f2436_state_r6_0_0_4_0 = [f2436_state_r6_0_0_4_0_0, f2436_state_r6_0_0_4_0_1, f2436_state_r6_0_0_4_0_2, f2436_state_r6_0_0_4_0_3] := by decide +kernel
theorem f2436_done_r6_0_0_4_0 : cutEval 4 f2436_state_r6_0_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_0]
  simp [f2436_done_r6_0_0_4_0_0, f2436_done_r6_0_0_4_0_1, f2436_done_r6_0_0_4_0_2, f2436_done_r6_0_0_4_0_3]
def f2436_state_r6_0_0_4_1 : CutState := ⟨14,[9218,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[162,290,4130]),(false,[194,322,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_0_4_1 : frontier 4 1 f2436_state_r6_0_0_4_1 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_1 : cutEval 4 f2436_state_r6_0_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_1]
  rfl
def f2436_state_r6_0_0_4_2 : CutState := ⟨14,[9220,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_0_4_2 : frontier 4 6 f2436_state_r6_0_0_4_2 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_2 : cutEval 4 f2436_state_r6_0_0_4_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_0_4_2]
  rfl
def f2436_state_r6_0_0_4_3 : CutState := ⟨14,[9224,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r6_0_0_4_3 : frontier 4 4 f2436_state_r6_0_0_4_3 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_3 : cutEval 4 f2436_state_r6_0_0_4_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_0_4_3]
  rfl
def f2436_state_r6_0_0_4_4 : CutState := ⟨14,[9232,8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r6_0_0_4_4 : frontier 4 1 f2436_state_r6_0_0_4_4 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_4 : cutEval 4 f2436_state_r6_0_0_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_4]
  rfl
def f2436_state_r6_0_0_4_5 : CutState := ⟨14,[8736,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,11⟩
theorem f2436_children_r6_0_0_4_5 : frontier 4 1 f2436_state_r6_0_0_4_5 = [] := by decide +kernel
theorem f2436_done_r6_0_0_4_5 : cutEval 4 f2436_state_r6_0_0_4_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_4_5]
  rfl
end ShanDenseSearch
