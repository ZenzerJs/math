import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_0_2_2_0 : CutState := ⟨13,[6148,9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274]),(false,[162,290]),(false,[322]),(false,[140,268]),(false,[532]),(false,[548]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_0_0_2_2_0 : frontier 4 2 f2436_state_r6_0_0_2_2_0 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_0 : cutEval 4 f2436_state_r6_0_0_2_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_0_2_2_0]
  rfl
def f2436_state_r6_0_0_2_2_1_0 : CutState := ⟨12,[10256,6152,9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274,1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,268]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r6_0_0_2_2_1_0 : frontier 4 3 f2436_state_r6_0_0_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_1_0 : cutEval 4 f2436_state_r6_0_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_0_2_2_1_0]
  rfl
def f2436_state_r6_0_0_2_2_1_1 : CutState := ⟨12,[10272,6152,9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034]),(false,[274,8210]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r6_0_0_2_2_1_1 : frontier 4 3 f2436_state_r6_0_0_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_1_1 : cutEval 4 f2436_state_r6_0_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_0_2_2_1_1]
  rfl
def f2436_state_r6_0_0_2_2_1_2 : CutState := ⟨12,[6152,9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_0_2_2_1_2 : frontier 4 1 f2436_state_r6_0_0_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_1_2 : cutEval 4 f2436_state_r6_0_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_2_2_1_2]
  rfl
def f2436_state_r6_0_0_2_2_1 : CutState := ⟨13,[6152,9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_0_2_2_1 : frontier 4 1 f2436_state_r6_0_0_2_2_1 = [f2436_state_r6_0_0_2_2_1_0, f2436_state_r6_0_0_2_2_1_1, f2436_state_r6_0_0_2_2_1_2] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_1 : cutEval 4 f2436_state_r6_0_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_2_2_1]
  simp [f2436_done_r6_0_0_2_2_1_0, f2436_done_r6_0_0_2_2_1_1, f2436_done_r6_0_0_2_2_1_2]
def f2436_state_r6_0_0_2_2_2 : CutState := ⟨13,[9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_0_2_2_2 : frontier 4 1 f2436_state_r6_0_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_2_2 : cutEval 4 f2436_state_r6_0_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_2_2_2]
  rfl
def f2436_state_r6_0_0_2_2 : CutState := ⟨14,[9220,8712,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_0_2_2 : frontier 4 1 f2436_state_r6_0_0_2_2 = [f2436_state_r6_0_0_2_2_0, f2436_state_r6_0_0_2_2_1, f2436_state_r6_0_0_2_2_2] := by decide +kernel
theorem f2436_done_r6_0_0_2_2 : cutEval 4 f2436_state_r6_0_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_0_2_2]
  simp [f2436_done_r6_0_0_2_2_0, f2436_done_r6_0_0_2_2_1, f2436_done_r6_0_0_2_2_2]
def f2436_state_r6_0_0_2_3 : CutState := ⟨14,[9232,8712,2562,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[592]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_0_2_3 : frontier 4 2 f2436_state_r6_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r6_0_0_2_3 : cutEval 4 f2436_state_r6_0_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_0_2_3]
  rfl
end ShanDenseSearch
