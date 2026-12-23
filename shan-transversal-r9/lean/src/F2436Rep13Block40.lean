import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_1_5 : CutState := ⟨15,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r13_1_1_5 : frontier 4 1 f2436_state_r13_1_1_5 = [] := by decide +kernel
theorem f2436_done_r13_1_1_5 : cutEval 4 f2436_state_r13_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_1_5]
  rfl
def f2436_state_r13_1_1 : CutState := ⟨16,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r13_1_1 : frontier 4 1 f2436_state_r13_1_1 = [f2436_state_r13_1_1_0, f2436_state_r13_1_1_1, f2436_state_r13_1_1_2, f2436_state_r13_1_1_3, f2436_state_r13_1_1_4, f2436_state_r13_1_1_5] := by decide +kernel
theorem f2436_done_r13_1_1 : cutEval 4 f2436_state_r13_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_1]
  simp [f2436_done_r13_1_1_0, f2436_done_r13_1_1_1, f2436_done_r13_1_1_2, f2436_done_r13_1_1_3, f2436_done_r13_1_1_4, f2436_done_r13_1_1_5]
def f2436_state_r13_1_2_0_0 : CutState := ⟨14,[4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_1_2_0_0 : frontier 4 6 f2436_state_r13_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_0 : cutEval 4 f2436_state_r13_1_2_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_1_2_0_0]
  rfl
def f2436_state_r13_1_2_0_1_0_0_0 : CutState := ⟨11,[145,6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,4129,8225]),(false,[138,522]),(false,[530,4114]),(false,[162,546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,8228]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r13_1_2_0_1_0_0_0 : frontier 4 3 f2436_state_r13_1_2_0_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_1_0_0_0 : cutEval 4 f2436_state_r13_1_2_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_0_1_0_0_0]
  rfl
def f2436_state_r13_1_2_0_1_0_0_1 : CutState := ⟨11,[273,6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,8212]),(false,[292,8228]),(false,[]),(false,[208,2128]),(false,[])],0,10⟩
theorem f2436_children_r13_1_2_0_1_0_0_1 : frontier 4 1 f2436_state_r13_1_2_0_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_1_0_0_1 : cutEval 4 f2436_state_r13_1_2_0_1_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_0_1_0_0_1]
  rfl
def f2436_state_r13_1_2_0_1_0_0_2 : CutState := ⟨11,[1041,6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129,8225]),(false,[138,522]),(false,[146,530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292]),(false,[]),(false,[208,336,2128]),(false,[352])],0,10⟩
theorem f2436_children_r13_1_2_0_1_0_0_2 : frontier 4 3 f2436_state_r13_1_2_0_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_1_0_0_2 : cutEval 4 f2436_state_r13_1_2_0_1_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_0_1_0_0_2]
  rfl
def f2436_state_r13_1_2_0_1_0_0_3 : CutState := ⟨11,[4113,6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522]),(false,[146,530]),(false,[162,4130]),(false,[4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336]),(false,[224,352])],0,10⟩
theorem f2436_children_r13_1_2_0_1_0_0_3 : frontier 4 3 f2436_state_r13_1_2_0_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_1_0_0_3 : cutEval 4 f2436_state_r13_1_2_0_1_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_0_1_0_0_3]
  rfl
def f2436_state_r13_1_2_0_1_0_0_4 : CutState := ⟨11,[8209,6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276]),(false,[164,292,8228]),(false,[]),(false,[208,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r13_1_2_0_1_0_0_4 : frontier 4 2 f2436_state_r13_1_2_0_1_0_0_4 = [] := by decide +kernel
theorem f2436_done_r13_1_2_0_1_0_0_4 : cutEval 4 f2436_state_r13_1_2_0_1_0_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_1_2_0_1_0_0_4]
  rfl
end ShanDenseSearch
