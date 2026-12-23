import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block30
import F2436Rep10Block61
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10 : CutState := ⟨18,[7,56,73,896,3200,12416,5376],[(true,[2305,2306]),(true,[8449,8450,8452,8456,8464,8480]),(true,[2561,2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[10241,10242,10244,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,578,1090,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,580,1092,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,11⟩
theorem f2436_children_r10 : frontier 4 1 f2436_state_r10 = [f2436_state_r10_0, f2436_state_r10_1, f2436_state_r10_2] := by decide +kernel
theorem f2436_done_r10 : cutEval 4 f2436_state_r10 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10]
  simp [f2436_done_r10_0, f2436_done_r10_1, f2436_done_r10_2]
end ShanDenseSearch
