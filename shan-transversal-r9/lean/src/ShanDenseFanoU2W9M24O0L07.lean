import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_7 : CutState := ⟨20,[2564,1544,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4624,4640]),(true,[8705,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[137,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[]),(false,[138,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,8260]),(false,[200,328,2120,4168,8264]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_7_exact :
    (ownerCutU2W9 24 0 2)[7]? = some state_u2snap24_0_7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_7 : cutAt 4 (ownerCutU2W9 24 0 2) 7 = false := by
  unfold cutAt
  rw [u2snap24_0_7_exact]
  change cutEval 4 state_u2snap24_0_7 = false
  decide +kernel
#print axioms cut_u2_24_0_7
end ShanDenseSearch
