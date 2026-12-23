import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_14 : CutState := ⟨20,[2592,1552,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712]),(true,[9217,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10244,10248,10256]),(false,[137,521,1033,4105,8201]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,8260]),(false,[584,4168]),(false,[2128,4176]),(false,[224,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_14_exact :
    (ownerCutU2W9 24 0 2)[14]? = some state_u2snap24_0_14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_14 : cutAt 4 (ownerCutU2W9 24 0 2) 14 = false := by
  unfold cutAt
  rw [u2snap24_0_14_exact]
  change cutEval 4 state_u2snap24_0_14 = false
  decide +kernel
#print axioms cut_u2_24_0_14
end ShanDenseSearch
