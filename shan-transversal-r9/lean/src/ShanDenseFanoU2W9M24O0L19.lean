import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_19 : CutState := ⟨20,[2576,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712]),(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,4113,8209]),(false,[161,4129,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[584,4168]),(false,[208,1104,4176,8272]),(false,[2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_19_exact :
    (ownerCutU2W9 24 0 2)[19]? = some state_u2snap24_0_19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_19 : cutAt 4 (ownerCutU2W9 24 0 2) 19 = false := by
  unfold cutAt
  rw [u2snap24_0_19_exact]
  change cutEval 4 state_u2snap24_0_19 = false
  decide +kernel
#print axioms cut_u2_24_0_19
end ShanDenseSearch
