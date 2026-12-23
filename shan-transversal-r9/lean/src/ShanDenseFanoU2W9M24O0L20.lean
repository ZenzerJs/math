import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_20 : CutState := ⟨20,[1568,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4624]),(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[200,584,1096,4168,8264]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_20_exact :
    (ownerCutU2W9 24 0 2)[20]? = some state_u2snap24_0_20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_20 : cutAt 4 (ownerCutU2W9 24 0 2) 20 = false := by
  unfold cutAt
  rw [u2snap24_0_20_exact]
  change cutEval 4 state_u2snap24_0_20 = false
  decide +kernel
#print axioms cut_u2_24_0_20
end ShanDenseSearch
