import M2423Cut06Pin06_0
namespace ShanDenseSemantics.FanoMinus.M2423Cut06
open ShanDenseSearch M2523 M2423Literal
def st06_0_0_0 : CutState := ⟨12,[196, 1090, 2113, 7, 56, 12416, 5376, 10496, 9728, 6656, 1153, 2178, 3080],[(false, [4176, 8272]),
 (false, [4192, 8288]),
 (false, [265, 521, 4105, 8201]),
 (false, [266, 522, 4106, 8202]),
 (false, [273, 529, 4113, 8209]),
 (false, [289, 545, 4129, 8225]),
 (false, [274, 530, 4114, 8210]),
 (false, [290, 546, 4130, 8226]),
 (false, [268, 524, 4108, 8204]),
 (false, [328, 584, 4168, 8264]),
 (false, [276, 532, 1044, 2068, 4116, 8212]),
 (false, [292, 548, 1060, 2084, 4132, 8228])],0,11⟩
def st06_0_0_1 : CutState := ⟨12,[1090, 2113, 7, 56, 12416, 5376, 10496, 9728, 6656, 1153, 2178, 3080],[(false, [208, 4176, 8272]),
 (false, [224, 4192, 8288]),
 (false, [265, 521, 4105, 8201]),
 (false, [266, 522, 4106, 8202]),
 (false, [273, 529, 4113, 8209]),
 (false, [289, 545, 4129, 8225]),
 (false, [274, 530, 4114, 8210]),
 (false, [290, 546, 4130, 8226]),
 (false, [140, 268, 524, 4108, 8204]),
 (false, [200, 328, 584, 4168, 8264]),
 (false, [148, 276, 532, 1044, 2068, 4116, 8212]),
 (false, [164, 292, 548, 1060, 2084, 4132, 8228])],0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem c06_0_0 : turboFrontier 5 1 st06_0_0 = [st06_0_0_0,st06_0_0_1] := by decide +kernel
#print axioms c06_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut06
