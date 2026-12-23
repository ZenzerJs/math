import WeightedAvoid
namespace ShanDenseSemantics.W2Deep193_3080_4616
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L1
private def base := [3080,4616] ++ paschPartialSeed [193]
private def w : List WKey := [(3, [265]), (3, [529, 1041, 2065, 4113, 8209]), (3, [545, 1057, 2081, 4129, 8225]), (3, [8202, 8226, 276, 532, 1044, 2068, 4116]), (1, [274, 530, 1042, 4114, 8210, 2084]), (2, [530, 8210, 292, 1060, 2084, 4132]), (3, [290, 546, 1058, 2082, 4130, 8204, 8212]), (3, [322, 578, 1090, 2114, 4162, 8258]), (3, [386, 642, 1154, 2178, 4226, 8322]), (1, [274, 1042, 2066, 548, 4132, 8228]), (1, [274, 2066, 4114, 548, 1060, 8228]), (1, [1042, 2066, 4114, 292, 548, 8228]), (3, [388, 644, 1156, 2180, 4228, 8324]), (3, [8264, 8272, 416, 672, 1184, 2208, 4256]), (3, [8328, 336, 592, 1104, 2128, 4176, 8352]), (3, [400, 656, 1168, 2192, 4192, 8288]), (3, [4240, 8336, 352, 608, 1120, 2144])]
private theorem en : enoughAvoid [193] (265::base) [324, 580, 1092, 2116, 4164, 8260] 3 w = true := by decide +kernel
private theorem cl : cliques (265::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (265::base) ⊆ H) (hb : ∀ t ∈ ([324, 580, 1092, 2116, 4164, 8260] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 3*v ≤ 42 at q
  omega
#print axioms cap
end L1
end ShanDenseSemantics.W2Deep193_3080_4616
