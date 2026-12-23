import WeightedAvoid
namespace ShanDenseSemantics.W2Deep193_3080_4616
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L0
private def base := [3080,4616] ++ paschPartialSeed [193]
private def w : List WKey := [(1, [273, 529, 1041, 2065, 4113, 8209]), (1, [289, 545, 1057, 2081, 4129, 8225]), (1, [8202, 8210, 292, 548, 1060, 2084, 4132]), (1, [274, 530, 1042, 2066, 4114, 8204, 8228]), (1, [546, 1058, 2082, 4130, 8226, 268, 276]), (1, [322, 578, 1090, 2114, 4162, 8258]), (1, [642, 4226, 324, 1092, 2116, 8260]), (1, [386, 1154, 2178, 8322, 580, 4164]), (1, [266, 290, 532, 1044, 2068, 4116, 8212]), (1, [388, 644, 1156, 2180, 4228, 8324]), (1, [328, 656, 1168, 2192, 4240, 8336, 352]), (1, [8264, 8272, 416, 672, 1184, 2208, 4256]), (1, [392, 400, 608, 1120, 2144, 4192, 8288]), (1, [8328, 336, 592, 1104, 2128, 4176, 8352])]
private theorem en : enoughAvoid [193] (base) [265, 8201] 1 w = true := by decide +kernel
private theorem cl : cliques (base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (base) ⊆ H) (hb : ∀ t ∈ ([265, 8201] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 1*v ≤ 14 at q
  omega
#print axioms cap
end L0
end ShanDenseSemantics.W2Deep193_3080_4616
