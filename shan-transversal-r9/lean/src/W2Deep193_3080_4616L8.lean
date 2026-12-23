import WeightedAvoid
namespace ShanDenseSemantics.W2Deep193_3080_4616
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L8
private def base := [3080,4616] ++ paschPartialSeed [193]
private def w : List WKey := [(4, [8201]), (4, [273, 529, 1041, 2065, 4113]), (4, [289, 545, 1057, 2081, 4129]), (4, [266, 274, 548, 1060, 2084, 4132, 8228]), (4, [530, 1042, 2066, 4114, 8210, 268, 292]), (1, [290, 546, 1058, 2068, 4116, 8212]), (1, [290, 546, 4130, 1044, 2068, 8212]), (2, [290, 1058, 2082, 8226, 532, 4116]), (1, [546, 1058, 2082, 4130, 276, 8212]), (1, [546, 2082, 276, 1044, 4116, 8212]), (2, [4130, 8226, 276, 532, 1044, 2068]), (4, [386, 8322, 580, 1092, 2116, 4164]), (4, [642, 1154, 2178, 4226, 324, 8260]), (4, [388, 644, 1156, 2180, 4228, 8324]), (4, [328, 336, 672, 1184, 2208, 4256, 8352]), (4, [392, 592, 1104, 2128, 4176, 8272, 416]), (4, [400, 656, 4240, 1120, 2144, 8288]), (4, [1168, 2192, 8336, 352, 608, 4192])]
private theorem en : enoughAvoid [193] (8201::base) [322, 578, 1090, 2114, 4162, 8258] 4 w = true := by decide +kernel
private theorem cl : cliques (8201::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (8201::base) ⊆ H) (hb : ∀ t ∈ ([322, 578, 1090, 2114, 4162, 8258] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 4*v ≤ 56 at q
  omega
#print axioms cap
end L8
end ShanDenseSemantics.W2Deep193_3080_4616
