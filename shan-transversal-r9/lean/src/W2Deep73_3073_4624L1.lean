import WeightedAvoid
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L1
private def base := [3073,4624] ++ paschPartialSeed [73]
private def w : List WKey := [(4, [273, 8209]), (4, [289, 545, 4129, 8225]), (4, [385, 8321, 580, 1092, 2116, 4164]), (4, [522, 1034, 2058, 4106, 8202]), (2, [1042, 1044, 1104, 1168]), (2, [1042, 1044, 1104, 416, 672, 4256]), (2, [2066, 2068, 2128, 2192]), (2, [2066, 2068, 2128, 416, 672, 4256]), (2, [546, 1058, 2082, 4130, 8226, 388]), (2, [8226, 1168, 2192, 8288]), (4, [322]), (1, [642, 1154, 2178, 4226, 276, 292]), (3, [642, 1154, 2178, 4226, 8212, 8260]), (4, [268, 524, 1036, 2060, 4108]), (1, [276, 8212, 672, 1184, 2208, 4256]), (2, [546, 1058, 2082, 4130, 276, 388, 400]), (3, [8322, 292, 548, 1060, 2084, 4132]), (1, [8260, 8272, 8288]), (1, [8210, 8322, 548, 1060, 2084, 4132, 8336]), (3, [400, 8336, 608, 1120, 2144, 4192]), (1, [608, 1120, 2144, 4192, 8288]), (3, [8210, 8212, 8272, 672, 1184, 2208, 4256])]
private theorem en : enoughAvoid [73] (322::base) [392, 648, 1160, 2184, 4232, 8328] 4 w = true := by decide +kernel
private theorem cl : cliques (322::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (322::base) ⊆ H) (hb : ∀ t ∈ ([392, 648, 1160, 2184, 4232, 8328] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 4*v ≤ 55 at q
  omega
#print axioms cap
end L1
end ShanDenseSemantics.W2Deep73_3073_4624
