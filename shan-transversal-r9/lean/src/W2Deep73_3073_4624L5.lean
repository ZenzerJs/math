import WeightedAvoid
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L5
private def base := [3073,4624] ++ paschPartialSeed [73]
private def w : List WKey := [(1, [273, 274, 276, 336, 1184]), (1, [273, 274, 1060, 1184]), (1, [8209, 8210, 8212, 8272, 2208]), (1, [8209, 8210, 2084, 2208]), (2, [289, 545, 4129, 8225]), (2, [641, 4225, 324, 1092, 2116, 8260]), (2, [266, 522, 1034, 2058, 8202]), (2, [290, 1058, 2082, 8226, 4228]), (2, [4162]), (2, [386, 1154, 2178, 8322, 548, 580]), (2, [268, 524, 1036, 2060, 4108, 8204]), (1, [1042, 2066, 292, 548, 4132, 8228]), (1, [642, 292, 1060, 2084, 8228]), (1, [548, 4132, 400, 1168, 2192, 8336]), (1, [546, 548, 400, 1168, 2192, 8336, 608]), (2, [352, 608, 1120, 2144, 8288]), (1, [546, 642, 276, 1044, 2068, 8212, 672]), (1, [336, 1104, 2128, 8272, 672, 4256]), (1, [1042, 1044, 1104, 416, 672, 4256, 8352]), (1, [2066, 2068, 2128, 416, 672, 4256, 8352])]
private theorem en : enoughAvoid [73] (4162::base) [392, 648, 1160, 2184, 4232, 8328] 2 w = true := by decide +kernel
private theorem cl : cliques (4162::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (4162::base) ⊆ H) (hb : ∀ t ∈ ([392, 648, 1160, 2184, 4232, 8328] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 2*v ≤ 28 at q
  omega
#print axioms cap
end L5
end ShanDenseSemantics.W2Deep73_3073_4624
