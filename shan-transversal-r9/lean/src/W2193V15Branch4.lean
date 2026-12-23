import WeightedAvoid
namespace ShanDenseSemantics.PaschW2D193V15
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace B4
private def old := [3080,4624] ++ paschPartialSeed [193]
private def W : List WKey := [(2, [265, 521, 4105, 8201]), (1, [273, 1041, 2065, 8209]), (1, [1041, 1042, 1044, 1104, 1168]), (1, [2065, 2066, 2068, 2128, 2192]), (2, [289, 545, 1057, 2081, 4129, 8225]), (1, [522, 546, 276, 1044, 2068, 8212]), (1, [266, 522, 8202, 1060, 2084]), (1, [546, 1058, 2082, 268, 8204]), (1, [1058, 2082, 268, 524, 4108, 8204]), (2, [4162]), (1, [386, 642, 1154, 2178, 8322, 324, 8260]), (1, [386, 1154, 8322, 324, 1092, 8260, 4228]), (1, [386, 2178, 8322, 324, 2116, 8260, 4228]), (1, [386, 8322, 324, 580, 1092, 2116, 8260]), (1, [642, 644, 648, 672]), (1, [274, 1042, 2066, 8210, 4108, 4132]), (1, [273, 274, 276, 336, 400]), (1, [8209, 8210, 8212, 8272, 8336]), (1, [266, 8202, 548, 1060, 2084, 4132]), (1, [524, 548, 580, 644]), (1, [328, 584, 8264, 1184, 2208]), (1, [328, 8264, 672, 1184, 2208, 4256]), (1, [584, 400, 1168, 2192, 8336, 608]), (1, [392, 648, 4232, 8328, 1120, 2144]), (1, [392, 8328, 608, 1120, 2144]), (1, [4232, 336, 1104, 2128, 8272, 4256])]
private theorem c : enoughAvoid [193] (4162::old) [] 2 W = true := by decide +kernel
private theorem e : cliques (4162::old) (W.map Prod.snd) = true := by decide +kernel
theorem cap {H E : List Mask} {m v : Nat} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (4162::old) ⊆ H) (hb : ∀ t ∈ ([] : List Mask), t ∉ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs hb c e
  change 2*v ≤ 29 at z
  omega
#print axioms cap
end B4
end ShanDenseSemantics.PaschW2D193V15
