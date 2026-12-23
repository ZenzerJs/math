import WeightedAvoid
namespace ShanDenseSemantics.PaschW2D193V15
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace B3
private def old := [3080,4624] ++ paschPartialSeed [193]
private def W : List WKey := [(1, [265, 521, 4105, 8201]), (1, [521, 522, 524, 584, 648]), (1, [4105, 4106, 4108, 4168, 4232]), (2, [273, 1041, 2065, 8209]), (2, [289, 545, 1057, 2081, 4129, 8225]), (1, [1042, 1058, 268, 524, 4108, 8204]), (1, [274, 1042, 8210, 548, 4132]), (1, [546, 1058, 4130, 276, 8212]), (1, [546, 4130, 276, 1044, 2068, 8212]), (2, [2114]), (1, [386, 642, 1154, 4226, 8322, 324, 8260]), (1, [386, 642, 8322, 324, 580, 8260, 2180]), (1, [386, 4226, 8322, 324, 4164, 8260, 2180]), (1, [386, 8322, 324, 580, 1092, 4164, 8260]), (1, [1154, 1156, 1168, 1184]), (1, [265, 266, 268, 328, 392]), (1, [8201, 8202, 8204, 8264, 8328]), (1, [266, 522, 4106, 8202, 2068, 2084]), (1, [274, 8210, 548, 1060, 2084, 4132]), (1, [1044, 1060, 1092, 1156]), (1, [328, 584, 4168, 8264, 2192, 2208]), (1, [392, 648, 4232, 8328, 1104, 1120]), (1, [336, 1104, 8272, 672, 4256]), (1, [336, 8272, 672, 1184, 2208, 4256]), (1, [400, 1168, 2192, 8336, 608, 4192]), (1, [400, 8336, 608, 1120, 4192])]
private theorem c : enoughAvoid [193] (2114::old) [] 2 W = true := by decide +kernel
private theorem e : cliques (2114::old) (W.map Prod.snd) = true := by decide +kernel
theorem cap {H E : List Mask} {m v : Nat} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (2114::old) ⊆ H) (hb : ∀ t ∈ ([] : List Mask), t ∉ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs hb c e
  change 2*v ≤ 29 at z
  omega
#print axioms cap
end B3
end ShanDenseSemantics.PaschW2D193V15
