import WeightedAvoid
namespace ShanDenseSemantics.PaschW2Cut
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace PaschW2Cut193_3080_4624
def old := [3080,4624] ++ paschPartialSeed [193]
def W : List WKey := [(6, [265, 521, 4105, 8201]), (6, [273, 1041, 2065, 8209]), (6, [289, 545, 1057, 2081, 4129, 8225]), (6, [266, 522, 4106, 8202, 1044, 2068]), (6, [1042, 2066, 268, 524, 4108, 8204]), (6, [274, 8210, 548, 1060, 2084, 4132]), (6, [546, 1058, 2082, 4130, 276, 8212]), (6, [322, 1090, 2114, 644, 4228, 8324]), (3, [386, 642, 4226, 8322, 1092, 2116]), (3, [642, 1154, 2178, 4226, 324, 8260]), (3, [386, 1154, 2178, 580, 4164, 8260]), (3, [8322, 324, 580, 1092, 2116, 4164]), (6, [578, 4162, 8258, 388, 1156, 2180]), (2, [328, 584, 4168, 8264, 1168, 1184]), (2, [328, 584, 4168, 8264, 2192, 2208]), (2, [584, 400, 1168, 2192, 8336, 608]), (2, [4168, 400, 1168, 2192, 8336, 4192]), (2, [328, 8264, 672, 1184, 2208, 4256]), (2, [392, 648, 4232, 8328, 1104, 2128]), (2, [392, 648, 4232, 8328, 1120, 2144]), (2, [392, 8328, 608, 1120, 2144, 4192]), (2, [648, 336, 1104, 2128, 8272, 672]), (2, [4232, 336, 1104, 2128, 8272, 4256]), (2, [336, 8272, 672, 1184, 2208, 4256]), (2, [400, 8336, 608, 1120, 2144, 4192])]
theorem cover : enoughAvoid [193] old [] 6 W = true := by decide +kernel
theorem clique : cliques old (W.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (ha : 3080 ∈ H) (hb : 4624 ∈ H) : v ≤ 15 := by
  have hs : old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl | rfl <;> assumption
    · exact h.perm.mem_iff.mp (List.mem_append_left _ hh)
  have q := physical_weighted_avoid_cap h (by decide +kernel : old.Nodup) hs (ban := []) (by simp) cover clique
  change 6 * v ≤ 90 at q
  omega
#print axioms cap
end PaschW2Cut193_3080_4624
end ShanDenseSemantics.PaschW2Cut
