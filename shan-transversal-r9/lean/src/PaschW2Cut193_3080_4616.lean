import WeightedAvoid
namespace ShanDenseSemantics.PaschW2Cut
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace PaschW2Cut193_3080_4616
def old := [3080,4616] ++ paschPartialSeed [193]
def W : List WKey := [(2, [265, 8201]), (2, [273, 529, 1041, 2065, 4113, 8209]), (2, [289, 545, 1057, 2081, 4129, 8225]), (2, [266, 290, 532, 1044, 2068, 4116, 8212]), (2, [274, 530, 1042, 2066, 4114, 8204, 8228]), (2, [8202, 8210, 292, 548, 1060, 2084, 4132]), (2, [546, 1058, 2082, 4130, 8226, 268, 276]), (1, [322, 578, 4162, 8258, 1156, 2180]), (1, [578, 1090, 2114, 4162, 388, 8324]), (1, [322, 1090, 2114, 8258, 644, 4228]), (2, [642, 4226, 324, 1092, 2116, 8260]), (2, [386, 1154, 2178, 8322, 580, 4164]), (1, [388, 644, 1156, 2180, 4228, 8324]), (2, [8264, 8272, 416, 672, 1184, 2208, 4256]), (2, [8328, 336, 592, 1104, 2128, 4176, 8352]), (2, [392, 400, 608, 1120, 2144, 4192, 8288]), (2, [328, 656, 1168, 2192, 4240, 8336, 352])]
theorem cover : enoughAvoid [193] old [] 2 W = true := by decide +kernel
theorem clique : cliques old (W.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (ha : 3080 ∈ H) (hb : 4616 ∈ H) : v ≤ 15 := by
  have hs : old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl | rfl <;> assumption
    · exact h.perm.mem_iff.mp (List.mem_append_left _ hh)
  have q := physical_weighted_avoid_cap h (by decide +kernel : old.Nodup) hs (ban := []) (by simp) cover clique
  change 2 * v ≤ 30 at q
  omega
#print axioms cap
end PaschW2Cut193_3080_4616
end ShanDenseSemantics.PaschW2Cut
