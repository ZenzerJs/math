import W1S193Pivot
import WeightedAvoid
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def W : List WKey := [(2,[265]),(2,[529,545,386,388]),(2,[4113,4129,8322,8324]),(2,[522]),(1,[274,1042,2066,8210,4108,4132]),(1,[274,1042,2066,8210,548,4132]),(2,[4114,4130,1036,8204]),(1,[290,1058,2082,8226,4108,4116]),(1,[290,1058,2082,8226,532,4116]),(2,[322,4162,8258,644,1156,2180]),(1,[386,2178,532,548,580]),(2,[1154,2178,324,580,4164,8260]),(2,[8209,8225,4226,1092]),(2,[1090,4228,8324,1104,1120]),(2,[2120]),(2,[1160,4232,8328]),(2,[336,592,4176,8272,1184,2208]),(2,[1168,2192,352,608,4192,8288])]
private theorem enough : enoughAvoid [193] (522::2120::old003) [] 2 W = true := by decide +kernel
private theorem cl : cliques (522::2120::old003) (W.map Prod.snd) = true := by decide +kernel
theorem case3 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : f003 ⊆ H) (ha : 522 ∈ H) (hb : 2120 ∈ H) : False := by
  have hs : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have cap := physical_weighted_avoid_cap h (by decide +kernel) (List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨hb,hs⟩⟩) (ban:=[]) (by simp) enough cl
  change 32 ≤ 31 at cap
  omega
#print axioms case3
end ShanDenseSemantics.PaschW1S193
