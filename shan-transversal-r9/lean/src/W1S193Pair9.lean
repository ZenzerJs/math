import W1S193Pivot
import WeightedAvoid
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def W : List WKey := [(12,[265]),(4,[529,4113,8209]),(1,[529,545,386,8260]),(8,[529,545,388,8324]),(4,[4113,4129,8322,8324]),(5,[4113,4129,324,388]),(4,[545,4129,8225]),(12,[1034]),(1,[530,546,578,642]),(11,[274,530,4114,8210,1060,2084]),(1,[4114,4226,1060,1092,1120]),(1,[8210,8226,4108,4228]),(11,[290,546,4130,8226,1044,2068]),(1,[4130,4226,1044,1092,1104]),(1,[578,642,2068,2084]),(8,[322,578,4162,8258,1156,2180]),(2,[322,578,8258,1156,2180,4228]),(2,[386,642,4226,1092,8260]),(10,[386,2178,580,4164,8260]),(1,[2066,2178,580,2192,608]),(1,[2082,2178,580,592,2208]),(9,[642,4226,8322,324,1092]),(11,[2066,2082,524,4108,8204]),(1,[8204,8324,8328]),(1,[4162,4164,4176,4192]),(1,[4162,4164,1168,1184]),(8,[8209,8225,644,4228]),(2,[322,4162,8258,644,1156,2180]),(1,[274,290,524,644]),(1,[644,648,8272,8288]),(12,[2120]),(1,[4228,4232,336,352]),(11,[648,4232,8328,1104,1120]),(11,[336,592,4176,8272,1184,2208]),(11,[1168,2192,352,608,4192,8288])]
private theorem enough : enoughAvoid [193] (1034::2120::old003) [] 12 W = true := by decide +kernel
private theorem cl : cliques (1034::2120::old003) (W.map Prod.snd) = true := by decide +kernel
theorem case9 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : f003 ⊆ H) (ha : 1034 ∈ H) (hb : 2120 ∈ H) : False := by
  have hs : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have cap := physical_weighted_avoid_cap h (by decide +kernel) (List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨hb,hs⟩⟩) (ban:=[]) (by simp) enough cl
  change 192 ≤ 182 at cap
  omega
#print axioms case9
end ShanDenseSemantics.PaschW1S193
