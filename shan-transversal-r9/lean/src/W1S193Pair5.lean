import W1S193Pivot
import WeightedAvoid
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def W : List WKey := [(1,[265]),(1,[529,4113,8209]),(1,[545,4129,8225]),(1,[522]),(1,[274,1042,2066,8210,548,4132]),(1,[4114,4130,1036,2060,8204]),(1,[290,1058,2082,8226,532,4116]),(1,[386,4226,8322,580,1092,2116]),(1,[1154,2178,4226,324,580,8260]),(1,[1090,2114,8258,388,644,4228]),(1,[322,644,1156,2180,4228,8324]),(1,[4168]),(1,[1160,2184,8328,592,608]),(1,[336,1104,2128,8272,672,4256]),(1,[656,4240,352,1120,2144,8288])]
private theorem enough : enoughAvoid [193] (522::4168::old003) [] 1 W = true := by decide +kernel
private theorem cl : cliques (522::4168::old003) (W.map Prod.snd) = true := by decide +kernel
theorem case5 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : f003 ⊆ H) (ha : 522 ∈ H) (hb : 4168 ∈ H) : False := by
  have hs : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have cap := physical_weighted_avoid_cap h (by decide +kernel) (List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨hb,hs⟩⟩) (ban:=[]) (by simp) enough cl
  change 16 ≤ 15 at cap
  omega
#print axioms case5
end ShanDenseSemantics.PaschW1S193
