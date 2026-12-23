import PaschW1Four
import PaschW1_733074

namespace ShanDenseSemantics.PaschW1Normalize
open ShanDenseSearch

def finalReps (d : Nat) : List Mask :=
  if d=73 then [3073] else [3073,3080]

theorem physical_24_3_1_16_to_three {H D E : List Mask} (h : BBPhysical 24 3 1 16 H D E) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ finalReps d, ∃ K E',
      BBPhysical 24 3 1 16 K [d] E' ∧ E'.filter (hasTwoOn paschF) = [r] := by
  obtain ⟨d,hd,r,hr,K,E',hp,hF⟩ := physical_w1_four h
  have hmem : r ∈ E'.filter (hasTwoOn paschF) := by simp [hF]
  have hrK := hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp hmem).1)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · change r ∈ [3073,3074] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨73,by decide,3073,by decide,K,E',hp,hF⟩
    · exact False.elim (exclude_73_3074 hp hrK)
  · exact ⟨193,by decide,r,hr,K,E',hp,hF⟩

#print axioms physical_24_3_1_16_to_three
end ShanDenseSemantics.PaschW1Normalize
