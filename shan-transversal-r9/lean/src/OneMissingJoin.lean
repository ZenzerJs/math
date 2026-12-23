import OneMissingNormalize
import Fano2424Orbit
namespace ShanDenseSearch.FanoOneMissing
open ShanDenseSemantics
open Fano235 (combinations)

abbrev Roster48 := ∀ R ∈ Fano2424.representatives, ∀ c, c = 9 ∨ c = 65 →
    ∀ {H : List Mask}, Coherent 4 H → Fano2424.Hits R c H → Fano2424.seed ⊆ H → False

private theorem fAxes : axes = Fano2424.axes := by decide +kernel
private theorem AHitTail {H : List Mask} {c : Mask}
    (h : ∀ p ∈ aPairs.erase c, Hit (aOpts p) H) : Fano2424.AHits c H := by
  intro p hp ne
  exact h p ((List.Nodup.mem_erase_iff (by decide +kernel : aPairs.Nodup)).mpr ⟨ne,hp⟩)

theorem row2424_of_48 (hc : Roster48)
    {H E : List Mask} (h : FanoSemanticRow 24 2 4 H E) : False := by
  obtain ⟨B,hB,H',E',c,hc',row,hf,ha⟩ := physical_one_missing h (by decide)
  rw [fAxes] at hB
  exact Fano2424.excluded_of_normalized row hB (comb_subset hB) hc' hf (AHitTail ha) hc

theorem row2525_of_48 (hc : Roster48)
    {H E : List Mask} (h : FanoSemanticRow 25 2 5 H E) : False := by
  obtain ⟨B,hB,H',E',c,hc',row,hf,ha⟩ := physical_one_missing h (by decide)
  have bt : B.tail ⊆ B := by
    cases B with
    | nil => simp
    | cons _ _ => exact fun x hx => List.mem_cons_of_mem _ hx
  rw [fAxes] at hB
  exact Fano2424.excluded_of_normalized row (combo_tail hB) (comb_subset (combo_tail hB))
    hc' (fun p hp => hf p (bt hp)) (AHitTail ha) hc

#print axioms row2424_of_48
#print axioms row2525_of_48
end ShanDenseSearch.FanoOneMissing
