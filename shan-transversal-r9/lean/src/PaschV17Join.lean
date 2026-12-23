import PaschV17Forced
import BBDense14U2V17Counts

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch

-- Certificate target only: distinguish the nine intact cross domains from
-- the outside pair, whose six options are all removed by seed admissibility.
theorem seedFilteredInRest_exact :
    activeSlots inRest ((paschSlots []).map fun (k,o) =>
      (k,o.filter (admissible 4 (paschPartialSeed [])))) = crossSlots := by
  decide +kernel

private theorem picked_sublist_snd (g : Mask → Bool) (Z : List (Bool × Mask)) :
    (picked g Z).Sublist (Z.map Prod.snd) := by
  induction Z with
  | nil => exact List.Sublist.refl _
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    cases ht : (k == false && g t) with
    | true =>
      simpa only [picked, List.map_cons, ht, ↓reduceIte] using (List.Sublist.cons_cons t ih)
    | false =>
      simpa only [picked, List.map_cons, ht, Bool.false_eq_true, ↓reduceIte] using
        (List.Sublist.cons t ih)

theorem bb_u2_v17_forces_cross {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 17 H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z false inLeft = 4 ∧ pCount Z false inRight = 4 ∧
      pCount Z false inRest = 9 ∧ Fill crossSlots (picked inRest Z) ∧
      (paschPartialSeed [] ++ picked inRest Z).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ picked inRest Z, e ∈ H) := by
  obtain ⟨_, Z, hFit, hPerm, hL, hR, hC, hm, hn⟩ := bb_u2_v17_exact_counts h
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hf := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full hc hm hn (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hEq : pCount Z false inRest =
      sCount ((paschSlots []).map fun (k,o) =>
        (k,o.filter (admissible 4 (paschPartialSeed [])))) false inRest :=
    hC.trans restCap17.symm
  have hFill := fill_of_equal_count hf inRest hEq
  rw [seedFilteredInRest_exact] at hFill
  have hSub := (picked_sublist_snd inRest Z).append_left (paschPartialSeed [])
  exact ⟨Z,hFit,hPerm,hL,hR,hC,hFill,hn.sublist hSub,
    fun e he => hm e (hSub.subset he)⟩

#print axioms seedFilteredInRest_exact
#print axioms bb_u2_v17_forces_cross
end ShanDenseSemantics.Pasch25U2W0Audit.Next
