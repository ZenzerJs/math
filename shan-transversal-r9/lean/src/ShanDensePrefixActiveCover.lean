import ShanDensePrefixOrbitPruned

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch

/-- Predicates holding on the initial prefix and all slot options are
    preserved by the prefix enumeration. -/
theorem prefixGrow_preserves {P : Mask → Prop} {L : List Slot} {w : Nat}
    {D W : List Mask}
    (hSlots : ∀ S ∈ L, ∀ t ∈ S.2, P t) (hD : ∀ t ∈ D, P t)
    (hW : W ∈ prefixGrow L w D) : ∀ t ∈ W, P t := by
  induction L generalizing w D W with
  | nil =>
      cases w with
      | zero =>
          rw [prefixGrow_zero, List.mem_singleton] at hW
          exact hW ▸ hD
      | succ n => simp [prefixGrow] at hW
  | cons S L ih =>
      cases w with
      | zero =>
          rw [prefixGrow_zero, List.mem_singleton] at hW
          exact hW ▸ hD
      | succ n =>
          rcases S with ⟨k,o⟩
          rw [prefixGrow] at hW
          have hTail : ∀ S ∈ L, ∀ t ∈ S.2, P t := fun S hS =>
            hSlots S (List.mem_cons_of_mem _ hS)
          rcases List.mem_append.mp hW with hSkip | hTake
          · exact ih hTail hD hSkip
          · obtain ⟨q,hq,hqW⟩ := List.mem_flatMap.mp hTake
            have hqP : P q := hSlots (k,o) List.mem_cons_self q (List.mem_filter.mp hq).1
            have hDq : ∀ t ∈ D ++ [q], P t := by
              intro t ht
              rcases List.mem_append.mp ht with hOld | hNew
              · exact hD t hOld
              · rw [List.mem_singleton.mp hNew]
                exact hqP
            exact ih hTail hDq hqW

/-- A complete orbit cover can be pruned to active representatives,
    because relabeling preserves the absence of a four-matching. -/
theorem PrefixOrbitCover.prune_active {s u w : Nat} {reps : List (List Mask)}
    (cover : PrefixOrbitCover s u w reps)
    (hSeed : ∀ t ∈ seed s u, t < 2^14)
    (hSlots : ∀ S ∈ prefixSlotsFor s u, ∀ t ∈ S.2, t < 2^14) :
    PrefixOrbitCoverNoFour s u w (reps.filter (fun B => !hasFourB (seed s u ++ B))) := by
  intro W hW hNo
  obtain ⟨B,hB,f,hfi,hfs,hSP,hWP,hSide⟩ := cover hW
  have hWb : ∀ t ∈ W, t < 2^14 :=
    prefixGrow_preserves (P:=fun t => t < 2^14) hSlots (by simp) hW
  have hBound : ∀ t ∈ seed s u ++ W, t < 2^14 := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hSeed t) (hWb t)
  have hNoP : ¬HasFour (seed s u ++ W) := fun hf =>
    (Bool.eq_false_iff.mp hNo) ((hasFourB_eq_true _).mpr hf)
  have hNoRen := rename_noFour hfi hBound hNoP
  have hp : ((seed s u ++ W).map (renameMask f)).Perm (seed s u ++ B) := by
    rw [List.map_append]
    exact hSP.append hWP
  have hNoB : hasFourB (seed s u ++ B) = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    exact hNoRen (hasFour_mono (fun _ ht => hp.mem_iff.mpr ht) ((hasFourB_eq_true _).mp hb))
  exact ⟨B,List.mem_filter.mpr ⟨hB,by simp [hNoB]⟩,f,hfi,hfs,hSP,hWP,hSide⟩

theorem prefix_slots_5_2_bounded :
    ∀ S ∈ prefixSlotsFor 5 2, ∀ t ∈ S.2, t < 2^14 := by decide +kernel

theorem prefix_seed_5_2_bounded :
    ∀ t ∈ seed 5 2, t < 2^14 := by decide +kernel

theorem cover_5_2_prune_active {w : Nat} {reps : List (List Mask)}
    (cover : PrefixOrbitCover 5 2 w reps) :
    PrefixOrbitCoverNoFour 5 2 w (reps.filter (fun B => !hasFourB (seed 5 2 ++ B))) :=
  cover.prune_active prefix_seed_5_2_bounded prefix_slots_5_2_bounded

#print axioms prefixGrow_preserves
#print axioms PrefixOrbitCover.prune_active
#print axioms cover_5_2_prune_active
end ShanDenseSemantics.FanoMinus
