import PaschV17RepSound

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
open ShanDenseSearch
open OpenMathLab.PaschV17RepAudit

/-- All order-preserving selections of exactly n slots, ordered take before skip. -/
def chooseSlots {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, a :: L => (chooseSlots n L).map (a :: ·) ++ chooseSlots (n + 1) L

private theorem chooseSlots_skip {α : Type} (n : Nat) (a : α) {L D : List α}
    (h : D ∈ chooseSlots n L) : D ∈ chooseSlots n (a :: L) := by
  cases n with
  | zero => simpa only [chooseSlots] using h
  | succ n => exact List.mem_append_right _ h

/-- No finite enumeration is trusted for transfer of actual picks: this is structural. -/
theorem sidePick_coverage {L ts} (h : SidePick L ts) :
    ∃ D ∈ chooseSlots ts.length L, Fill D ts := by
  induction h with
  | nil => exact ⟨[], by simp [chooseSlots], .nil⟩
  | @skip o L ts _ ih =>
    obtain ⟨D,hD,hf⟩ := ih
    exact ⟨D,chooseSlots_skip _ o hD,hf⟩
  | @take o L t ts ht _ ih =>
    obtain ⟨D,hD,hf⟩ := ih
    refine ⟨o :: D,?_,.cons ht hf⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨D,hD,rfl⟩)

def keptIndices : List (List Nat) := [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,1,3,5],[0,1,4,5],[0,2,3,4],[0,2,3,5],[0,2,4,5],[0,3,4,5],[1,2,3,4],[1,2,3,5],[1,2,4,5],[1,3,4,5],[2,3,4,5]]
def slotsAt (I : List Nat) : List (List Mask) := I.map (fun i => right[i]!)

theorem fourOfSix_list : chooseSlots 4 right = keptIndices.map slotsAt := by decide +kernel
theorem fourOfSix_count : (chooseSlots 4 right).length = 15 := by decide +kernel
theorem fourOfSix_nodup : (chooseSlots 4 right).Nodup := by decide +kernel

private theorem fill_length_eq {L ts} (h : Fill L ts) : ts.length = L.length := by
  induction h <;> simp_all

private theorem searchCross_eq' (L : List (List Mask)) (old : List Mask) :
    searchCross L old = fillSearch L old := by
  induction L generalizing old with
  | nil => rfl
  | cons o L ih => simp only [searchCross, fillSearch, ih]

/-- Fixed order, every chosen domain must be filled; existing exact-quota numeric
searchRight accepts every actual assignment. No symmetry or new assumptions. -/
theorem chosen_sound {H : List Mask} (hc : Coherent 4 H)
    {L ts ys} (h : Fill L ts) (hy : Fill crossSlots ys) (old : List Mask)
    (hm : ∀ e ∈ old ++ ts ++ ys, e ∈ H) (hn : (old ++ ts ++ ys).Nodup) :
    searchRight L ts.length old = true := by
  induction h generalizing old with
  | nil =>
    have ha := fillSearch_sound hc hy old (by simpa using hm) (by simpa using hn)
    simpa [searchRight, searchCross_eq', numericCross_eq] using ha
  | @cons o L t ts ht htail ih =>
    have hl : ts.length ≤ L.length := Nat.le_of_eq (fill_length_eq htail)
    have hm' : ∀ e ∈ old ++ (t :: (ts ++ ys)), e ∈ H := by simpa [List.append_assoc] using hm
    have hn' : (old ++ (t :: (ts ++ ys))).Nodup := by simpa [List.append_assoc] using hn
    have ha := extension_admissible_of_full hc hm' hn'
      (show t ∈ t :: (ts ++ ys) from List.mem_cons_self)
    have p := rotate_head old t (ts ++ ys)
    have hc' : ∀ e ∈ (t :: old) ++ ts ++ ys, e ∈ H := by
      intro e he
      exact hm' e (p.mem_iff.mpr (by simpa [List.append_assoc] using he))
    have hd' : ((t :: old) ++ ts ++ ys).Nodup := by
      simpa [List.append_assoc] using p.nodup hn'
    have hb := ih (t::old) hc' hd'
    have hchoose : o.any (fun q => admissible 4 old q && searchRight L ts.length (q :: old)) = true :=
      List.any_eq_true.mpr ⟨t,ht,by simp [ha,hb]⟩
    simp [searchRight, hl, hchoose]

theorem exclude_from_15 {H old ts ys : List Mask} (hc : Coherent 4 H)
    (h : SidePick (RightS0.map Prod.snd) ts) (ht : ts.length = 4)
    (hy : Fill crossSlots ys)
    (hm : ∀ e ∈ old ++ ts ++ ys, e ∈ H) (hn : (old ++ ts ++ ys).Nodup)
    (h15 : ∀ I ∈ keptIndices, searchRight (slotsAt I) 4 old = false) : False := by
  obtain ⟨D,hD,hF⟩ := sidePick_coverage h
  rw [ht, ← numericRight_eq, fourOfSix_list] at hD
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hD
  have hPos := chosen_sound hc hF hy old hm hn
  rw [ht, h15 I hI] at hPos
  contradiction

/-- If the actual left quadruple has the same *masks* as a tested prefix
(possibly in another order), reorder within the very same H. This says nothing
about relabeling a tuple in a different orbit. -/
theorem forbid_exact_left_from_15 {H left rep ts ys : List Mask} (hc : Coherent 4 H)
    (hp : left.Perm rep) (h : SidePick (RightS0.map Prod.snd) ts)
    (ht : ts.length = 4) (hy : Fill crossSlots ys)
    (hm : ∀ e ∈ paschPartialSeed [] ++ left ++ ts ++ ys, e ∈ H)
    (hn : (paschPartialSeed [] ++ left ++ ts ++ ys).Nodup)
    (h15 : ∀ I ∈ keptIndices, searchRight (slotsAt I) 4 (rep ++ seed) = false) : False := by
  rw [← numericSeed_eq] at hm hn
  have hswap : (seed ++ left).Perm (left ++ seed) := List.perm_append_comm
  have p := (hswap.trans (hp.append_right seed)).append_right (ts ++ ys)
  refine exclude_from_15 hc h ht hy ?_ ?_ h15
  · intro e he
    exact hm e (by
      have hmem := p.mem_iff.mpr (show e ∈ (rep ++ seed) ++ (ts ++ ys) by
        simpa only [List.append_assoc] using he)
      simpa only [List.append_assoc] using hmem)
  · have hN := p.nodup (show ((seed ++ left) ++ (ts ++ ys)).Nodup by
      simpa only [List.append_assoc] using hn)
    simpa only [List.append_assoc] using hN

/-- The conditional join's fifteen inputs, in the actual numeric lane's order. -/
theorem fifteen_intro (old : List Mask)
    (h0123 : searchRight (slotsAt [0,1,2,3]) 4 old = false)
    (h0124 : searchRight (slotsAt [0,1,2,4]) 4 old = false)
    (h0125 : searchRight (slotsAt [0,1,2,5]) 4 old = false)
    (h0134 : searchRight (slotsAt [0,1,3,4]) 4 old = false)
    (h0135 : searchRight (slotsAt [0,1,3,5]) 4 old = false)
    (h0145 : searchRight (slotsAt [0,1,4,5]) 4 old = false)
    (h0234 : searchRight (slotsAt [0,2,3,4]) 4 old = false)
    (h0235 : searchRight (slotsAt [0,2,3,5]) 4 old = false)
    (h0245 : searchRight (slotsAt [0,2,4,5]) 4 old = false)
    (h0345 : searchRight (slotsAt [0,3,4,5]) 4 old = false)
    (h1234 : searchRight (slotsAt [1,2,3,4]) 4 old = false)
    (h1235 : searchRight (slotsAt [1,2,3,5]) 4 old = false)
    (h1245 : searchRight (slotsAt [1,2,4,5]) 4 old = false)
    (h1345 : searchRight (slotsAt [1,3,4,5]) 4 old = false)
    (h2345 : searchRight (slotsAt [2,3,4,5]) 4 old = false) :
    ∀ I ∈ keptIndices, searchRight (slotsAt I) 4 old = false := by
  intro I hI
  simp only [keptIndices,List.mem_cons,List.not_mem_nil,or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0123
  · exact h0124
  · exact h0125
  · exact h0134
  · exact h0135
  · exact h0145
  · exact h0234
  · exact h0235
  · exact h0245
  · exact h0345
  · exact h1234
  · exact h1235
  · exact h1245
  · exact h1345
  · exact h2345

#print axioms sidePick_coverage
#print axioms fourOfSix_list
#print axioms fourOfSix_count
#print axioms fourOfSix_nodup
#print axioms chosen_sound
#print axioms exclude_from_15
#print axioms forbid_exact_left_from_15
#print axioms fifteen_intro
end ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
