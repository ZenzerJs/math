import ShanDenseSearchCompleteness
namespace ShanDenseSearch

def splitF : List Slot → Nat → List (List Slot)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | (false, o) :: L, w => (splitF L w).map ((false,o) :: ·)
  | (true, _) :: L, 0 => splitF L 0
  | (true, o) :: L, w + 1 =>
      (splitF L w).map ((true,o) :: ·) ++ splitF L (w+1)

def fanoSplit (m u w : Nat) : Bool :=
  let seed := aSeed u ++ fanoSeed
  let slots := slotFamily seed (List.range 7) ((List.range 7).map (· + 7))
  seedOK 4 seed && (splitF slots w).any (fun part => run 4 seed part w (m - 4 - u - w))

end ShanDenseSearch

namespace ShanDenseSearch
theorem fits_splitF {L Z} (h : Fits L Z) :
    ∃ L' ∈ splitF L (pCount Z true (fun _ => true)), Fits L' Z := by
  induction h with
  | nil => exact ⟨[], by simp [pCount, splitF], .nil⟩
  | @skip L Z a _ ih =>
    obtain ⟨L', hL', hh⟩ := ih
    rcases a with ⟨k,o⟩
    cases k
    · refine ⟨(false,o)::L', ?_, .skip _ hh⟩
      rw [splitF]
      exact List.mem_map.mpr ⟨L',hL',rfl⟩
    ·
      cases hw : pCount Z true (fun _ => true) with
      | zero => exact ⟨L', by rw [splitF]; simpa [hw] using hL', hh⟩
      | succ w => exact ⟨L', by rw [splitF]; exact List.mem_append_right _ (by simpa [hw] using hL'), hh⟩
  | @take L Z k o t ht _ ih =>
    obtain ⟨L', hL', hh⟩ := ih
    cases k
    · refine ⟨(false,o)::L', ?_, .take _ _ _ ht hh⟩
      have hc : pCount ((false,t)::Z) true (fun _ => true) = pCount Z true (fun _ => true) := by simp [pCount]
      rw [hc,splitF]
      exact List.mem_map.mpr ⟨L',hL',rfl⟩
    · refine ⟨(true,o)::L', ?_, .take _ _ _ ht hh⟩
      have hc : pCount ((true,t)::Z) true (fun _ => true) = pCount Z true (fun _ => true)+1 := by simp [pCount]
      rw [hc,splitF]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨L',hL',rfl⟩)

theorem fanoSplit_of_fits {m u w : Nat} {H : List Mask} {Z : List (Bool × Mask)}
    (coh : Coherent 4 H)
    (hfit : Fits (slotFamily (aSeed u ++ fanoSeed) (List.range 7)
      ((List.range 7).map (· + 7))) Z)
    (hM : ∀ e ∈ (aSeed u ++ fanoSeed) ++ Z.map Prod.snd, e ∈ H)
    (hN : ((aSeed u ++ fanoSeed) ++ Z.map Prod.snd).Nodup)
    (hD : minDegree ((aSeed u ++ fanoSeed) ++ Z.map Prod.snd) = true)
    (hF : pCount Z true (fun _ => true) = w)
    (hA : pCount Z false (fun _ => true) = m - 4 - u - w) : fanoSplit m u w = true := by
  have hSeedM : ∀ e ∈ aSeed u ++ fanoSeed, e ∈ H := fun e he =>
    hM e (List.mem_append_left _ he)
  have hSeedN : (aSeed u ++ fanoSeed).Nodup := (List.nodup_append.mp hN).1
  obtain ⟨L', hm, hf⟩ := fits_splitF hfit
  have hrow := run_of_fits coh hf hM hN hD
  rw [hF,hA] at hrow
  rw [hF] at hm
  exact Bool.and_eq_true_iff.mpr ⟨seedOK_of_coherent coh hSeedM hSeedN,
    List.any_eq_true.mpr ⟨L',hm,hrow⟩⟩

#print axioms fits_splitF
#print axioms fanoSplit_of_fits
end ShanDenseSearch

namespace ShanDenseSearch

def fanoParts (u w : Nat) : List (List Slot) :=
  let seed := aSeed u ++ fanoSeed
  splitF (slotFamily seed (List.range 7) ((List.range 7).map (· + 7))) w

def fanoPart (m u w i : Nat) : Bool :=
  let seed := aSeed u ++ fanoSeed
  match (fanoParts u w)[i]? with
  | none => false
  | some L => seedOK 4 seed && run 4 seed L w (m - 4 - u - w)

theorem parts_complete {m u w : Nat}
    (h : ∀ i < (fanoParts u w).length, fanoPart m u w i = false) :
    fanoSplit m u w = false := by
  by_cases hh : fanoSplit m u w = false
  · exact hh
  have hpos : fanoSplit m u w = true := by
    cases hq : fanoSplit m u w <;> simp [hq] at *
  unfold fanoSplit at hpos
  obtain ⟨hseed, hList⟩ := Bool.and_eq_true_iff.mp hpos
  obtain ⟨L,hL,hRun⟩ := List.any_eq_true.mp hList
  change L ∈ fanoParts u w at hL
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hL
  have hn := h i hi
  unfold fanoPart at hn
  have hGet : (fanoParts u w)[i]? = some L :=
    (List.getElem?_eq_some_iff).mpr ⟨hi,hEq⟩
  rw [hGet] at hn
  simp [hseed,hRun] at hn
#print axioms parts_complete
end ShanDenseSearch

