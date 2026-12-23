import ShanDenseAxis2449
import ShanDensePureANormalization

namespace ShanDenseSearch
open ShanDenseSemantics

def rowslots2449 : List Slot := slotFamily seed2449 ALabels FLabels
def tail2449 : List Slot := rowslots2449.tail
def opts2449 : List Mask := [2305,2306,2308,2312,2320,2336,2368]

theorem rowslots_head2449 : rowslots2449 = (true,opts2449)::tail2449 := by decide +kernel
theorem tail_count2449 : tail2449.countP Prod.fst = 8 := by decide +kernel

theorem first_fit2449 {Z : List (Bool × Mask)} (hs : Fits rowslots2449 Z)
    (hf : pCount Z true (fun _ => true) = 9) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ opts2449 ∧ Fits tail2449 rest := by
  rw [rowslots_head2449] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount tail2449 true (fun _ => true) ≤ tail2449.countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [tail_count2449] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem firstOwners_filter2449 :
    firstOwners = opts2449.filter (admissible 4 seed2449) := by decide +kernel

theorem axisMask_eq_rename (p : Fin 4) (t : Mask) :
    axisMask p t = renameMask (axis2449 p) t := by
  have h (A : List Label) : axisEncode A = encodeLabels A := by
    induction A with
    | nil => rfl
    | cons a as ih => simp [axisEncode,encodeLabels,ih]
  exact h _

theorem axis2449_fixF (p : Fin 4) {i : Label} (hi : 7 ≤ i.val) :
    axis2449 p i = i := by
  have hn : ¬i.val < 6 := by omega
  simp [axis2449,hn]

theorem axis2449_bitF (p : Fin 4) (t : Mask) (i : Nat) (hi : i ∈ FLabels) :
    (axisMask p t).testBit i = t.testBit i := by
  obtain ⟨hlo,hhi⟩ := FLabels_mem.mp hi
  let j : Label := ⟨i,hhi⟩
  have hp := testBit_rename_at (axis2449_injective p) t j
  have hj := axis2449_fixF p (i := j) hlo
  rw [hj] at hp
  rw [axisMask_eq_rename]
  exact hp

theorem axis2449_tag (p : Fin 4) (t : Mask) :
    hasTwoOn FLabels (axisMask p t) = hasTwoOn FLabels t := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasTwoOn_true]
  constructor
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(axis2449_bitF p t i hi).symm.trans hi',
      (axis2449_bitF p t j hj).symm.trans hj'⟩
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(axis2449_bitF p t i hi).trans hi',
      (axis2449_bitF p t j hj).trans hj'⟩

def rowCanon2449 : Bool :=
  run 4 seed2449 ((true,[2305,2308]) :: tail2449) 9 7

structure Data2449 (H E : List Mask) : Prop where
  perm : (seed2449 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed2449
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed2449
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 9
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = 7

theorem fit_of_Data2449 {H E} (h : Data2449 H E) :
    ∃ Z, Fits rowslots2449 Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true) = 9 ∧ pCount Z false (fun _ => true) = 7 := by
  have hNE := List.nodup_append.mp (h.perm.symm.nodup h.nodup)
  have hSH : seed2449 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have hEH : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hNS : ∀ t ∈ E, t ∉ seed2449 := fun t htE htS => hNE.2.2 t htS t htE rfl
  obtain ⟨Z,hFit,hPermZ,hCounts⟩ :=
    mixedFits hNE.2.1 hEH hSH hNS h.triples h.linear h.pureA h.pureF
  exact ⟨Z,hFit,hPermZ,(hCounts true).trans h.countF,(hCounts false).trans h.countA⟩

theorem chosen_is_firstOwner {H E} (h : Data2449 H E) :
    ∃ t ∈ E, t ∈ firstOwners := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_of_Data2449 h
  obtain ⟨t,W,hW,ht,_⟩ := first_fit2449 hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) (h.perm.symm.nodup h.nodup) htE
  exact ⟨t,htE, by rw [firstOwners_filter2449]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

#print axioms first_fit2449
#print axioms axis2449_tag
#print axioms fit_of_Data2449
#print axioms chosen_is_firstOwner

end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

theorem Data2449.axis {H E} (h : Data2449 H E) (p : Fin 4) :
    Data2449 (H.map (axisMask p)) (E.map (axisMask p)) := by
  have hi := axis2449_injective p
  have hs := axis2449_surjective p
  have htBound (t : Mask) (ht : t ∈ H) := (h.triples t ht).1
  have he : axisMask p = renameMask (axis2449 p) := funext (axisMask_eq_rename p)
  let g := renameMask (axis2449 p)
  have hp : (seed2449.map g).Perm seed2449 := by
    have hh := List.isPerm_iff.mp (axis2449_seed_perm p)
    rw [he] at hh
    exact hh
  rw [he]
  refine ⟨?_, rename_nodup hi htBound h.nodup, ?_, rename_linear hi h.linear,
    rename_noFour hi htBound h.noFour, rename_remainderBound hi htBound h.residue,
    rename_minDegree hi hs h.deg, ?_, ?_, ?_, ?_⟩
  · have z := hp.symm.append_right (E.map g)
    have ex := h.perm.map g
    rw [List.map_append] at ex
    exact z.trans ex
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (h.triples _ ha)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haa : ∀ x : Label, bit a x → x.val ∈ ALabels := by
      intro x hx
      have hh := htp (axis2449 p x) ((bit_rename_at hi).mpr hx)
      exact ALabels_mem.mpr ((axis2449_preserves_A p x).mp (ALabels_mem.mp hh))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureA a ha haa,rfl⟩)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haf : ∀ x : Label, bit a x → x.val ∈ FLabels := by
      intro x hx
      have hh := htp (axis2449 p x) ((bit_rename_at hi).mpr hx)
      have hlow : 7 ≤ x.val := by
        have hz := (FLabels_mem.mp hh).1
        by_cases hlt : x.val < 7
        · have hz' := (axis2449_preserves_A p x).mpr hlt
          omega
        · omega
      exact FLabels_mem.mpr ⟨hlow,x.isLt⟩
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureF a ha haf,rfl⟩)
  · rw [← he, List.countP_map]
    simpa [Function.comp_def, axis2449_tag] using h.countF
  · rw [← he, List.countP_map]
    simpa [Function.comp_def, axis2449_tag] using h.countA

theorem restricted_first_of_canon {H E} (h : Data2449 H E)
    (hc : 2305 ∈ E ∨ 2308 ∈ E) : rowCanon2449 = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_of_Data2449 h
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fit2449 hFit hF
  have htZ : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htZ
  have hEH : E ⊆ H := fun e he => h.perm.mem_iff.mp (List.mem_append_right _ he)
  have hs : (true,opts2449) ∈ rowslots2449 := by rw [rowslots_head2449]; simp
  have eq_of_two (q : Mask) (hqE : q ∈ E) (hqS : q ∈ opts2449) : t = q :=
    slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear hs (hEH htE) (hEH hqE) ht hqS
  have hrep : t ∈ ([2305,2308] : List Mask) := by
    rcases hc with h0|h2
    · have he := eq_of_two 2305 h0 (by decide); simp [he]
    · have he := eq_of_two 2308 h2 (by decide); simp [he]
  have hfit' : Fits ((true,[2305,2308]) :: tail2449) Z := by
    rw [hW]
    exact .take _ _ _ hrep hfitTail
  have hp : (seed2449 ++ Z.map Prod.snd).Perm H := (hPermZ.append_left _).trans h.perm
  have hM : ∀ e ∈ seed2449 ++ Z.map Prod.snd, e ∈ H := fun _ he => hp.mem_iff.mp he
  have hN := hp.symm.nodup h.nodup
  have hD : minDegree (seed2449 ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hp]
    exact (search_minDegree_iff H).mpr h.deg
  have hRun := run_of_fits (coherent_of_semantics h.triples h.linear h.noFour h.residue)
    hfit' hM hN hD
  rwa [hF,hA] at hRun

theorem rowCanon2449_of_Data {H E} (h : Data2449 H E) : rowCanon2449 = true := by
  obtain ⟨t,htE,htFirst⟩ := chosen_is_firstOwner h
  obtain ⟨p,hp⟩ := first_owner_orbits t htFirst
  have hmem : axisMask p t ∈ E.map (axisMask p) := List.mem_map.mpr ⟨t,htE,rfl⟩
  apply restricted_first_of_canon (h.axis p)
  rcases hp with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

#print axioms Data2449.axis
#print axioms restricted_first_of_canon
#print axioms rowCanon2449_of_Data
end ShanDenseSearch

