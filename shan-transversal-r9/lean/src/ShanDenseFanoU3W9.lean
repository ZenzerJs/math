
import ShanDenseFanoU4W8

namespace ShanDenseSearch
open ShanDenseSemantics

def axisU3W9 (p : Fin 8) (i : Label) : Label :=
  let tables : List (List Label) :=
    [[0,1,2,3,4,5],[0,1,2,3,5,4],[0,2,1,3,4,5],[0,2,1,3,5,4],
     [3,4,5,0,1,2],[3,4,5,0,2,1],[3,5,4,0,1,2],[3,5,4,0,2,1]]
  if i.val < 6 then (((tables[p.val]?).getD [])[i.val]?).getD i
  else i

def axisMaskU3W9 (p : Fin 8) (t : Mask) : Mask :=
  renameMask (axisU3W9 p) t

def seedU3W9 : List Mask := aSeed 3 ++ fanoSeed

set_option maxHeartbeats 0 in
theorem axisU3W9_injective : ∀ p : Fin 8, Function.Injective (axisU3W9 p) := by
  change ∀ p : Fin 8, ∀ i j : Label, axisU3W9 p i = axisU3W9 p j → i = j
  decide +kernel

set_option maxHeartbeats 0 in
theorem axisU3W9_surjective : ∀ p : Fin 8, Function.Surjective (axisU3W9 p) := by
  change ∀ p : Fin 8, ∀ j : Label, ∃ i : Label, axisU3W9 p i = j
  decide +kernel

theorem axisU3W9_preserves_A : ∀ p : Fin 8, ∀ i : Label,
    (axisU3W9 p i).val < 7 ↔ i.val < 7 := by decide +kernel

theorem axisU3W9_seed_perm : ∀ p : Fin 8,
    (seedU3W9.map (axisMaskU3W9 p)).isPerm seedU3W9 = true := by decide +kernel

def firstOwnersU3W9 : List Mask :=
  let slots := slotFamily seedU3W9 ALabels FLabels
  slots.head!.2.filter (admissible 4 seedU3W9)

theorem firstOwnersU3W9_val :
    firstOwnersU3W9 = [2305,2306,2308,2312,2320,2336] := by decide +kernel

theorem first_owner_orbits_U3W9_fin : ∀ j : Fin 6, ∃ p : Fin 8,
    axisMaskU3W9 p (2304 ||| (1 <<< j.val)) = 2305 ∨
    axisMaskU3W9 p (2304 ||| (1 <<< j.val)) = 2306 := by decide +kernel

theorem first_owner_orbits_U3W9 :
    ∀ t ∈ firstOwnersU3W9, ∃ p : Fin 8, axisMaskU3W9 p t = 2305 ∨ axisMaskU3W9 p t = 2306 := by
  intro t ht
  rw [firstOwnersU3W9_val] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h|h|h|h|h|h <;> subst t
  · exact first_owner_orbits_U3W9_fin 0
  · exact first_owner_orbits_U3W9_fin 1
  · exact first_owner_orbits_U3W9_fin 2
  · exact first_owner_orbits_U3W9_fin 3
  · exact first_owner_orbits_U3W9_fin 4
  · exact first_owner_orbits_U3W9_fin 5

#print axioms first_owner_orbits_U3W9
end ShanDenseSearch

namespace ShanDenseSearch
open ShanDenseSemantics

def rowslotsU3W9 : List Slot := slotFamily seedU3W9 ALabels FLabels
def tailU3W9 : List Slot := rowslotsU3W9.tail
def optsU3W9 : List Mask := [2305,2306,2308,2312,2320,2336,2368]

theorem rowslots_headU3W9 : rowslotsU3W9 = (true,optsU3W9)::tailU3W9 := by decide +kernel
theorem tail_countU3W9 : tailU3W9.countP Prod.fst = 8 := by decide +kernel

theorem first_fitU3W9 {Z : List (Bool × Mask)} (hs : Fits rowslotsU3W9 Z)
    (hf : pCount Z true (fun _ => true) = 9) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ optsU3W9 ∧ Fits tailU3W9 rest := by
  rw [rowslots_headU3W9] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount tailU3W9 true (fun _ => true) ≤ tailU3W9.countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [tail_countU3W9] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem firstOwners_filterU3W9 :
    firstOwnersU3W9 = optsU3W9.filter (admissible 4 seedU3W9) := by decide +kernel

theorem axisMaskU3W9_eq_rename (p : Fin 8) (t : Mask) :
    axisMaskU3W9 p t = renameMask (axisU3W9 p) t := by
  rfl

theorem axisU3W9_fixF (p : Fin 8) {i : Label} (hi : 7 ≤ i.val) :
    axisU3W9 p i = i := by
  have hn : ¬i.val < 6 := by omega
  simp [axisU3W9,hn]

theorem axisU3W9_bitF (p : Fin 8) (t : Mask) (i : Nat) (hi : i ∈ FLabels) :
    (axisMaskU3W9 p t).testBit i = t.testBit i := by
  obtain ⟨hlo,hhi⟩ := FLabels_mem.mp hi
  let j : Label := ⟨i,hhi⟩
  have hp := testBit_rename_at (axisU3W9_injective p) t j
  have hj := axisU3W9_fixF p (i := j) hlo
  rw [hj] at hp
  rw [axisMaskU3W9_eq_rename]
  exact hp

theorem axisU3W9_tag (p : Fin 8) (t : Mask) :
    hasTwoOn FLabels (axisMaskU3W9 p t) = hasTwoOn FLabels t := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasTwoOn_true]
  constructor
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(axisU3W9_bitF p t i hi).symm.trans hi',
      (axisU3W9_bitF p t j hj).symm.trans hj'⟩
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(axisU3W9_bitF p t i hi).trans hi',
      (axisU3W9_bitF p t j hj).trans hj'⟩

def rowCanonU3W9 (m : Nat) : Bool :=
  run 4 seedU3W9 ((true,[2305,2306]) :: tailU3W9) 9 (m-16)

structure DataU3W9 (m : Nat) (H E : List Mask) : Prop where
  perm : (seedU3W9 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seedU3W9
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seedU3W9
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 9
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m-16

theorem fit_of_DataU3W9 {m H E} (h : DataU3W9 m H E) :
    ∃ Z, Fits rowslotsU3W9 Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true) = 9 ∧ pCount Z false (fun _ => true) = m-16 := by
  have hNE := List.nodup_append.mp (h.perm.symm.nodup h.nodup)
  have hSH : seedU3W9 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have hEH : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hNS : ∀ t ∈ E, t ∉ seedU3W9 := fun t htE htS => hNE.2.2 t htS t htE rfl
  obtain ⟨Z,hFit,hPermZ,hCounts⟩ :=
    mixedFits hNE.2.1 hEH hSH hNS h.triples h.linear h.pureA h.pureF
  exact ⟨Z,hFit,hPermZ,(hCounts true).trans h.countF,(hCounts false).trans h.countA⟩

theorem chosen_is_firstOwnerU3W9 {m H E} (h : DataU3W9 m H E) :
    ∃ t ∈ E, t ∈ firstOwnersU3W9 := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_of_DataU3W9 h
  obtain ⟨t,W,hW,ht,_⟩ := first_fitU3W9 hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) (h.perm.symm.nodup h.nodup) htE
  exact ⟨t,htE, by rw [firstOwners_filterU3W9]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

#print axioms first_fitU3W9
#print axioms axisU3W9_tag
#print axioms fit_of_DataU3W9
#print axioms chosen_is_firstOwnerU3W9

end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

theorem DataU3W9.axis {m H E} (h : DataU3W9 m H E) (p : Fin 8) :
    DataU3W9 m (H.map (axisMaskU3W9 p)) (E.map (axisMaskU3W9 p)) := by
  have hi := axisU3W9_injective p
  have hs := axisU3W9_surjective p
  have htBound (t : Mask) (ht : t ∈ H) := (h.triples t ht).1
  have he : axisMaskU3W9 p = renameMask (axisU3W9 p) := funext (axisMaskU3W9_eq_rename p)
  let g := renameMask (axisU3W9 p)
  have hp : (seedU3W9.map g).Perm seedU3W9 := by
    have hh := List.isPerm_iff.mp (axisU3W9_seed_perm p)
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
      have hh := htp (axisU3W9 p x) ((bit_rename_at hi).mpr hx)
      exact ALabels_mem.mpr ((axisU3W9_preserves_A p x).mp (ALabels_mem.mp hh))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureA a ha haa,rfl⟩)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haf : ∀ x : Label, bit a x → x.val ∈ FLabels := by
      intro x hx
      have hh := htp (axisU3W9 p x) ((bit_rename_at hi).mpr hx)
      have hlow : 7 ≤ x.val := by
        have hz := (FLabels_mem.mp hh).1
        by_cases hlt : x.val < 7
        · have hz' := (axisU3W9_preserves_A p x).mpr hlt
          omega
        · omega
      exact FLabels_mem.mpr ⟨hlow,x.isLt⟩
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureF a ha haf,rfl⟩)
  · rw [← he, List.countP_map]
    simpa [Function.comp_def, axisU3W9_tag] using h.countF
  · rw [← he, List.countP_map]
    simpa [Function.comp_def, axisU3W9_tag] using h.countA

theorem restricted_first_of_canonU3W9 {m H E} (h : DataU3W9 m H E)
    (hc : 2305 ∈ E ∨ 2306 ∈ E) : rowCanonU3W9 m = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_of_DataU3W9 h
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fitU3W9 hFit hF
  have htZ : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htZ
  have hEH : E ⊆ H := fun e he => h.perm.mem_iff.mp (List.mem_append_right _ he)
  have hs : (true,optsU3W9) ∈ rowslotsU3W9 := by rw [rowslots_headU3W9]; simp
  have eq_of_two (q : Mask) (hqE : q ∈ E) (hqS : q ∈ optsU3W9) : t = q :=
    slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear hs (hEH htE) (hEH hqE) ht hqS
  have hrep : t ∈ ([2305,2306] : List Mask) := by
    rcases hc with h0|h2
    · have he := eq_of_two 2305 h0 (by decide); simp [he]
    · have he := eq_of_two 2306 h2 (by decide); simp [he]
  have hfit' : Fits ((true,[2305,2306]) :: tailU3W9) Z := by
    rw [hW]
    exact .take _ _ _ hrep hfitTail
  have hp : (seedU3W9 ++ Z.map Prod.snd).Perm H := (hPermZ.append_left _).trans h.perm
  have hM : ∀ e ∈ seedU3W9 ++ Z.map Prod.snd, e ∈ H := fun _ he => hp.mem_iff.mp he
  have hN := hp.symm.nodup h.nodup
  have hD : minDegree (seedU3W9 ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hp]
    exact (search_minDegree_iff H).mpr h.deg
  have hRun := run_of_fits (coherent_of_semantics h.triples h.linear h.noFour h.residue)
    hfit' hM hN hD
  rwa [hF,hA] at hRun

theorem rowCanonU3W9_of_Data {m H E} (h : DataU3W9 m H E) : rowCanonU3W9 m = true := by
  obtain ⟨t,htE,htFirst⟩ := chosen_is_firstOwnerU3W9 h
  obtain ⟨p,hp⟩ := first_owner_orbits_U3W9 t htFirst
  have hmem : axisMaskU3W9 p t ∈ E.map (axisMaskU3W9 p) := List.mem_map.mpr ⟨t,htE,rfl⟩
  apply restricted_first_of_canonU3W9 (h.axis p)
  rcases hp with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

#print axioms DataU3W9.axis
#print axioms restricted_first_of_canonU3W9
#print axioms rowCanonU3W9_of_Data
end ShanDenseSearch

namespace ShanDenseSearch
def canonStateU3W9 (m : Nat) : CutState :=
  let L : List Slot := (true,[2305,2306]) :: tailU3W9
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU3W9)))
  {fuel := L.length, old := seedU3W9, slots := L, nf := 9, na := m-16}

def canonCutU3W9 (m d : Nat) : List CutState := frontier 4 d (canonStateU3W9 m)

def ownerCutU3W9 (m j d : Nat) : List CutState :=
  match (canonCutU3W9 m 1)[j]? with
  | none => []
  | some s => frontier 4 d s

theorem ownerCutU3W9_correct (m j d : Nat) :
    (ownerCutU3W9 m j d).any (cutEval 4) = cutAt 4 (canonCutU3W9 m 1) j := by
  unfold ownerCutU3W9 cutAt
  cases h : (canonCutU3W9 m 1)[j]? with
  | none => rfl
  | some s => exact frontier_correct 4 d s

theorem complete_ownerCutU3W9 {m j : Nat} (d : Nat)
    (h : ∀ i < (ownerCutU3W9 m j d).length,
      cutAt 4 (ownerCutU3W9 m j d) i = false) :
    cutAt 4 (canonCutU3W9 m 1) j = false := by
  rw [← ownerCutU3W9_correct m j d]
  exact cutAny_false h

theorem exclude_DataU3W9 {m : Nat} {H E : List Mask}
    (h : ∀ i < (canonCutU3W9 m 1).length, cutAt 4 (canonCutU3W9 m 1) i = false) :
    ¬DataU3W9 m H E := by
  have hfalse := cutAny_false h
  rw [canonCutU3W9, frontier_correct] at hfalse
  intro hData
  have htrue := rowCanonU3W9_of_Data hData
  change rowCanonU3W9 m = false at hfalse
  simp [htrue] at hfalse

#print axioms ownerCutU3W9_correct
#print axioms complete_ownerCutU3W9
#print axioms exclude_DataU3W9
end ShanDenseSearch

