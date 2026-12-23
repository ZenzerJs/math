import ShanDenseFanoU4W7
import ShanDenseFanoU3W8
namespace ShanDenseSearch
open ShanDenseSemantics

def selectedU3W7 (rep : Mask × Mask) : List Slot :=
  rowslotsU3W9.filter fun s => !s.1 || (fKey s.2.head! != rep.1 && fKey s.2.head! != rep.2)
def tailU3W7 (rep : Mask × Mask) : List Slot := (selectedU3W7 rep).tail

theorem selectedU3W7_head (rep : Mask × Mask) (hr : rep ∈ repsW7) :
    selectedU3W7 rep = (true,optsU3W9) :: tailU3W7 rep := by
  simp [repsW7] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem selectedU3W7_tailCount (rep : Mask × Mask) (hr : rep ∈ repsW7) :
    (tailU3W7 rep).countP Prod.fst = 6 := by
  simp [repsW7] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def canonStateU3W7 (m : Nat) (rep : Mask × Mask) : CutState :=
  let L : List Slot := (true,[2305,2306]) :: tailU3W7 rep
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU3W9)))
  {fuel := L.length, old := seedU3W9, slots := L, nf := 7, na := m-14}

def canonCutU3W7 (m : Nat) (rep : Mask × Mask) (d : Nat) : List CutState :=
  frontier 4 d (canonStateU3W7 m rep)

structure DataU3W7 (m : Nat) (H E : List Mask) : Prop where
  perm : (seedU3W9 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seedU3W9
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seedU3W9
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 7
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 14

theorem DataU3W7.memSeed {m H E} (h : DataU3W7 m H E) : seedU3W9 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU3W7.memE {m H E} (h : DataU3W7 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU3W7.baseNodup {m H E} (h : DataU3W7 m H E) : (seedU3W9 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU3W7.notSeed {m H E} (h : DataU3W7 m H E) {t} (ht : t ∈ E) :
    t ∉ seedU3W9 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU3W7.cover {m H E} (h : DataU3W7 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslotsU3W9, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU3W7.cand {m H E} (h : DataU3W7 m H E) {t} (ht : t ∈ E) :
    t ∈ rowCandidatesU3W8 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU3W7.relabelled {m H E} (h : DataU3W7 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seedU3W9.map (renameMask f)).Perm seedU3W9)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU3W7 m (H.map (renameMask f)) (E.map (renameMask f)) := by
  have htBound (t : Mask) (ht : t ∈ H) := (h.triples t ht).1
  let g := renameMask f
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
      have hh := htp (f x) ((bit_rename_at hi).mpr hx)
      exact ALabels_mem.mpr ((hside x).mp (ALabels_mem.mp hh))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureA a ha haa,rfl⟩)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haf : ∀ x : Label, bit a x → x.val ∈ FLabels := by
      intro x hx
      have hh := htp (f x) ((bit_rename_at hi).mpr hx)
      have hlow : 7 ≤ x.val := by
        have hz := (FLabels_mem.mp hh).1
        by_cases hlt : x.val < 7
        · have hz' := (hside x).mpr hlt
          omega
        · omega
      exact FLabels_mem.mpr ⟨hlow,x.isLt⟩
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureF a ha haf,rfl⟩)
  · rw [List.countP_map,← h.countF]
    apply List.countP_congr
    intro t ht
    simp [htag t ht]
  · rw [List.countP_map,← h.countA]
    apply List.countP_congr
    intro t ht
    simp [htag t ht]

theorem DataU3W7.fR {m H E} (h : DataU3W7 m H E) (p : Fin 6) :
    DataU3W7 m (H.map (fRename8 p)) (E.map (fRename8 p)) :=
  h.relabelled (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
    (List.isPerm_iff.mp (fPerm8_seedU3W8 p)) (fun _ ht => (fTableU3W8_row p (h.cand ht)).2)

theorem DataU3W7.aR {m H E} (h : DataU3W7 m H E) (p : Fin 8) :
    DataU3W7 m (H.map (axisMaskU3W9 p)) (E.map (axisMaskU3W9 p)) := by
  have hf : axisMaskU3W9 p = renameMask (axisU3W9 p) := funext (axisMaskU3W9_eq_rename p)
  rw [hf]
  have hp := List.isPerm_iff.mp (axisU3W9_seed_perm p)
  rw [hf] at hp
  exact h.relabelled (axisU3W9 p) (axisU3W9_injective p) (axisU3W9_surjective p)
    (axisU3W9_preserves_A p) hp (fun t _ => by rw [← hf, axisU3W9_tag])

def keySeenU3W7 (E : List Mask) (k : Mask) : Bool := E.any (fun t => fKey t == k)

theorem DataU3W7.missing {m H E} (h : DataU3W7 m H E) :
    ∃ k ∈ fKeys, ∃ l ∈ fKeys, k ≠ l ∧
      (∀ t ∈ E, fKey t ≠ k) ∧ (∀ t ∈ E, fKey t ≠ l) := by
  let T := E.filter (hasTwoOn FLabels)
  have hlen : T.length = 7 := by
    simpa [T, List.countP_eq_length_filter] using h.countF
  let seen := fKeys.filter (keySeenU3W7 E)
  let miss := fKeys.filter (fun k => !(keySeenU3W7 E k))
  have hseen : seen ⊆ T.map fKey := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    obtain ⟨t,ht,hte⟩ := List.any_eq_true.mp hk2
    have hEq := beq_iff_eq.mp hte
    obtain ⟨s,hs,hts⟩ := h.cover ht
    have htag := (exactKeyCheckU3W8_row hs hts).2 (hEq.symm ▸ hk1)
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,htag⟩,hEq⟩
  have hsn : seen.Nodup := (show fKeys.Nodup by decide).filter (keySeenU3W7 E)
  have hle := hsn.length_le_of_subset hseen
  rw [List.length_map,hlen] at hle
  have hsum : seen.length + miss.length = 9 := by
    have hs := (List.filter_append_perm (keySeenU3W7 E) fKeys).length_eq
    exact (List.length_append ..).symm.trans (hs.trans (by decide))
  have hm : 2 ≤ miss.length := by omega
  have hnone (k : Mask) (hk : k ∈ miss) : k ∈ fKeys ∧ ∀ t ∈ E, fKey t ≠ k := by
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    refine ⟨hk1,fun t ht he => ?_⟩
    have hp : keySeenU3W7 E k = true := List.any_eq_true.mpr ⟨t,ht,beq_iff_eq.mpr he⟩
    simp [hp] at hk2
  have hn : miss.Nodup := (show fKeys.Nodup by decide).filter _
  cases h1 : miss with
  | nil => simp [h1] at hm
  | cons k L =>
    cases L with
    | nil => simp [h1] at hm
    | cons l R =>
      obtain ⟨hk,hk'⟩ := hnone k (by simp [h1])
      obtain ⟨hl,hl'⟩ := hnone l (by simp [h1])
      rw [h1] at hn
      refine ⟨k,hk,l,hl,?_,hk',hl'⟩
      intro hEq
      exact (List.nodup_cons.mp hn).1 (by simp [hEq])

theorem DataU3W7.renameMiss {m H E} (h : DataU3W7 m H E) (p : Fin 6)
    {k : Mask} (hk : k ∈ fKeys) (hm : ∀ t ∈ E, fKey t ≠ k) :
    ∀ t ∈ E.map (fRename8 p), fKey t ≠ fRename8 p k := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  rw [(fTableU3W8_row p (h.cand ha)).1]
  intro he
  have Aa : fKey a < 2^14 :=
    Nat.lt_of_le_of_lt Nat.and_le_left ((h.triples a (h.memE ha)).1)
  have Kk : k < 2^14 := by
    have hb : fKeys.all (fun q => q < 2^14) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb k hk)
  exact hm a ha (rename_inj_bounded (fPerm8_inj p) Aa Kk he)

def missesU3W7 (E : List Mask) (rep : Mask × Mask) : Prop :=
    ∀ t ∈ E, fKey t ≠ rep.1 ∧ fKey t ≠ rep.2

theorem DataU3W7.normalizeMissing {m H E} (h : DataU3W7 m H E) :
    ∃ p : Fin 6, ∃ rep ∈ repsW7, missesU3W7 (E.map (fRename8 p)) rep := by
  obtain ⟨k,hk,l,hl,hkl,hk',hl'⟩ := h.missing
  obtain ⟨p,hp | hp⟩ := pair_orbitsW7 hk hl hkl
  · exact ⟨p,_,hp,fun t ht => ⟨h.renameMiss p hk hk' t ht,h.renameMiss p hl hl' t ht⟩⟩
  · exact ⟨p,_,hp,fun t ht => ⟨h.renameMiss p hl hl' t ht,h.renameMiss p hk hk' t ht⟩⟩

theorem selectedU3W7_sub {rep : Mask × Mask} : selectedU3W7 rep ⊆ rowslotsU3W9 :=
  fun _ ht => (List.mem_filter.mp ht).1

theorem selectedU3W7_cover {m H E} (h : DataU3W7 m H E) {rep : Mask × Mask}
    (hmiss : missesU3W7 E rep) {t} (ht : t ∈ E) :
    ∃ s ∈ selectedU3W7 rep, t ∈ s.2 := by
  obtain ⟨s,hs,hts⟩ := h.cover ht
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hts⟩
  cases hsT : s.1 with
  | false => simp
  | true =>
    have hkey := (exactKeyCheckU3W8_row hs hts).1 hsT
    have hh := hmiss t ht
    rw [hkey] at hh
    simpa [hsT] using hh

theorem fit_selectedU3W7 {m H E} (h : DataU3W7 m H E) {rep : Mask × Mask}
    (hmiss : missesU3W7 E rep) :
    ∃ Z, Fits (selectedU3W7 rep) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true)  = 7 ∧ pCount Z false (fun _ => true) = m-14 := by
  have hU : ∀ s ∈ selectedU3W7 rep, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear (selectedU3W7_sub hs)
      (h.memE hx) (h.memE hy) hxs hys
  obtain ⟨Z,hFit,hP⟩ := exists_fits_perm_of_coverage
    (List.nodup_append.mp h.baseNodup).2.1 (fun _ ht => selectedU3W7_cover h hmiss ht) hU
  have hcount b := hFit.pCount_tag (hasTwoOn FLabels)
    (fun s hs => slot_tag_hasTwoOn ALabels_sep s (selectedU3W7_sub hs)) b
  refine ⟨Z,hFit,hP,?_,?_⟩
  · rw [hcount true, hP.countP_eq, h.countF]
  · rw [hcount false, hP.countP_eq, h.countA]

theorem first_fit_selectedU3W7 {Z : List (Bool × Mask)} {rep : Mask × Mask}
    (hr : rep ∈ repsW7) (hs : Fits (selectedU3W7 rep) Z)
    (hf : pCount Z true (fun _ => true)  = 7) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ optsU3W9 ∧ Fits (tailU3W7 rep) rest := by
  rw [selectedU3W7_head rep hr] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount (tailU3W7 rep) true (fun _ => true) ≤ (tailU3W7 rep).countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [selectedU3W7_tailCount rep hr] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem chosen_firstU3W7 {m H E} (h : DataU3W7 m H E) {rep : Mask × Mask}
    (hr : rep ∈ repsW7) (hmiss : missesU3W7 E rep) :
    ∃ t ∈ E, t ∈ firstOwnersU3W9 := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_selectedU3W7 h hmiss
  obtain ⟨t,W,hW,ht,_⟩ := first_fit_selectedU3W7 hr hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE
  exact ⟨t,htE, by rw [firstOwners_filterU3W9]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

theorem restricted_selectedU3W7_true {m H E} (h : DataU3W7 m H E) {rep : Mask × Mask}
    (hr : rep ∈ repsW7)
    (hmiss : missesU3W7 E rep)
    (hc : 2305 ∈ E ∨ 2306 ∈ E) : cutEval 4 (canonStateU3W7 m rep) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_selectedU3W7 h hmiss
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fit_selectedU3W7 hr hFit hF
  have htZ : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htZ
  have hs : (true,optsU3W9) ∈ rowslotsU3W9 := by rw [rowslots_headU3W9]; simp
  have eq_of_two (q : Mask) (hqE : q ∈ E) (hqS : q ∈ optsU3W9) : t = q :=
    slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7<14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear hs (h.memE htE) (h.memE hqE) ht hqS
  have hrep : t ∈ ([2305,2306] : List Mask) := by
    rcases hc with h0|h2
    · have he := eq_of_two 2305 h0 (by decide); simp [he]
    · have he := eq_of_two 2306 h2 (by decide); simp [he]
  have hfit' : Fits ((true,[2305,2306]) :: tailU3W7 rep) Z := by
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
  rw [hF,hA] at hRun
  exact hRun

theorem normalizedU3W7_has_canonical_run {m H E} (h : DataU3W7 m H E) :
    ∃ rep ∈ repsW7, cutEval 4 (canonStateU3W7 m rep) = true := by
  obtain ⟨p,rep,hrep,hmiss⟩ := h.normalizeMissing
  have hf := h.fR p
  obtain ⟨t,htE,htFirst⟩ := chosen_firstU3W7 hf hrep hmiss
  obtain ⟨q,hq⟩ := first_owner_orbits_U3W9 t htFirst
  have ha := hf.aR q
  have hmissA : missesU3W7 ((E.map (fRename8 p)).map (axisMaskU3W9 q)) rep := by
    intro t' ht'
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ht'
    rw [aTableU3W8_row q (hf.cand ha')]
    exact hmiss a ha'
  have hmem : axisMaskU3W9 q t ∈ (E.map (fRename8 p)).map (axisMaskU3W9 q) :=
    List.mem_map.mpr ⟨t,htE,rfl⟩
  refine ⟨rep,hrep,restricted_selectedU3W7_true ha hrep hmissA ?_⟩
  rcases hq with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

theorem complete_canonCutU3W7 {m : Nat} {rep : Mask × Mask} (d : Nat)
    (h : ∀ i < (canonCutU3W7 m rep d).length,
      cutAt 4 (canonCutU3W7 m rep d) i = false) : cutEval 4 (canonStateU3W7 m rep) = false := by
  rw [← frontier_correct 4 d]
  exact cutAny_false h

theorem exclude_DataU3W7 {m : Nat} {H E : List Mask}
    (hAll : ∀ rep ∈ repsW7, cutEval 4 (canonStateU3W7 m rep) = false) : ¬DataU3W7 m H E := by
  intro h
  obtain ⟨rep,hrep,hyes⟩ := normalizedU3W7_has_canonical_run h
  rw [hAll rep hrep] at hyes
  contradiction

def ownerCutU3W7 (m : Nat) (rep : Mask × Mask) (j d : Nat) : List CutState :=
  match (canonCutU3W7 m rep 1)[j]? with
  | none => []
  | some s => frontier 4 d s

theorem ownerCutU3W7_correct (m : Nat) (rep : Mask × Mask) (j d : Nat) :
    (ownerCutU3W7 m rep j d).any (cutEval 4) =
    cutAt 4 (canonCutU3W7 m rep 1) j := by
  unfold ownerCutU3W7 cutAt
  cases h : (canonCutU3W7 m rep 1)[j]? with
  | none => rfl
  | some s => exact frontier_correct 4 d s

theorem complete_ownerCutU3W7 {m j : Nat} {rep : Mask × Mask} (d : Nat)
    (h : ∀ i < (ownerCutU3W7 m rep j d).length,
      cutAt 4 (ownerCutU3W7 m rep j d) i = false) :
    cutAt 4 (canonCutU3W7 m rep 1) j = false := by
  rw [← ownerCutU3W7_correct m rep j d]
  exact cutAny_false h


#print axioms pair_orbitsW7
#print axioms normalizedU3W7_has_canonical_run
#print axioms exclude_DataU3W7
#print axioms complete_ownerCutU3W7
end ShanDenseSearch
