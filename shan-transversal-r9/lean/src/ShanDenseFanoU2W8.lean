import ShanDenseFanoU3W8
import ShanDenseFanoU2W9
namespace ShanDenseSearch
open ShanDenseSemantics

theorem fPerm8_seedU2W8 : ∀ p : Fin 6, (seedU2W9.map (fRename8 p)).isPerm seedU2W9 = true := by
  decide +kernel

def rowCandidatesU2W8 : List Mask := rowslotsU2W9.flatMap Prod.snd

def fTableU2W8 : Bool :=
  (List.finRange 6).all fun p => rowCandidatesU2W8.all fun t =>
    (fKey (fRename8 p t) == fRename8 p (fKey t)) &&
    (hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)

set_option maxHeartbeats 0 in
private theorem fTableU2W8_true : fTableU2W8 = true := by decide +kernel

theorem fTableU2W8_row {t : Mask} (p : Fin 6) (ht : t ∈ rowCandidatesU2W8) :
    fKey (fRename8 p t) = fRename8 p (fKey t) ∧
      hasTwoOn FLabels (fRename8 p t) = hasTwoOn FLabels t := by
  have h := List.all_eq_true.mp fTableU2W8_true p (by simp)
  simpa using List.all_eq_true.mp h t ht

def exactKeyCheckU2W8 : Bool :=
  rowslotsU2W9.all fun s => s.2.all fun t =>
    (fKey t == fKey s.2.head! || !s.1) &&
    (!(fKeys.contains (fKey t)) || hasTwoOn FLabels t)

set_option maxHeartbeats 0 in
private theorem exactKeyCheckU2W8_true : exactKeyCheckU2W8 = true := by decide +kernel

theorem exactKeyCheckU2W8_row {s : Slot} {t : Mask} (hs : s ∈ rowslotsU2W9) (ht : t ∈ s.2) :
    (s.1 = true → fKey t = fKey s.2.head!) ∧
    (fKey t ∈ fKeys → hasTwoOn FLabels t = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp exactKeyCheckU2W8_true s hs) t ht
  rcases Bool.and_eq_true_iff.mp h with ⟨ha,hb⟩
  constructor
  · intro hh
    simpa [hh] using ha
  · intro hh
    simpa [hh] using hb

def selectedU2W8 (rep : Mask) : List Slot :=
  rowslotsU2W9.filter fun s => !s.1 || fKey s.2.head! != rep
def canonStateU2W8 (m : Nat) (rep : Mask) : CutState :=
  let L := (selectedU2W8 rep).map (fun (k,o) => (k,o.filter acceptU2W9))
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU2W9)))
  {fuel := L.length, old := seedU2W9, slots := L, nf := 8, na := m-14}

def canonCutU2W8 (m : Nat) (rep : Mask) (d : Nat) : List CutState :=
  frontier 4 d (canonStateU2W8 m rep)

#print axioms fPerm8_seed
#print axioms fKey_orbit
#print axioms fTableU2W8_row
#print axioms exactKeyCheckU2W8_row
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

structure DataU2W8 (m : Nat) (H E : List Mask) : Prop where
  perm : (seedU2W9 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seedU2W9
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seedU2W9
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 8
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 14

theorem DataU2W8.memSeed {m H E} (h : DataU2W8 m H E) : seedU2W9 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU2W8.memE {m H E} (h : DataU2W8 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU2W8.baseNodup {m H E} (h : DataU2W8 m H E) : (seedU2W9 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU2W8.notSeed {m H E} (h : DataU2W8 m H E) {t} (ht : t ∈ E) :
    t ∉ seedU2W9 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU2W8.cover {m H E} (h : DataU2W8 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslotsU2W9, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU2W8.cand {m H E} (h : DataU2W8 m H E) {t} (ht : t ∈ E) :
    t ∈ rowCandidatesU2W8 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU2W8.relabelled {m H E} (h : DataU2W8 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seedU2W9.map (renameMask f)).Perm seedU2W9)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU2W8 m (H.map (renameMask f)) (E.map (renameMask f)) := by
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

theorem DataU2W8.fR {m H E} (h : DataU2W8 m H E) (p : Fin 6) :
    DataU2W8 m (H.map (fRename8 p)) (E.map (fRename8 p)) :=
  h.relabelled (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
    (List.isPerm_iff.mp (fPerm8_seedU2W8 p)) (fun _ ht => (fTableU2W8_row p (h.cand ht)).2)

theorem DataU2W8.axis {m H E} (h : DataU2W8 m H E) (f : Fin 2) (a b : Fin 6) :
    DataU2W8 m (H.map (renameU2 f a b)) (E.map (renameU2 f a b)) :=
  h.relabelled (axisU2 f a b) (axisU2_inj f a b) (axisU2_surj f a b)
    (axisU2_side f a b) (List.isPerm_iff.mp (seedU2_axis f a b)) (fun t _ => renameU2_tag f a b t)

theorem DataU2W8.missing {m H E} (h : DataU2W8 m H E) :
    ∃ k ∈ fKeys, ∀ t ∈ E, fKey t ≠ k := by
  let T := E.filter (hasTwoOn FLabels)
  have hlen : T.length = 8 := by
    simpa [T, List.countP_eq_length_filter] using h.countF
  by_cases he : ∃ k ∈ fKeys, ∀ t ∈ E, fKey t ≠ k
  · exact he
  have sub : fKeys ⊆ T.map fKey := by
    intro k hk
    by_cases hsome : ∃ t ∈ E, fKey t = k
    · rcases hsome with ⟨t,ht,heq⟩
      obtain ⟨s,hs,hts⟩ := h.cover ht
      have htag := (exactKeyCheckU2W8_row hs hts).2 (heq.symm ▸ hk)
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,htag⟩,heq⟩
    · exact False.elim (he ⟨k,hk,fun t ht eq => hsome ⟨t,ht,eq⟩⟩)
  have hh := (show fKeys.Nodup by decide).length_le_of_subset sub
  simp [fKeys, hlen] at hh

theorem DataU2W8.normalizeMissing {m H E} (h : DataU2W8 m H E) :
    ∃ p : Fin 6, ∃ rep : Mask, (rep = 1536 ∨ rep = 2560) ∧
      (∀ t ∈ E.map (fRename8 p), fKey t ≠ rep) := by
  obtain ⟨k,hk,hmiss⟩ := h.missing
  obtain ⟨p,hrep⟩ := fKey_orbit k hk
  refine ⟨p,fRename8 p k,hrep,?_⟩
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  rw [(fTableU2W8_row p (h.cand ha)).1]
  intro he
  have Aa : fKey a < 2^14 :=
    Nat.lt_of_le_of_lt Nat.and_le_left ((h.triples a (h.memE ha)).1)
  have Kk : k < 2^14 := by
    have hb : fKeys.all (fun q => q < 2^14) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb k hk)
  exact hmiss a ha (rename_inj_bounded (fPerm8_inj p) Aa Kk he)

#print axioms DataU2W8.relabelled
#print axioms DataU2W8.missing
#print axioms DataU2W8.normalizeMissing
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

theorem selectedU2W8_sub {rep : Mask} : selectedU2W8 rep ⊆ rowslotsU2W9 :=
  fun _ ht => (List.mem_filter.mp ht).1

theorem selectedU2W8_cover {m H E} (h : DataU2W8 m H E) {rep : Mask}
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) {t} (ht : t ∈ E) :
    ∃ s ∈ selectedU2W8 rep, t ∈ s.2 := by
  obtain ⟨s,hs,hts⟩ := h.cover ht
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hts⟩
  cases hsT : s.1 with
  | false => simp
  | true =>
    have hkey := (exactKeyCheckU2W8_row hs hts).1 hsT
    have hh := hmiss t ht
    rw [hkey] at hh
    simpa [hsT] using hh

theorem fit_selectedU2W8 {m H E} (h : DataU2W8 m H E) {rep : Mask}
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) :
    ∃ Z, Fits (selectedU2W8 rep) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true) = 8 ∧ pCount Z false (fun _ => true) = m-14 := by
  have hU : ∀ s ∈ selectedU2W8 rep, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear (selectedU2W8_sub hs)
      (h.memE hx) (h.memE hy) hxs hys
  obtain ⟨Z,hFit,hP⟩ := exists_fits_perm_of_coverage
    (List.nodup_append.mp h.baseNodup).2.1 (fun _ ht => selectedU2W8_cover h hmiss ht) hU
  have hcount b := hFit.pCount_tag (hasTwoOn FLabels)
    (fun s hs => slot_tag_hasTwoOn ALabels_sep s (selectedU2W8_sub hs)) b
  refine ⟨Z,hFit,hP,?_,?_⟩
  · rw [hcount true, hP.countP_eq, h.countF]
  · rw [hcount false, hP.countP_eq, h.countA]

theorem selU2W8_count (rep : Mask) (hrp : rep = 1536 ∨ rep = 2560) :
    (selectedU2W8 rep).countP Prod.fst = 8 := by
  rcases hrp with rfl|rfl <;> decide +kernel

theorem selU2W8_owners_mem (rep : Mask) (hrp : rep = 1536 ∨ rep = 2560)
    (k : Mask) (hk : k ∈ twoKeysU2) : cycleSlotsU3 k ∈ selectedU2W8 rep := by
  simp [twoKeysU2] at hk
  rcases hrp with rfl|rfl <;> rcases hk with rfl|rfl <;> decide +kernel

private theorem w8_firstOptsU2_exact :
    (cycleSlotsU3 2304).2.filter (admissible 4 seedU2W9) = firstOptsU2 := by decide +kernel
private theorem w8_secondOptsU2_exact :
    (cycleSlotsU3 8448).2.filter (admissible 4 seedU2W9) = secondOptsU2 := by decide +kernel
theorem DataU2W8.owner {m H E} (h : DataU2W8 m H E)
    {rep k : Mask} (hrp : rep = 1536 ∨ rep = 2560)
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) (hk : k ∈ twoKeysU2) :
    ∃ t ∈ E, t ∈ (cycleSlotsU3 k).2 ∧ admissible 4 seedU2W9 t = true := by
  obtain ⟨Z,hfit,hperm,hf,_⟩ := fit_selectedU2W8 h hmiss
  have hr : pCount Z true (fun _ => true) = (selectedU2W8 rep).countP Prod.fst := hf.trans (selU2W8_count rep hrp).symm
  have hslot := selU2W8_owners_mem rep hrp k hk
  obtain ⟨t,ht,htZ⟩ := hfit.all_true_used hr _ hslot rfl
  have htE := hperm.mem_iff.mp (List.mem_map.mpr ⟨(true,t),htZ,rfl⟩)
  have hco := coherent_of_semantics h.triples h.linear h.noFour h.residue
  exact ⟨t,htE,ht,extension_admissible_of_full hco (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE⟩

theorem DataU2W8.orderedWitness {m H E} (h : DataU2W8 m H E) {rep : Mask} (hrp : rep = 1536 ∨ rep = 2560)
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) :
    ∃ f : Fin 2, ∃ a b : Fin 6,
      2305 ∈ E.map (renameU2 f a b) ∧ (8450 ∈ E.map (renameU2 f a b) ∨ 8456 ∈ E.map (renameU2 f a b)) := by
  obtain ⟨t,htE,ht,htA⟩ := h.owner hrp hmiss (k:=2304) (by decide)
  obtain ⟨s,hsE,hs,hsA⟩ := h.owner hrp hmiss (k:=8448) (by decide)
  have hft : t ∈ firstOptsU2 := w8_firstOptsU2_exact ▸ List.mem_filter.mpr ⟨ht,htA⟩
  have hfs : s ∈ secondOptsU2 := w8_secondOptsU2_exact ▸ List.mem_filter.mpr ⟨hs,hsA⟩
  have hne : t ≠ s := by
    intro r
    subst s
    have hbad : firstOptsU2.all (fun t => !secondOptsU2.contains t) = true := by decide
    have hn := List.all_eq_true.mp hbad t hft
    simp at hn
    exact hn hfs
  have hl : linearPair t s = true :=
    (linearPairB_eq_true (h.triples t (h.memE htE)).1).mpr
      (h.linear t (h.memE htE) s (h.memE hsE) hne)
  obtain ⟨f,a,b,ht',hs'⟩ := ordered_axisU2 hft hfs hl
  have htm : renameU2 f a b t ∈ E.map (renameU2 f a b) := List.mem_map.mpr ⟨t,htE,rfl⟩
  have hsm : renameU2 f a b s ∈ E.map (renameU2 f a b) := List.mem_map.mpr ⟨s,hsE,rfl⟩
  refine ⟨f,a,b,ht' ▸ htm,?_⟩
  rcases hs' with hs'|hs'
  · exact Or.inl (hs' ▸ hsm)
  · exact Or.inr (hs' ▸ hsm)

set_option maxHeartbeats 0 in
private theorem firstConflictU2W8 :
    broadU2W9.all (fun t => keyIsU2 2304 2305 t || !linearPair t 2305) = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem secondConflict1U2W8 :
    broadU2W9.all (fun t => keyIsU2 8448 8450 t || !linearPair t 8450) = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem secondConflict3U2W8 :
    broadU2W9.all (fun t => keyIsU2 8448 8456 t || !linearPair t 8456) = true := by decide +kernel

theorem DataU2W8.keyIs {m H E} (h : DataU2W8 m H E) {k q t}
    (ht : t ∈ E) (hq : q ∈ E)
    (hcheck : broadU2W9.all (fun t => keyIsU2 k q t || !linearPair t q) = true) :
    keyIsU2 k q t = true := by
  have htC := List.all_eq_true.mp hcheck t (h.cand ht)
  by_cases hEq : t = q
  · simp [hEq,keyIsU2]
  have hl : linearPair t q = true :=
    (linearPairB_eq_true (h.triples t (h.memE ht)).1).mpr
      (h.linear t (h.memE ht) q (h.memE hq) hEq)
  simpa [hl] using htC

theorem DataU2W8.orderedAccept {m H E} (h : DataU2W8 m H E)
    (hfirst : 2305 ∈ E) (hsecond : 8450 ∈ E ∨ 8456 ∈ E) :
    ∀ t ∈ E, acceptU2W9 t = true := by
  intro t ht
  have ht1 := h.keyIs ht hfirst firstConflictU2W8
  unfold acceptU2W9
  rw [ht1]
  rcases hsecond with hr|hr
  · have ht2 := h.keyIs ht hr secondConflict1U2W8
    simpa only [Bool.true_and, Bool.or_eq_true_iff, Bool.or_assoc] using
      (show (fKey t != 8448 || t == 8450 || t == 8456) = true by
        unfold keyIsU2 at ht2
        rw [ht2, Bool.true_or])
  · have ht2 := h.keyIs ht hr secondConflict3U2W8
    have hh : (fKey t != 8448 || t == 8450 || t == 8456) = true := by
      unfold keyIsU2 at ht2
      simpa [Bool.or_assoc, Bool.or_left_comm] using
        (Bool.or_eq_true_iff.mpr (Or.inr ht2) :
          ((t == 8450) || (fKey t != 8448 || t == 8456)) = true)
    simp [hh]

theorem run_filteredU2W8_true {m H E} (h : DataU2W8 m H E)
    {rep : Mask} (hmiss : ∀ t ∈ E, fKey t ≠ rep)
    (hp : ∀ t ∈ E, acceptU2W9 t = true) : cutEval 4 (canonStateU2W8 m rep) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_selectedU2W8 h hmiss
  have hFit' := hFit.filters acceptU2W9 fun z hz =>
    hp z.2 (hPermZ.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hPerm : (seedU2W9 ++ Z.map Prod.snd).Perm H := (hPermZ.append_left _).trans h.perm
  have hNd := hPerm.symm.nodup h.nodup
  have hD : minDegree (seedU2W9 ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPerm]
    exact (search_minDegree_iff H).mpr h.deg
  have hrun := run_of_fits (coherent_of_semantics h.triples h.linear h.noFour h.residue)
    hFit' (fun e he => hPerm.mem_iff.mp he) hNd hD
  rw [hF,hA] at hrun
  exact hrun

theorem renameU2_key (f : Fin 2) (a b : Fin 6) (t : Mask) :
    fKey (renameU2 f a b t) = fKey t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [fKey, Nat.testBit_and]
  by_cases hlo : i < 7
  · have z : ∀ j : Fin 7, (16256 : Nat).testBit j.val = false := by decide +kernel
    simp [z ⟨i,hlo⟩]
  · by_cases hhi : i < 14
    · rw [renameU2_bitF f a b t i (FLabels_mem.mpr ⟨by omega,hhi⟩)]
    · have hp : 2^14 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
      have z : (16256 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
      simp [z]

theorem normalizedU2W8_has_canonical_run {m H E} (h : DataU2W8 m H E) :
    ∃ rep : Mask, (rep = 1536 ∨ rep = 2560) ∧ cutEval 4 (canonStateU2W8 m rep) = true := by
  obtain ⟨p,rep,hrp,hmiss⟩ := h.normalizeMissing
  have hf := h.fR p
  obtain ⟨f,a,b,hfirst,hsecond⟩ := hf.orderedWitness hrp hmiss
  have ha := hf.axis f a b
  have hmissA : ∀ t ∈ (E.map (fRename8 p)).map (renameU2 f a b), fKey t ≠ rep := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    rw [renameU2_key]
    exact hmiss x hx
  exact ⟨rep,hrp,run_filteredU2W8_true ha hmissA (ha.orderedAccept hfirst hsecond)⟩

theorem exclude_DataU2W8 {m : Nat} {H E : List Mask}
    (h1 : cutEval 4 (canonStateU2W8 m 1536) = false)
    (h2 : cutEval 4 (canonStateU2W8 m 2560) = false) : ¬DataU2W8 m H E := by
  intro h
  obtain ⟨rep,hrep,hyes⟩ := normalizedU2W8_has_canonical_run h
  rcases hrep with rfl|rfl <;> simp_all

#print axioms normalizedU2W8_has_canonical_run
#print axioms exclude_DataU2W8
end ShanDenseSearch
