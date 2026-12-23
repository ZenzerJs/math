import U4W8RecoveryPerm0
import U4W8RecoveryPerm1
import U4W8RecoveryPerm2
import U4W8RecoveryPerm3
import U4W8RecoveryPerm4
import U4W8RecoveryPerm5
namespace ShanDenseSearch
open ShanDenseSemantics
private theorem fTable8_true : fTable8 = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hr : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 := by omega
  rcases hr with h|h|h|h|h|h
  · have he : p = (⟨0, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_0
  · have he : p = (⟨1, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_1
  · have he : p = (⟨2, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_2
  · have he : p = (⟨3, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_3
  · have he : p = (⟨4, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_4
  · have he : p = (⟨5, by decide⟩ : Fin 6) := Fin.ext h
    rw [he]
    exact fTable8_recovery_5

theorem fTable8_row {t : Mask} (p : Fin 6) (ht : t ∈ rowCandidatesU4) :
    fKey (fRename8 p t) = fRename8 p (fKey t) ∧
      hasTwoOn FLabels (fRename8 p t) = hasTwoOn FLabels t := by
  have h := List.all_eq_true.mp fTable8_true p (by simp)
  simpa using List.all_eq_true.mp h t ht

def aTable8 : Bool :=
  (List.finRange 4).all fun p => rowCandidatesU4.all fun t =>
    (fKey (axisMask p t) == fKey t)

set_option maxHeartbeats 0 in
private theorem aTable8_true : aTable8 = true := by decide +kernel

theorem aTable8_row {t : Mask} (p : Fin 4) (ht : t ∈ rowCandidatesU4) :
    fKey (axisMask p t) = fKey t := by
  have h := List.all_eq_true.mp aTable8_true p (by simp)
  simpa using List.all_eq_true.mp h t ht

def exactKeyCheck8 : Bool :=
  rowslots2449.all fun s => s.2.all fun t =>
    (fKey t == fKey s.2.head! || !s.1) &&
    (!(fKeys.contains (fKey t)) || hasTwoOn FLabels t)

set_option maxHeartbeats 0 in
private theorem exactKeyCheck8_true : exactKeyCheck8 = true := by decide +kernel

theorem exactKeyCheck8_row {s : Slot} {t : Mask} (hs : s ∈ rowslots2449) (ht : t ∈ s.2) :
    (s.1 = true → fKey t = fKey s.2.head!) ∧
    (fKey t ∈ fKeys → hasTwoOn FLabels t = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp exactKeyCheck8_true s hs) t ht
  rcases Bool.and_eq_true_iff.mp h with ⟨ha,hb⟩
  constructor
  · intro hh
    simpa [hh] using ha
  · intro hh
    simpa [hh] using hb

def selected8 (rep : Mask) : List Slot :=
  rowslots2449.filter fun s => !s.1 || fKey s.2.head! != rep
def tail8 (rep : Mask) : List Slot := (selected8 rep).tail

theorem selected8_head (rep : Mask) (hr : rep = 1536 ∨ rep = 2560) :
    selected8 rep = (true,opts2449) :: tail8 rep := by
  rcases hr with rfl|rfl <;> decide +kernel

theorem selected8_tailCount (rep : Mask) (hr : rep = 1536 ∨ rep = 2560) :
    (tail8 rep).countP Prod.fst = 7 := by
  rcases hr with rfl|rfl <;> decide +kernel

def canonStateU4W8 (m : Nat) (rep : Mask) : CutState :=
  let L : List Slot := (true,[2305,2308]) :: tail8 rep
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seed2449)))
  {fuel := L.length, old := seed2449, slots := L, nf := 8, na := m-16}

def canonCutU4W8 (m : Nat) (rep : Mask) (d : Nat) : List CutState :=
  frontier 4 d (canonStateU4W8 m rep)

#print axioms fPerm8_seed
#print axioms fKey_orbit
#print axioms fTable8_row
#print axioms aTable8_row
#print axioms exactKeyCheck8_row
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

structure DataU4W8 (m : Nat) (H E : List Mask) : Prop where
  perm : (seed2449 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed2449
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed2449
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 8
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 16

theorem DataU4W8.memSeed {m H E} (h : DataU4W8 m H E) : seed2449 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU4W8.memE {m H E} (h : DataU4W8 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU4W8.baseNodup {m H E} (h : DataU4W8 m H E) : (seed2449 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU4W8.notSeed {m H E} (h : DataU4W8 m H E) {t} (ht : t ∈ E) :
    t ∉ seed2449 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU4W8.cover {m H E} (h : DataU4W8 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslots2449, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU4W8.cand {m H E} (h : DataU4W8 m H E) {t} (ht : t ∈ E) :
    t ∈ rowCandidatesU4 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU4W8.relabelled {m H E} (h : DataU4W8 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seed2449.map (renameMask f)).Perm seed2449)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU4W8 m (H.map (renameMask f)) (E.map (renameMask f)) := by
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

theorem DataU4W8.fR {m H E} (h : DataU4W8 m H E) (p : Fin 6) :
    DataU4W8 m (H.map (fRename8 p)) (E.map (fRename8 p)) :=
  h.relabelled (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
    (List.isPerm_iff.mp (fPerm8_seed p)) (fun _ ht => (fTable8_row p (h.cand ht)).2)

theorem DataU4W8.aR {m H E} (h : DataU4W8 m H E) (p : Fin 4) :
    DataU4W8 m (H.map (axisMask p)) (E.map (axisMask p)) := by
  have hf : axisMask p = renameMask (axis2449 p) := funext (axisMask_eq_rename p)
  rw [hf]
  have hp := List.isPerm_iff.mp (axis2449_seed_perm p)
  rw [hf] at hp
  exact h.relabelled (axis2449 p) (axis2449_injective p) (axis2449_surjective p)
    (axis2449_preserves_A p) hp (fun t _ => by rw [← hf, axis2449_tag])

theorem DataU4W8.missing {m H E} (h : DataU4W8 m H E) :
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
      have htag := (exactKeyCheck8_row hs hts).2 (heq.symm ▸ hk)
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,htag⟩,heq⟩
    · exact False.elim (he ⟨k,hk,fun t ht eq => hsome ⟨t,ht,eq⟩⟩)
  have hh := (show fKeys.Nodup by decide).length_le_of_subset sub
  simp [fKeys, hlen] at hh

theorem DataU4W8.normalizeMissing {m H E} (h : DataU4W8 m H E) :
    ∃ p : Fin 6, ∃ rep : Mask, (rep = 1536 ∨ rep = 2560) ∧
      (∀ t ∈ E.map (fRename8 p), fKey t ≠ rep) := by
  obtain ⟨k,hk,hmiss⟩ := h.missing
  obtain ⟨p,hrep⟩ := fKey_orbit k hk
  refine ⟨p,fRename8 p k,hrep,?_⟩
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  rw [(fTable8_row p (h.cand ha)).1]
  intro he
  have Aa : fKey a < 2^14 :=
    Nat.lt_of_le_of_lt Nat.and_le_left ((h.triples a (h.memE ha)).1)
  have Kk : k < 2^14 := by
    have hb : fKeys.all (fun q => q < 2^14) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb k hk)
  exact hmiss a ha (rename_inj_bounded (fPerm8_inj p) Aa Kk he)

#print axioms DataU4W8.relabelled
#print axioms DataU4W8.missing
#print axioms DataU4W8.normalizeMissing
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

theorem selected8_sub {rep : Mask} : selected8 rep ⊆ rowslots2449 :=
  fun _ ht => (List.mem_filter.mp ht).1

theorem selected8_cover {m H E} (h : DataU4W8 m H E) {rep : Mask}
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) {t} (ht : t ∈ E) :
    ∃ s ∈ selected8 rep, t ∈ s.2 := by
  obtain ⟨s,hs,hts⟩ := h.cover ht
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hts⟩
  cases hsT : s.1 with
  | false => simp
  | true =>
    have hkey := (exactKeyCheck8_row hs hts).1 hsT
    have hh := hmiss t ht
    rw [hkey] at hh
    simpa [hsT] using hh

theorem fit_selected8 {m H E} (h : DataU4W8 m H E) {rep : Mask}
    (hmiss : ∀ t ∈ E, fKey t ≠ rep) :
    ∃ Z, Fits (selected8 rep) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true) = 8 ∧ pCount Z false (fun _ => true) = m-16 := by
  have hU : ∀ s ∈ selected8 rep, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear (selected8_sub hs)
      (h.memE hx) (h.memE hy) hxs hys
  obtain ⟨Z,hFit,hP⟩ := exists_fits_perm_of_coverage
    (List.nodup_append.mp h.baseNodup).2.1 (fun _ ht => selected8_cover h hmiss ht) hU
  have hcount b := hFit.pCount_tag (hasTwoOn FLabels)
    (fun s hs => slot_tag_hasTwoOn ALabels_sep s (selected8_sub hs)) b
  refine ⟨Z,hFit,hP,?_,?_⟩
  · rw [hcount true, hP.countP_eq, h.countF]
  · rw [hcount false, hP.countP_eq, h.countA]

theorem first_fit_selected8 {Z : List (Bool × Mask)} {rep : Mask}
    (hr : rep = 1536 ∨ rep = 2560) (hs : Fits (selected8 rep) Z)
    (hf : pCount Z true (fun _ => true) = 8) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ opts2449 ∧ Fits (tail8 rep) rest := by
  rw [selected8_head rep hr] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount (tail8 rep) true (fun _ => true) ≤ (tail8 rep).countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [selected8_tailCount rep hr] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem chosen_first8 {m H E} (h : DataU4W8 m H E) {rep : Mask}
    (hr : rep = 1536 ∨ rep = 2560) (hmiss : ∀ t ∈ E, fKey t ≠ rep) :
    ∃ t ∈ E, t ∈ firstOwners := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_selected8 h hmiss
  obtain ⟨t,W,hW,ht,_⟩ := first_fit_selected8 hr hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE
  exact ⟨t,htE, by rw [firstOwners_filter2449]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

theorem restricted_selected8_true {m H E} (h : DataU4W8 m H E) {rep : Mask}
    (hr : rep = 1536 ∨ rep = 2560)
    (hmiss : ∀ t ∈ E, fKey t ≠ rep)
    (hc : 2305 ∈ E ∨ 2308 ∈ E) : cutEval 4 (canonStateU4W8 m rep) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_selected8 h hmiss
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fit_selected8 hr hFit hF
  have htZ : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htZ
  have hs : (true,opts2449) ∈ rowslots2449 := by rw [rowslots_head2449]; simp
  have eq_of_two (q : Mask) (hqE : q ∈ E) (hqS : q ∈ opts2449) : t = q :=
    slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7<14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear hs (h.memE htE) (h.memE hqE) ht hqS
  have hrep : t ∈ ([2305,2308] : List Mask) := by
    rcases hc with h0|h2
    · have he := eq_of_two 2305 h0 (by decide); simp [he]
    · have he := eq_of_two 2308 h2 (by decide); simp [he]
  have hfit' : Fits ((true,[2305,2308]) :: tail8 rep) Z := by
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
  rw [hF,hA] at hRun
  exact hRun

theorem normalizedU4W8_has_canonical_run {m H E} (h : DataU4W8 m H E) :
    ∃ rep : Mask, (rep = 1536 ∨ rep = 2560) ∧ cutEval 4 (canonStateU4W8 m rep) = true := by
  obtain ⟨p,rep,hrep,hmiss⟩ := h.normalizeMissing
  have hf := h.fR p
  obtain ⟨t,htE,htFirst⟩ := chosen_first8 hf hrep hmiss
  obtain ⟨q,hq⟩ := first_owner_orbits t htFirst
  have ha := hf.aR q
  have hmissA : ∀ t' ∈ (E.map (fRename8 p)).map (axisMask q), fKey t' ≠ rep := by
    intro t' ht'
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ht'
    rw [aTable8_row q (hf.cand ha')]
    exact hmiss a ha'
  have hmem : axisMask q t ∈ (E.map (fRename8 p)).map (axisMask q) :=
    List.mem_map.mpr ⟨t,htE,rfl⟩
  refine ⟨rep,hrep,restricted_selected8_true ha hrep hmissA ?_⟩
  rcases hq with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

theorem complete_canonCutU4W8 {m rep : Nat} (d : Nat)
    (h : ∀ i < (canonCutU4W8 m rep d).length,
      cutAt 4 (canonCutU4W8 m rep d) i = false) : cutEval 4 (canonStateU4W8 m rep) = false := by
  rw [← frontier_correct 4 d]
  exact cutAny_false h

theorem exclude_DataU4W8 {m : Nat} {H E : List Mask}
    (h1 : cutEval 4 (canonStateU4W8 m 1536) = false)
    (h2 : cutEval 4 (canonStateU4W8 m 2560) = false) : ¬DataU4W8 m H E := by
  intro h
  obtain ⟨rep,hrep,hyes⟩ := normalizedU4W8_has_canonical_run h
  rcases hrep with rfl|rfl <;> simp_all

#print axioms fit_selected8
#print axioms normalizedU4W8_has_canonical_run
#print axioms complete_canonCutU4W8
#print axioms exclude_DataU4W8
end ShanDenseSearch
namespace ShanDenseSearch
def ownerCutU4W8 (m rep j d : Nat) : List CutState :=
  match (canonCutU4W8 m rep 1)[j]? with
  | none => []
  | some s => frontier 4 d s

theorem ownerCutU4W8_correct (m rep j d : Nat) :
    (ownerCutU4W8 m rep j d).any (cutEval 4) =
    cutAt 4 (canonCutU4W8 m rep 1) j := by
  unfold ownerCutU4W8 cutAt
  cases h : (canonCutU4W8 m rep 1)[j]? with
  | none => rfl
  | some s => exact frontier_correct 4 d s

theorem complete_ownerCutU4W8 {m rep j : Nat} (d : Nat)
    (h : ∀ i < (ownerCutU4W8 m rep j d).length,
      cutAt 4 (ownerCutU4W8 m rep j d) i = false) :
    cutAt 4 (canonCutU4W8 m rep 1) j = false := by
  rw [← ownerCutU4W8_correct m rep j d]
  exact cutAny_false h

#print axioms ownerCutU4W8_correct
#print axioms complete_ownerCutU4W8
end ShanDenseSearch

