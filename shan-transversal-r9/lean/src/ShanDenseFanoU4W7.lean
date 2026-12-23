import ShanDenseFanoU4W8

namespace ShanDenseSearch
open ShanDenseSemantics

def repsW7 : List (Mask × Mask) :=
  [(1536,9216),(4608,8448),(1536,2560),(1536,6144),(1536,10240),(1536,4608),
   (1536,8704),(2560,8704)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pair_orbitsW7_fin : ∀ i j : Fin 9, i = j ∨ ∃ p : Fin 6,
    (fRename8 p (fKeys[i.val]?.getD 0), fRename8 p (fKeys[j.val]?.getD 0)) ∈ repsW7 ∨
    (fRename8 p (fKeys[j.val]?.getD 0), fRename8 p (fKeys[i.val]?.getD 0)) ∈ repsW7 := by
  decide +kernel

theorem pair_orbitsW7 {k l : Mask} (hk : k ∈ fKeys) (hl : l ∈ fKeys) (hne : k ≠ l) :
    ∃ p : Fin 6, (fRename8 p k, fRename8 p l) ∈ repsW7 ∨
      (fRename8 p l, fRename8 p k) ∈ repsW7 := by
  obtain ⟨i,hi,hik⟩ := List.mem_iff_getElem.mp hk
  obtain ⟨j,hj,hjl⟩ := List.mem_iff_getElem.mp hl
  have hi9 : i < 9 := by simpa [fKeys] using hi
  have hj9 : j < 9 := by simpa [fKeys] using hj
  have heI : fKeys[i]? = some k := List.getElem?_eq_some_iff.mpr ⟨hi,hik⟩
  have heJ : fKeys[j]? = some l := List.getElem?_eq_some_iff.mpr ⟨hj,hjl⟩
  rcases pair_orbitsW7_fin ⟨i,hi9⟩ ⟨j,hj9⟩ with he | he
  · have hv := congrArg Fin.val he
    simp only at hv
    subst j
    rw [heI] at heJ
    exact False.elim (hne (Option.some.inj heJ))
  · simpa [heI,heJ] using he

def selected7 (rep : Mask × Mask) : List Slot :=
  rowslots2449.filter fun s => !s.1 || (fKey s.2.head! != rep.1 && fKey s.2.head! != rep.2)
def tail7 (rep : Mask × Mask) : List Slot := (selected7 rep).tail

theorem selected7_head (rep : Mask × Mask) (hr : rep ∈ repsW7) :
    selected7 rep = (true,opts2449) :: tail7 rep := by
  simp [repsW7] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem selected7_tailCount (rep : Mask × Mask) (hr : rep ∈ repsW7) :
    (tail7 rep).countP Prod.fst = 6 := by
  simp [repsW7] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def canonStateU4W7 (m : Nat) (rep : Mask × Mask) : CutState :=
  let L : List Slot := (true,[2305,2308]) :: tail7 rep
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seed2449)))
  {fuel := L.length, old := seed2449, slots := L, nf := 7, na := m-15}

def canonCutU4W7 (m : Nat) (rep : Mask × Mask) (d : Nat) : List CutState :=
  frontier 4 d (canonStateU4W7 m rep)

structure DataU4W7 (m : Nat) (H E : List Mask) : Prop where
  perm : (seed2449 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed2449
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed2449
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 7
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 15

theorem DataU4W7.memSeed {m H E} (h : DataU4W7 m H E) : seed2449 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU4W7.memE {m H E} (h : DataU4W7 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU4W7.baseNodup {m H E} (h : DataU4W7 m H E) : (seed2449 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU4W7.notSeed {m H E} (h : DataU4W7 m H E) {t} (ht : t ∈ E) :
    t ∉ seed2449 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU4W7.cover {m H E} (h : DataU4W7 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslots2449, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU4W7.cand {m H E} (h : DataU4W7 m H E) {t} (ht : t ∈ E) :
    t ∈ rowCandidatesU4 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU4W7.relabelled {m H E} (h : DataU4W7 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seed2449.map (renameMask f)).Perm seed2449)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU4W7 m (H.map (renameMask f)) (E.map (renameMask f)) := by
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

theorem DataU4W7.fR {m H E} (h : DataU4W7 m H E) (p : Fin 6) :
    DataU4W7 m (H.map (fRename8 p)) (E.map (fRename8 p)) :=
  h.relabelled (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
    (List.isPerm_iff.mp (fPerm8_seed p)) (fun _ ht => (fTable8_row p (h.cand ht)).2)

theorem DataU4W7.aR {m H E} (h : DataU4W7 m H E) (p : Fin 4) :
    DataU4W7 m (H.map (axisMask p)) (E.map (axisMask p)) := by
  have hf : axisMask p = renameMask (axis2449 p) := funext (axisMask_eq_rename p)
  rw [hf]
  have hp := List.isPerm_iff.mp (axis2449_seed_perm p)
  rw [hf] at hp
  exact h.relabelled (axis2449 p) (axis2449_injective p) (axis2449_surjective p)
    (axis2449_preserves_A p) hp (fun t _ => by rw [← hf, axis2449_tag])


def keySeenW7 (E : List Mask) (k : Mask) : Bool := E.any (fun t => fKey t == k)

theorem DataU4W7.missing {m H E} (h : DataU4W7 m H E) :
    ∃ k ∈ fKeys, ∃ l ∈ fKeys, k ≠ l ∧
      (∀ t ∈ E, fKey t ≠ k) ∧ (∀ t ∈ E, fKey t ≠ l) := by
  let T := E.filter (hasTwoOn FLabels)
  have hlen : T.length = 7 := by
    simpa [T, List.countP_eq_length_filter] using h.countF
  let seen := fKeys.filter (keySeenW7 E)
  let miss := fKeys.filter (fun k => !(keySeenW7 E k))
  have hseen : seen ⊆ T.map fKey := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    obtain ⟨t,ht,hte⟩ := List.any_eq_true.mp hk2
    have hEq := beq_iff_eq.mp hte
    obtain ⟨s,hs,hts⟩ := h.cover ht
    have htag := (exactKeyCheck8_row hs hts).2 (hEq.symm ▸ hk1)
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,htag⟩,hEq⟩
  have hsn : seen.Nodup := (show fKeys.Nodup by decide).filter (keySeenW7 E)
  have hle := hsn.length_le_of_subset hseen
  rw [List.length_map,hlen] at hle
  have hsum : seen.length + miss.length = 9 := by
    have hs := (List.filter_append_perm (keySeenW7 E) fKeys).length_eq
    exact (List.length_append ..).symm.trans (hs.trans (by decide))
  have hm : 2 ≤ miss.length := by omega
  have hnone (k : Mask) (hk : k ∈ miss) : k ∈ fKeys ∧ ∀ t ∈ E, fKey t ≠ k := by
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    refine ⟨hk1,fun t ht he => ?_⟩
    have hp : keySeenW7 E k = true := List.any_eq_true.mpr ⟨t,ht,beq_iff_eq.mpr he⟩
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

theorem DataU4W7.renameMiss {m H E} (h : DataU4W7 m H E) (p : Fin 6)
    {k : Mask} (hk : k ∈ fKeys) (hm : ∀ t ∈ E, fKey t ≠ k) :
    ∀ t ∈ E.map (fRename8 p), fKey t ≠ fRename8 p k := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  rw [(fTable8_row p (h.cand ha)).1]
  intro he
  have Aa : fKey a < 2^14 :=
    Nat.lt_of_le_of_lt Nat.and_le_left ((h.triples a (h.memE ha)).1)
  have Kk : k < 2^14 := by
    have hb : fKeys.all (fun q => q < 2^14) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb k hk)
  exact hm a ha (rename_inj_bounded (fPerm8_inj p) Aa Kk he)

def misses7 (E : List Mask) (rep : Mask × Mask) : Prop :=
    ∀ t ∈ E, fKey t ≠ rep.1 ∧ fKey t ≠ rep.2

theorem DataU4W7.normalizeMissing {m H E} (h : DataU4W7 m H E) :
    ∃ p : Fin 6, ∃ rep ∈ repsW7, misses7 (E.map (fRename8 p)) rep := by
  obtain ⟨k,hk,l,hl,hkl,hk',hl'⟩ := h.missing
  obtain ⟨p,hp | hp⟩ := pair_orbitsW7 hk hl hkl
  · exact ⟨p,_,hp,fun t ht => ⟨h.renameMiss p hk hk' t ht,h.renameMiss p hl hl' t ht⟩⟩
  · exact ⟨p,_,hp,fun t ht => ⟨h.renameMiss p hl hl' t ht,h.renameMiss p hk hk' t ht⟩⟩

theorem selected7_sub {rep : Mask × Mask} : selected7 rep ⊆ rowslots2449 :=
  fun _ ht => (List.mem_filter.mp ht).1

theorem selected7_cover {m H E} (h : DataU4W7 m H E) {rep : Mask × Mask}
    (hmiss : misses7 E rep) {t} (ht : t ∈ E) :
    ∃ s ∈ selected7 rep, t ∈ s.2 := by
  obtain ⟨s,hs,hts⟩ := h.cover ht
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hts⟩
  cases hsT : s.1 with
  | false => simp
  | true =>
    have hkey := (exactKeyCheck8_row hs hts).1 hsT
    have hh := hmiss t ht
    rw [hkey] at hh
    simpa [hsT] using hh

theorem fit_selected7 {m H E} (h : DataU4W7 m H E) {rep : Mask × Mask}
    (hmiss : misses7 E rep) :
    ∃ Z, Fits (selected7 rep) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true)  = 7 ∧ pCount Z false (fun _ => true) = m-15 := by
  have hU : ∀ s ∈ selected7 rep, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear (selected7_sub hs)
      (h.memE hx) (h.memE hy) hxs hys
  obtain ⟨Z,hFit,hP⟩ := exists_fits_perm_of_coverage
    (List.nodup_append.mp h.baseNodup).2.1 (fun _ ht => selected7_cover h hmiss ht) hU
  have hcount b := hFit.pCount_tag (hasTwoOn FLabels)
    (fun s hs => slot_tag_hasTwoOn ALabels_sep s (selected7_sub hs)) b
  refine ⟨Z,hFit,hP,?_,?_⟩
  · rw [hcount true, hP.countP_eq, h.countF]
  · rw [hcount false, hP.countP_eq, h.countA]

theorem first_fit_selected7 {Z : List (Bool × Mask)} {rep : Mask × Mask}
    (hr : rep ∈ repsW7) (hs : Fits (selected7 rep) Z)
    (hf : pCount Z true (fun _ => true)  = 7) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ opts2449 ∧ Fits (tail7 rep) rest := by
  rw [selected7_head rep hr] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount (tail7 rep) true (fun _ => true) ≤ (tail7 rep).countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [selected7_tailCount rep hr] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem chosen_first7 {m H E} (h : DataU4W7 m H E) {rep : Mask × Mask}
    (hr : rep ∈ repsW7) (hmiss : misses7 E rep) :
    ∃ t ∈ E, t ∈ firstOwners := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_selected7 h hmiss
  obtain ⟨t,W,hW,ht,_⟩ := first_fit_selected7 hr hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE
  exact ⟨t,htE, by rw [firstOwners_filter2449]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

theorem restricted_selected7_true {m H E} (h : DataU4W7 m H E) {rep : Mask × Mask}
    (hr : rep ∈ repsW7)
    (hmiss : misses7 E rep)
    (hc : 2305 ∈ E ∨ 2308 ∈ E) : cutEval 4 (canonStateU4W7 m rep) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_selected7 h hmiss
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fit_selected7 hr hFit hF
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
  have hfit' : Fits ((true,[2305,2308]) :: tail7 rep) Z := by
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

theorem normalizedU4W7_has_canonical_run {m H E} (h : DataU4W7 m H E) :
    ∃ rep ∈ repsW7, cutEval 4 (canonStateU4W7 m rep) = true := by
  obtain ⟨p,rep,hrep,hmiss⟩ := h.normalizeMissing
  have hf := h.fR p
  obtain ⟨t,htE,htFirst⟩ := chosen_first7 hf hrep hmiss
  obtain ⟨q,hq⟩ := first_owner_orbits t htFirst
  have ha := hf.aR q
  have hmissA : misses7 ((E.map (fRename8 p)).map (axisMask q)) rep := by
    intro t' ht'
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ht'
    rw [aTable8_row q (hf.cand ha')]
    exact hmiss a ha'
  have hmem : axisMask q t ∈ (E.map (fRename8 p)).map (axisMask q) :=
    List.mem_map.mpr ⟨t,htE,rfl⟩
  refine ⟨rep,hrep,restricted_selected7_true ha hrep hmissA ?_⟩
  rcases hq with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

theorem complete_canonCutU4W7 {m : Nat} {rep : Mask × Mask} (d : Nat)
    (h : ∀ i < (canonCutU4W7 m rep d).length,
      cutAt 4 (canonCutU4W7 m rep d) i = false) : cutEval 4 (canonStateU4W7 m rep) = false := by
  rw [← frontier_correct 4 d]
  exact cutAny_false h

theorem exclude_DataU4W7 {m : Nat} {H E : List Mask}
    (hAll : ∀ rep ∈ repsW7, cutEval 4 (canonStateU4W7 m rep) = false) : ¬DataU4W7 m H E := by
  intro h
  obtain ⟨rep,hrep,hyes⟩ := normalizedU4W7_has_canonical_run h
  rw [hAll rep hrep] at hyes
  contradiction

def ownerCutU4W7 (m : Nat) (rep : Mask × Mask) (j d : Nat) : List CutState :=
  match (canonCutU4W7 m rep 1)[j]? with
  | none => []
  | some s => frontier 4 d s

theorem ownerCutU4W7_correct (m : Nat) (rep : Mask × Mask) (j d : Nat) :
    (ownerCutU4W7 m rep j d).any (cutEval 4) =
    cutAt 4 (canonCutU4W7 m rep 1) j := by
  unfold ownerCutU4W7 cutAt
  cases h : (canonCutU4W7 m rep 1)[j]? with
  | none => rfl
  | some s => exact frontier_correct 4 d s

theorem complete_ownerCutU4W7 {m j : Nat} {rep : Mask × Mask} (d : Nat)
    (h : ∀ i < (ownerCutU4W7 m rep j d).length,
      cutAt 4 (ownerCutU4W7 m rep j d) i = false) :
    cutAt 4 (canonCutU4W7 m rep 1) j = false := by
  rw [← ownerCutU4W7_correct m rep j d]
  exact cutAny_false h


#print axioms pair_orbitsW7
#print axioms normalizedU4W7_has_canonical_run
#print axioms exclude_DataU4W7
#print axioms complete_ownerCutU4W7
end ShanDenseSearch
