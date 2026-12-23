import ShanDenseFanoU3W7
namespace ShanDenseSearch
open ShanDenseSemantics

def repsW6 : List (List Mask) := [
 [1536,2560,4608],[1536,2560,6144],[1536,2560,8704],[1536,2560,9216],[1536,2560,10240],
 [1536,4608,6144],[1536,4608,8448],[1536,4608,10240],[1536,6144,8448],[1536,6144,8704],
 [1536,6144,9216],[1536,6144,10240],[1536,8704,9216],[1536,8704,10240],[2560,6144,9216],
 [2560,8704,10240],[6144,9216,10240]]

def fkW6 (i : Fin 9) : Mask := fKeys[i.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem triple_orbitsW6_fin : ∀ i j k : Fin 9, i = j ∨ i = k ∨ j = k ∨
    ∃ p : Fin 6, ∃ r ∈ repsW6, r.isPerm [fRename8 p (fkW6 i), fRename8 p (fkW6 j), fRename8 p (fkW6 k)] = true := by
  decide +kernel

theorem triple_orbitsW6 {a b c : Mask} (ha : a ∈ fKeys) (hb : b ∈ fKeys) (hc : c ∈ fKeys)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : Fin 6, ∃ r ∈ repsW6, r.Perm [fRename8 p a, fRename8 p b, fRename8 p c] := by
  have idx {a : Mask} (h : a ∈ fKeys) : ∃ i : Fin 9, fkW6 i = a := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have hi' : i < 9 := by simpa [fKeys] using hi
    exact ⟨⟨i,hi'⟩,by simp [fkW6,List.getElem?_eq_some_iff.mpr ⟨hi,he⟩]⟩
  obtain ⟨i,hA⟩ := idx ha
  obtain ⟨j,hB⟩ := idx hb
  obtain ⟨k,hC⟩ := idx hc
  rcases triple_orbitsW6_fin i j k with hij | hik | hjk | ⟨p,r,hr,h⟩
  · exact False.elim (hab (hA.symm.trans ((congrArg fkW6 hij).trans hB)))
  · exact False.elim (hac (hA.symm.trans ((congrArg fkW6 hik).trans hC)))
  · exact False.elim (hbc (hB.symm.trans ((congrArg fkW6 hjk).trans hC)))
  · exact ⟨p,r,hr,by simpa [hA,hB,hC] using List.isPerm_iff.mp h⟩

def selectedU3W6 (rep : List Mask) : List Slot :=
  rowslotsU3W9.filter fun s => !s.1 || !(rep.contains (fKey s.2.head!))
def tailU3W6 (rep : List Mask) : List Slot := (selectedU3W6 rep).tail

private theorem selectedU3W6_table :
    repsW6.all (fun rep => (selectedU3W6 rep == (true,optsU3W9) :: tailU3W6 rep) &&
        ((tailU3W6 rep).countP Prod.fst == 5)) = true := by decide +kernel

theorem selectedU3W6_head (rep : List Mask) (hr : rep ∈ repsW6) :
    selectedU3W6 rep = (true,optsU3W9) :: tailU3W6 rep :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp selectedU3W6_table rep hr)).1

theorem selectedU3W6_tailCount (rep : List Mask) (hr : rep ∈ repsW6) :
    (tailU3W6 rep).countP Prod.fst = 5 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp selectedU3W6_table rep hr)).2

def canonStateU3W6 (m : Nat) (rep : List Mask) : CutState :=
  let L : List Slot := (true,[2305,2306]) :: tailU3W6 rep
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU3W9)))
  {fuel := L.length, old := seedU3W9, slots := L, nf := 6, na := m-13}

def canonCutU3W6 (m : Nat) (rep : List Mask) (d : Nat) : List CutState :=
  frontier 4 d (canonStateU3W6 m rep)

structure DataU3W6 (m : Nat) (H E : List Mask) : Prop where
  perm : (seedU3W9 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seedU3W9
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seedU3W9
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 6
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 13

theorem DataU3W6.memSeed {m H E} (h : DataU3W6 m H E) : seedU3W9 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU3W6.memE {m H E} (h : DataU3W6 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU3W6.baseNodup {m H E} (h : DataU3W6 m H E) : (seedU3W9 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU3W6.notSeed {m H E} (h : DataU3W6 m H E) {t} (ht : t ∈ E) :
    t ∉ seedU3W9 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU3W6.cover {m H E} (h : DataU3W6 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslotsU3W9, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU3W6.cand {m H E} (h : DataU3W6 m H E) {t} (ht : t ∈ E) :
    t ∈ rowCandidatesU3W8 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU3W6.relabelled {m H E} (h : DataU3W6 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seedU3W9.map (renameMask f)).Perm seedU3W9)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU3W6 m (H.map (renameMask f)) (E.map (renameMask f)) := by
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

theorem DataU3W6.fR {m H E} (h : DataU3W6 m H E) (p : Fin 6) :
    DataU3W6 m (H.map (fRename8 p)) (E.map (fRename8 p)) :=
  h.relabelled (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
    (List.isPerm_iff.mp (fPerm8_seedU3W8 p)) (fun _ ht => (fTableU3W8_row p (h.cand ht)).2)

theorem DataU3W6.aR {m H E} (h : DataU3W6 m H E) (p : Fin 8) :
    DataU3W6 m (H.map (axisMaskU3W9 p)) (E.map (axisMaskU3W9 p)) := by
  have hf : axisMaskU3W9 p = renameMask (axisU3W9 p) := funext (axisMaskU3W9_eq_rename p)
  rw [hf]
  have hp := List.isPerm_iff.mp (axisU3W9_seed_perm p)
  rw [hf] at hp
  exact h.relabelled (axisU3W9 p) (axisU3W9_injective p) (axisU3W9_surjective p)
    (axisU3W9_preserves_A p) hp (fun t _ => by rw [← hf, axisU3W9_tag])

def keySeenU3W6 (E : List Mask) (k : Mask) : Bool := E.any (fun t => fKey t == k)

theorem DataU3W6.missing {m H E} (h : DataU3W6 m H E) :
    ∃ a ∈ fKeys, ∃ b ∈ fKeys, ∃ c ∈ fKeys,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ t ∈ E, fKey t ≠ a) ∧ (∀ t ∈ E, fKey t ≠ b) ∧ (∀ t ∈ E, fKey t ≠ c) := by
  let T := E.filter (hasTwoOn FLabels)
  have hlen : T.length = 6 := by
    simpa [T, List.countP_eq_length_filter] using h.countF
  let seen := fKeys.filter (keySeenU3W6 E)
  let miss := fKeys.filter (fun k => !(keySeenU3W6 E k))
  have hseen : seen ⊆ T.map fKey := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    obtain ⟨t,ht,hte⟩ := List.any_eq_true.mp hk2
    have hEq := beq_iff_eq.mp hte
    obtain ⟨s,hs,hts⟩ := h.cover ht
    have htag := (exactKeyCheckU3W8_row hs hts).2 (hEq.symm ▸ hk1)
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,htag⟩,hEq⟩
  have hsn : seen.Nodup := (show fKeys.Nodup by decide).filter (keySeenU3W6 E)
  have hle := hsn.length_le_of_subset hseen
  rw [List.length_map,hlen] at hle
  have hsum : seen.length + miss.length = 9 := by
    have hs := (List.filter_append_perm (keySeenU3W6 E) fKeys).length_eq
    exact (List.length_append ..).symm.trans (hs.trans (by decide))
  have hm : 3 ≤ miss.length := by omega
  have hnone (k : Mask) (hk : k ∈ miss) : k ∈ fKeys ∧ ∀ t ∈ E, fKey t ≠ k := by
    obtain ⟨hk1,hk2⟩ := List.mem_filter.mp hk
    refine ⟨hk1,fun t ht he => ?_⟩
    have hp : keySeenU3W6 E k = true := List.any_eq_true.mpr ⟨t,ht,beq_iff_eq.mpr he⟩
    simp [hp] at hk2
  have hn : miss.Nodup := (show fKeys.Nodup by decide).filter _
  cases h1 : miss with
  | nil => simp [h1] at hm
  | cons k L =>
    cases L with
    | nil => simp [h1] at hm
    | cons l R =>
      cases R with
      | nil => simp [h1] at hm
      | cons b V =>
        obtain ⟨hk,hk'⟩ := hnone k (by simp [h1])
        obtain ⟨hl,hl'⟩ := hnone l (by simp [h1])
        obtain ⟨hb,hb'⟩ := hnone b (by simp [h1])
        rw [h1] at hn
        refine ⟨k,hk,l,hl,b,hb,?_,?_,?_,hk',hl',hb'⟩
        · intro hEq
          exact (List.nodup_cons.mp hn).1 (by simp [hEq])
        · intro hEq
          exact (List.nodup_cons.mp hn).1 (by simp [hEq])
        · intro hEq
          exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [hEq])

theorem DataU3W6.renameMiss {m H E} (h : DataU3W6 m H E) (p : Fin 6)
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

def missesU3W6 (E rep : List Mask) : Prop :=
    ∀ t ∈ E, fKey t ∉ rep

theorem DataU3W6.normalizeMissing {m H E} (h : DataU3W6 m H E) :
    ∃ p : Fin 6, ∃ rep ∈ repsW6, missesU3W6 (E.map (fRename8 p)) rep := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ma,mb,mc⟩ := h.missing
  obtain ⟨p,rep,hrep,hperm⟩ := triple_orbitsW6 ha hb hc hab hac hbc
  refine ⟨p,rep,hrep,?_⟩
  intro t ht hmem
  have hm := hperm.mem_iff.mp hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ha' | hb' | hc'
  · exact h.renameMiss p ha ma t ht ha'
  · exact h.renameMiss p hb mb t ht hb'
  · exact h.renameMiss p hc mc t ht hc'

theorem selectedU3W6_sub {rep : List Mask} : selectedU3W6 rep ⊆ rowslotsU3W9 :=
  fun _ ht => (List.mem_filter.mp ht).1

theorem selectedU3W6_cover {m H E} (h : DataU3W6 m H E) {rep : List Mask}
    (hmiss : missesU3W6 E rep) {t} (ht : t ∈ E) :
    ∃ s ∈ selectedU3W6 rep, t ∈ s.2 := by
  obtain ⟨s,hs,hts⟩ := h.cover ht
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hts⟩
  cases hsT : s.1 with
  | false => simp
  | true =>
    have hkey := (exactKeyCheckU3W8_row hs hts).1 hsT
    have hh := hmiss t ht
    rw [hkey] at hh
    simpa [hsT] using hh

theorem fit_selectedU3W6 {m H E} (h : DataU3W6 m H E) {rep : List Mask}
    (hmiss : missesU3W6 E rep) :
    ∃ Z, Fits (selectedU3W6 rep) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true)  = 6 ∧ pCount Z false (fun _ => true) = m-13 := by
  have hU : ∀ s ∈ selectedU3W6 rep, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one (U := ALabels) (V := FLabels)
      (fun _ hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide : 7 < 14))
      (fun _ hi => (FLabels_mem.mp hi).2) h.linear (selectedU3W6_sub hs)
      (h.memE hx) (h.memE hy) hxs hys
  obtain ⟨Z,hFit,hP⟩ := exists_fits_perm_of_coverage
    (List.nodup_append.mp h.baseNodup).2.1 (fun _ ht => selectedU3W6_cover h hmiss ht) hU
  have hcount b := hFit.pCount_tag (hasTwoOn FLabels)
    (fun s hs => slot_tag_hasTwoOn ALabels_sep s (selectedU3W6_sub hs)) b
  refine ⟨Z,hFit,hP,?_,?_⟩
  · rw [hcount true, hP.countP_eq, h.countF]
  · rw [hcount false, hP.countP_eq, h.countA]

theorem first_fit_selectedU3W6 {Z : List (Bool × Mask)} {rep : List Mask}
    (hr : rep ∈ repsW6) (hs : Fits (selectedU3W6 rep) Z)
    (hf : pCount Z true (fun _ => true)  = 6) :
    ∃ t rest, Z = (true,t)::rest ∧ t ∈ optsU3W9 ∧ Fits (tailU3W6 rep) rest := by
  rw [selectedU3W6_head rep hr] at hs
  cases hs with
  | skip _ h =>
    have c := fits_count h true (fun _ => true)
    have d : sCount (tailU3W6 rep) true (fun _ => true) ≤ (tailU3W6 rep).countP Prod.fst := by
      unfold sCount
      apply List.countP_mono_left
      intro x _ hx
      simpa using (Bool.and_eq_true_iff.mp hx).1
    rw [selectedU3W6_tailCount rep hr] at d
    omega
  | take _ _ t ht h => exact ⟨t,_,rfl,ht,h⟩

theorem chosen_firstU3W6 {m H E} (h : DataU3W6 m H E) {rep : List Mask}
    (hr : rep ∈ repsW6) (hmiss : missesU3W6 E rep) :
    ∃ t ∈ E, t ∈ firstOwnersU3W9 := by
  obtain ⟨Z,hFit,hPermZ,hF,_⟩ := fit_selectedU3W6 h hmiss
  obtain ⟨t,W,hW,ht,_⟩ := first_fit_selectedU3W6 hr hFit hF
  have htW : t ∈ Z.map Prod.snd := by simp [hW]
  have htE := hPermZ.mem_iff.mp htW
  have hCo := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have htOK := extension_admissible_of_full hCo
    (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE
  exact ⟨t,htE, by rw [firstOwners_filterU3W9]; exact List.mem_filter.mpr ⟨ht,htOK⟩⟩

theorem restricted_selectedU3W6_true {m H E} (h : DataU3W6 m H E) {rep : List Mask}
    (hr : rep ∈ repsW6)
    (hmiss : missesU3W6 E rep)
    (hc : 2305 ∈ E ∨ 2306 ∈ E) : cutEval 4 (canonStateU3W6 m rep) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_selectedU3W6 h hmiss
  obtain ⟨t,W,hW,ht,hfitTail⟩ := first_fit_selectedU3W6 hr hFit hF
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
  have hfit' : Fits ((true,[2305,2306]) :: tailU3W6 rep) Z := by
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

theorem normalizedU3W6_has_canonical_run {m H E} (h : DataU3W6 m H E) :
    ∃ rep ∈ repsW6, cutEval 4 (canonStateU3W6 m rep) = true := by
  obtain ⟨p,rep,hrep,hmiss⟩ := h.normalizeMissing
  have hf := h.fR p
  obtain ⟨t,htE,htFirst⟩ := chosen_firstU3W6 hf hrep hmiss
  obtain ⟨q,hq⟩ := first_owner_orbits_U3W9 t htFirst
  have ha := hf.aR q
  have hmissA : missesU3W6 ((E.map (fRename8 p)).map (axisMaskU3W9 q)) rep := by
    intro t' ht'
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ht'
    rw [aTableU3W8_row q (hf.cand ha')]
    exact hmiss a ha'
  have hmem : axisMaskU3W9 q t ∈ (E.map (fRename8 p)).map (axisMaskU3W9 q) :=
    List.mem_map.mpr ⟨t,htE,rfl⟩
  refine ⟨rep,hrep,restricted_selectedU3W6_true ha hrep hmissA ?_⟩
  rcases hq with he|he
  · exact Or.inl (he ▸ hmem)
  · exact Or.inr (he ▸ hmem)

theorem complete_canonCutU3W6 {m : Nat} {rep : List Mask} (d : Nat)
    (h : ∀ i < (canonCutU3W6 m rep d).length,
      cutAt 4 (canonCutU3W6 m rep d) i = false) : cutEval 4 (canonStateU3W6 m rep) = false := by
  rw [← frontier_correct 4 d]
  exact cutAny_false h

theorem exclude_DataU3W6 {m : Nat} {H E : List Mask}
    (hAll : ∀ rep ∈ repsW6, cutEval 4 (canonStateU3W6 m rep) = false) : ¬DataU3W6 m H E := by
  intro h
  obtain ⟨rep,hrep,hyes⟩ := normalizedU3W6_has_canonical_run h
  rw [hAll rep hrep] at hyes
  contradiction


#print axioms triple_orbitsW6
#print axioms normalizedU3W6_has_canonical_run
#print axioms exclude_DataU3W6
end ShanDenseSearch
