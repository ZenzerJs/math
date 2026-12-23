import ShanDenseFanoU3W9CycleBridge

namespace ShanDenseSearch
open ShanDenseSemantics

def seedU2W9 : List Mask := aSeed 2 ++ fanoSeed
def rowslotsU2W9 : List Slot := slotFamily seedU2W9 ALabels FLabels
def broadU2W9 : List Mask := rowslotsU2W9.flatMap Prod.snd

def swapU2 (i : Label) : Label :=
  if h : i.val < 3 then ⟨i.val + 3,by omega⟩
  else if h' : i.val < 6 then ⟨i.val - 3,by omega⟩ else i

def axisU2 (f : Fin 2) (a b : Fin 6) (i : Label) : Label :=
  aPerm a b (if f.val = 0 then i else swapU2 i)

def renameU2 (f : Fin 2) (a b : Fin 6) (t : Mask) : Mask :=
  renameMask (axisU2 f a b) t

theorem swapU2_inj : Function.Injective swapU2 := by
  change ∀ i j : Label, swapU2 i = swapU2 j → i = j
  decide +kernel
theorem swapU2_surj : Function.Surjective swapU2 := by
  change ∀ j : Label, ∃ i : Label, swapU2 i = j
  decide +kernel

theorem axisU2_inj (f : Fin 2) (a b : Fin 6) : Function.Injective (axisU2 f a b) := by
  by_cases h : f.val = 0
  · have he : axisU2 f a b = aPerm a b := funext fun i => by simp [axisU2,h]
    exact he.symm ▸ aPerm_injective a b
  · have he : axisU2 f a b = aPerm a b ∘ swapU2 := funext fun i => by simp [axisU2,h]
    exact he.symm ▸ (aPerm_injective a b).comp swapU2_inj

theorem axisU2_surj (f : Fin 2) (a b : Fin 6) : Function.Surjective (axisU2 f a b) := by
  by_cases h : f.val = 0
  · have he : axisU2 f a b = aPerm a b := funext fun i => by simp [axisU2,h]
    exact he.symm ▸ aPerm_surjective a b
  · have he : axisU2 f a b = aPerm a b ∘ swapU2 := funext fun i => by simp [axisU2,h]
    exact he.symm ▸ (aPerm_surjective a b).comp swapU2_surj

theorem swapU2_side : ∀ i : Label, (swapU2 i).val < 7 ↔ i.val < 7 := by decide +kernel

theorem axisU2_side (f : Fin 2) (a b : Fin 6) (i : Label) :
    (axisU2 f a b i).val < 7 ↔ i.val < 7 := by
  unfold axisU2
  split
  · exact aPerm_preserves_A a b i
  · exact (aPerm_preserves_A a b (swapU2 i)).trans (swapU2_side i)

theorem axisU2_fixF (f : Fin 2) (a b : Fin 6) {i : Label} (hi : 7 ≤ i.val) :
    axisU2 f a b i = i := by
  have h0 : ¬i.val < 3 := by omega
  have h1 : ¬i.val < 6 := by omega
  simp [axisU2,swapU2,aPerm,h0,h1]

set_option maxHeartbeats 0 in
theorem seedU2_axis : ∀ f : Fin 2, ∀ a b : Fin 6,
    (seedU2W9.map (renameU2 f a b)).isPerm seedU2W9 = true := by decide +kernel

theorem renameU2_bitF (f : Fin 2) (a b : Fin 6) (t : Mask) (i : Nat) (hi : i ∈ FLabels) :
    (renameU2 f a b t).testBit i = t.testBit i := by
  obtain ⟨hlo,hhi⟩ := FLabels_mem.mp hi
  let j : Label := ⟨i,hhi⟩
  have hp := testBit_rename_at (axisU2_inj f a b) t j
  rw [axisU2_fixF f a b (i := j) hlo] at hp
  exact hp

theorem renameU2_tag (f : Fin 2) (a b : Fin 6) (t : Mask) :
    hasTwoOn FLabels (renameU2 f a b t) = hasTwoOn FLabels t := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasTwoOn_true]
  constructor
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(renameU2_bitF f a b t i hi).symm.trans hi',
      (renameU2_bitF f a b t j hj).symm.trans hj'⟩
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    exact ⟨i,hi,j,hj,hij,(renameU2_bitF f a b t i hi).trans hi',
      (renameU2_bitF f a b t j hj).trans hj'⟩

def twoKeysU2 : List Mask := [2304,8448]
def firstOptsU2 : List Mask := [2305,2306,2308,2312,2320,2336]
def secondOptsU2 : List Mask := [8449,8450,8452,8456,8464,8480]

set_option maxHeartbeats 0 in
private theorem two_slot_certU2 :
    twoKeysU2.all (fun k => rowslotsU2W9.contains (cycleSlotsU3 k)) = true := by decide +kernel

private theorem firstOptsU2_exact :
    (cycleSlotsU3 2304).2.filter (admissible 4 seedU2W9) = firstOptsU2 := by decide +kernel
private theorem secondOptsU2_exact :
    (cycleSlotsU3 8448).2.filter (admissible 4 seedU2W9) = secondOptsU2 := by decide +kernel
private theorem fSlotCountU2 : rowslotsU2W9.countP Prod.fst = 9 := by decide +kernel

def ordered_axis_checkU2 : Bool :=
  firstOptsU2.all (fun t => secondOptsU2.all (fun s =>
    !linearPair t s ||
    (List.finRange 2).any (fun f => (List.finRange 6).any (fun a => (List.finRange 6).any (fun b =>
      renameU2 f a b t == 2305 &&
      (renameU2 f a b s == 8450 || renameU2 f a b s == 8456))))))

set_option maxHeartbeats 0 in
private theorem ordered_axis_checkU2_true : ordered_axis_checkU2 = true := by decide +kernel

theorem ordered_axisU2 {t s : Mask} (ht : t ∈ firstOptsU2) (hs : s ∈ secondOptsU2)
    (hl : linearPair t s = true) :
    ∃ f : Fin 2, ∃ a b : Fin 6, renameU2 f a b t = 2305 ∧
      (renameU2 f a b s = 8450 ∨ renameU2 f a b s = 8456) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ordered_axis_checkU2_true t ht) s hs
  have hm : ((List.finRange 2).any (fun f => (List.finRange 6).any (fun a =>
      (List.finRange 6).any (fun b => renameU2 f a b t == 2305 &&
        (renameU2 f a b s == 8450 || renameU2 f a b s == 8456))))) = true := by
    simpa only [hl,Bool.not_true,Bool.false_or] using hh
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp hm
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hf
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp ha
  exact ⟨f,a,b,by simpa using hb⟩

#print axioms ordered_axisU2
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

structure DataU2W9 (m : Nat) (H E : List Mask) : Prop where
  perm : (seedU2W9 ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seedU2W9
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seedU2W9
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = 9
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 15

theorem DataU2W9.memSeed {m H E} (h : DataU2W9 m H E) : seedU2W9 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU2W9.memE {m H E} (h : DataU2W9 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU2W9.baseNodup {m H E} (h : DataU2W9 m H E) : (seedU2W9 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU2W9.notSeed {m H E} (h : DataU2W9 m H E) {t} (ht : t ∈ E) :
    t ∉ seedU2W9 := fun hs => (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl

theorem DataU2W9.cover {m H E} (h : DataU2W9 m H E) {t} (ht : t ∈ E) :
    ∃ s ∈ rowslotsU2W9, t ∈ s.2 :=
  mixed_slot_coverage AFLabels_cover h.memSeed h.linear (h.memE ht)
    (h.triples t (h.memE ht)) (h.notSeed ht) (h.pureA t (h.memE ht)) (h.pureF t (h.memE ht))

theorem DataU2W9.cand {m H E} (h : DataU2W9 m H E) {t} (ht : t ∈ E) :
    t ∈ broadU2W9 := List.mem_flatMap.mpr (h.cover ht)

theorem DataU2W9.relabelled {m H E} (h : DataU2W9 m H E) (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ i : Label, (f i).val < 7 ↔ i.val < 7)
    (hp : (seedU2W9.map (renameMask f)).Perm seedU2W9)
    (htag : ∀ t ∈ E, hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t) :
    DataU2W9 m (H.map (renameMask f)) (E.map (renameMask f)) := by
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


theorem DataU2W9.axis {m H E} (h : DataU2W9 m H E) (f : Fin 2) (a b : Fin 6) :
    DataU2W9 m (H.map (renameU2 f a b)) (E.map (renameU2 f a b)) :=
  h.relabelled (axisU2 f a b) (axisU2_inj f a b) (axisU2_surj f a b)
    (axisU2_side f a b) (List.isPerm_iff.mp (seedU2_axis f a b)) (fun t _ => renameU2_tag f a b t)

theorem fitU2W9 {m H E} (h : DataU2W9 m H E) :
    ∃ Z, Fits rowslotsU2W9 Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z true (fun _ => true) = 9 ∧ pCount Z false (fun _ => true) = m-15 := by
  obtain ⟨Z,hfit,hp,hcnt⟩ := mixedFits (List.nodup_append.mp h.baseNodup).2.1
    h.memE h.memSeed (fun _ ht => h.notSeed ht) h.triples h.linear h.pureA h.pureF
  exact ⟨Z,hfit,hp,(hcnt true).trans h.countF,(hcnt false).trans h.countA⟩

theorem DataU2W9.owner {m H E} (h : DataU2W9 m H E)
    {k} (hk : k ∈ twoKeysU2) :
    ∃ t ∈ E, t ∈ (cycleSlotsU3 k).2 ∧ admissible 4 seedU2W9 t = true := by
  obtain ⟨Z,hfit,hperm,hf,_⟩ := fitU2W9 h
  have hr : pCount Z true (fun _ => true) = rowslotsU2W9.countP Prod.fst := hf.trans fSlotCountU2.symm
  have hslot := List.contains_iff_mem.mp (List.all_eq_true.mp two_slot_certU2 k hk)
  obtain ⟨t,ht,htZ⟩ := hfit.all_true_used hr _ hslot rfl
  have htE := hperm.mem_iff.mp (List.mem_map.mpr ⟨(true,t),htZ,rfl⟩)
  have hco := coherent_of_semantics h.triples h.linear h.noFour h.residue
  exact ⟨t,htE,ht,extension_admissible_of_full hco (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE⟩

theorem DataU2W9.orderedWitness {m H E} (h : DataU2W9 m H E) :
    ∃ f : Fin 2, ∃ a b : Fin 6,
      2305 ∈ E.map (renameU2 f a b) ∧ (8450 ∈ E.map (renameU2 f a b) ∨ 8456 ∈ E.map (renameU2 f a b)) := by
  obtain ⟨t,htE,ht,htA⟩ := h.owner (k:=2304) (by decide)
  obtain ⟨s,hsE,hs,hsA⟩ := h.owner (k:=8448) (by decide)
  have hft : t ∈ firstOptsU2 := firstOptsU2_exact ▸ List.mem_filter.mpr ⟨ht,htA⟩
  have hfs : s ∈ secondOptsU2 := secondOptsU2_exact ▸ List.mem_filter.mpr ⟨hs,hsA⟩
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

#print axioms DataU2W9.relabelled
#print axioms DataU2W9.orderedWitness
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

def keyIsU2 (k q t : Mask) : Bool := fKey t != k || t == q

set_option maxHeartbeats 0 in
private theorem firstConflictU2 :
    broadU2W9.all (fun t => keyIsU2 2304 2305 t || !linearPair t 2305) = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem secondConflict1U2 :
    broadU2W9.all (fun t => keyIsU2 8448 8450 t || !linearPair t 8450) = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem secondConflict3U2 :
    broadU2W9.all (fun t => keyIsU2 8448 8456 t || !linearPair t 8456) = true := by decide +kernel

theorem DataU2W9.keyIs {m H E} (h : DataU2W9 m H E) {k q t}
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

def acceptU2W9 (t : Mask) : Bool :=
  keyIsU2 2304 2305 t && (fKey t != 8448 || t == 8450 || t == 8456)

theorem DataU2W9.orderedAccept {m H E} (h : DataU2W9 m H E)
    (hfirst : 2305 ∈ E) (hsecond : 8450 ∈ E ∨ 8456 ∈ E) :
    ∀ t ∈ E, acceptU2W9 t = true := by
  intro t ht
  have ht1 := h.keyIs ht hfirst firstConflictU2
  unfold acceptU2W9
  rw [ht1]
  rcases hsecond with hr|hr
  · have ht2 := h.keyIs ht hr secondConflict1U2
    simpa only [Bool.true_and, Bool.or_eq_true_iff, Bool.or_assoc] using
      (show (fKey t != 8448 || t == 8450 || t == 8456) = true by
        unfold keyIsU2 at ht2
        rw [ht2, Bool.true_or])
  · have ht2 := h.keyIs ht hr secondConflict3U2
    have hh : (fKey t != 8448 || t == 8450 || t == 8456) = true := by
      unfold keyIsU2 at ht2
      simpa [Bool.or_assoc, Bool.or_left_comm] using
        (Bool.or_eq_true_iff.mpr (Or.inr ht2) :
          ((t == 8450) || (fKey t != 8448 || t == 8456)) = true)
    simp [hh]

def canonRunU2W9 (m : Nat) : Bool :=
  run 4 seedU2W9 (rowslotsU2W9.map (fun (k,o) => (k,o.filter acceptU2W9))) 9 (m-15)

theorem run_filteredU2_true {m H E} (h : DataU2W9 m H E)
    (hp : ∀ t ∈ E, acceptU2W9 t = true) : canonRunU2W9 m = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fitU2W9 h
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

theorem DataU2W9.normalized_run {m H E} (h : DataU2W9 m H E) : canonRunU2W9 m = true := by
  obtain ⟨f,a,b,ht,hs⟩ := h.orderedWitness
  have renamed := h.axis f a b
  exact run_filteredU2_true renamed (renamed.orderedAccept ht hs)

def canonStateU2W9 (m : Nat) : CutState :=
  let L := rowslotsU2W9.map (fun (k,o) => (k,o.filter acceptU2W9))
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU2W9)))
  {fuel := L.length, old := seedU2W9, slots := L, nf := 9, na := m-15}

def canonCutU2W9 (m d : Nat) : List CutState := frontier 4 d (canonStateU2W9 m)

def ownerCutU2W9 (m j d : Nat) : List CutState :=
  match (canonCutU2W9 m 2)[j]? with
  | none => []
  | some s => frontier 4 d s

theorem ownerCutU2W9_correct (m j d : Nat) :
    (ownerCutU2W9 m j d).any (cutEval 4) = cutAt 4 (canonCutU2W9 m 2) j := by
  unfold ownerCutU2W9 cutAt
  cases h : (canonCutU2W9 m 2)[j]? with
  | none => rfl
  | some s => exact frontier_correct 4 d s

theorem complete_ownerCutU2W9 {m j : Nat} (d : Nat)
    (h : ∀ i < (ownerCutU2W9 m j d).length,
      cutAt 4 (ownerCutU2W9 m j d) i = false) :
    cutAt 4 (canonCutU2W9 m 2) j = false := by
  rw [← ownerCutU2W9_correct m j d]
  exact cutAny_false h

theorem exclude_DataU2W9 {m : Nat} {H E : List Mask}
    (h : ∀ i < (canonCutU2W9 m 2).length, cutAt 4 (canonCutU2W9 m 2) i = false) :
    ¬DataU2W9 m H E := by
  have hfalse := cutAny_false h
  rw [canonCutU2W9, frontier_correct] at hfalse
  intro hData
  have htrue := hData.normalized_run
  change canonRunU2W9 m = false at hfalse
  simp [htrue] at hfalse

#print axioms DataU2W9.normalized_run
#print axioms complete_ownerCutU2W9
#print axioms exclude_DataU2W9
end ShanDenseSearch

