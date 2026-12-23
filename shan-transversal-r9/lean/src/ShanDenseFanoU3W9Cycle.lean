import ShanDenseFanoU3W9Coverage

namespace ShanDenseSearch
open ShanDenseSemantics

def cycleKeysU3 : List Mask := [2304,6144,4608,1536,9216,8448]
def lowMasksU3 : List Mask := cycleKeysU3.flatMap (fun k => [k+2,k+4,k+16,k+32])
def highCycleU3 : List Mask := [2305,6152,4609,1544,9217,8456]
def oppositeCycleU3 : List Mask := [2312,6145,4616,1537,9224,8449]

def cycleSlotsU3 (k : Mask) : Slot :=
  (true, ALabels.map (fun i => k ||| (1 <<< i)))

def broadU3 : List Mask := rowslotsU3W9.flatMap Prod.snd

theorem all_f_countU3 : rowslotsU3W9.countP Prod.fst = 9 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cycle_slotsU3_true :
    cycleKeysU3.all (fun k => rowslotsU3W9.contains (cycleSlotsU3 k)) = true := by
  decide +kernel

theorem cycle_slotU3 {k : Mask} (hk : k ∈ cycleKeysU3) : cycleSlotsU3 k ∈ rowslotsU3W9 :=
  List.contains_iff_mem.mp (List.all_eq_true.mp cycle_slotsU3_true k hk)

set_option maxHeartbeats 0 in
private theorem cycle_key_matchU3_true :
    cycleKeysU3.all (fun k => (cycleSlotsU3 k).2.all (fun t => fKey t == k)) = true := by
  decide +kernel

theorem cycle_key_matchU3 {k t : Mask} (hk : k ∈ cycleKeysU3)
    (ht : t ∈ (cycleSlotsU3 k).2) : fKey t = k :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp cycle_key_matchU3_true k hk) t ht)

set_option maxHeartbeats 0 in
private theorem cycle_ownersU3_true :
    cycleKeysU3.all (fun k => (cycleSlotsU3 k).2.all (fun t =>
      !admissible 4 seedU3W9 t || lowMasksU3.contains t || t == k+1 || t == k+8)) = true := by
  decide +kernel

theorem cycle_high_choicesU3 {k t : Mask} (hk : k ∈ cycleKeysU3)
    (ht : t ∈ (cycleSlotsU3 k).2) (hadm : admissible 4 seedU3W9 t = true)
    (hn : t ∉ lowMasksU3) : t = k+1 ∨ t = k+8 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cycle_ownersU3_true k hk) t ht
  simpa [hadm,hn] using h

theorem pCount_true_boundU3 {L Z} (h : Fits L Z) :
    pCount Z true (fun _ => true) ≤ L.countP Prod.fst := by
  have h' := fits_count h true (fun _ => true)
  have hL : sCount L true (fun _ => true) ≤ L.countP Prod.fst := by
    unfold sCount
    apply List.countP_mono_left
    intro x _ hx
    simpa using (Bool.and_eq_true_iff.mp hx).1
  exact Nat.le_trans h' hL

theorem Fits.all_true_used {L Z} (h : Fits L Z)
    (hc : pCount Z true (fun _ => true) = L.countP Prod.fst) :
    ∀ s ∈ L, s.1 = true → ∃ t ∈ s.2, (true,t) ∈ Z := by
  induction h with
  | nil => simp
  | @skip L Z a h ih =>
    intro s hs hsT
    rcases a with ⟨k,opts⟩
    cases k
    · have hcont : pCount Z true (fun _ => true) = L.countP Prod.fst := by simpa using hc
      rcases List.mem_cons.mp hs with hEq | hrest
      · subst s
        simp at hsT
      · exact ih hcont s hrest hsT
    · have hbound := pCount_true_boundU3 h
      simp at hc
      omega
  | @take L Z k opts t ht h ih =>
    intro s hs hsT
    have htail : pCount Z true (fun _ => true) = L.countP Prod.fst := by
      cases k <;> simp [pCount_append_picked] at hc <;> omega
    rcases List.mem_cons.mp hs with hEq | hrest
    · subst s
      simp at hsT
      subst k
      exact ⟨t,ht,List.mem_cons_self⟩
    · obtain ⟨z,hzs,hz⟩ := ih htail s hrest hsT
      exact ⟨z,hzs,List.mem_cons_of_mem _ hz⟩

theorem DataU3W9.memE {m H E} (h : DataU3W9 m H E) : E ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
theorem DataU3W9.memSeed {m H E} (h : DataU3W9 m H E) : seedU3W9 ⊆ H :=
  fun _t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
theorem DataU3W9.baseNodup {m H E} (h : DataU3W9 m H E) : (seedU3W9 ++ E).Nodup :=
  h.perm.symm.nodup h.nodup

theorem DataU3W9.coversBroad {m H E} (h : DataU3W9 m H E) {t} (ht : t ∈ E) :
    t ∈ broadU3 := by
  have htH := h.memE ht
  have hsep : t ∉ seedU3W9 := fun hs =>
    (List.nodup_append.mp h.baseNodup).2.2 t hs t ht rfl
  exact List.mem_flatMap.mpr (mixed_slot_coverage AFLabels_cover h.memSeed h.linear
    htH (h.triples t htH) hsep (h.pureA t htH) (h.pureF t htH))

theorem DataU3W9.cycleOwner {m H E} (h : DataU3W9 m H E)
    {k} (hk : k ∈ cycleKeysU3) :
    ∃ t ∈ E, t ∈ (cycleSlotsU3 k).2 ∧ admissible 4 seedU3W9 t = true := by
  obtain ⟨Z,hfit,hperm,hf,_⟩ := fit_of_DataU3W9 h
  have hr : pCount Z true (fun _ => true) = rowslotsU3W9.countP Prod.fst := hf.trans all_f_countU3.symm
  obtain ⟨t,ht,htZ⟩ := hfit.all_true_used hr _ (cycle_slotU3 hk) rfl
  have htE := hperm.mem_iff.mp (List.mem_map.mpr ⟨(true,t),htZ,rfl⟩)
  have hco := coherent_of_semantics h.triples h.linear h.noFour h.residue
  exact ⟨t,htE,ht,extension_admissible_of_full hco
    (fun e he => h.perm.mem_iff.mp he) h.baseNodup htE⟩

theorem run_filteredU3_true {m H E} (h : DataU3W9 m H E) (p : Mask → Bool)
    (hp : ∀ t ∈ E, p t = true) :
    run 4 seedU3W9 (rowslotsU3W9.map (fun (k,o) => (k,o.filter p))) 9 (m-16) = true := by
  obtain ⟨Z,hFit,hPermZ,hF,hA⟩ := fit_of_DataU3W9 h
  have hFit' := hFit.filters p fun z hz => hp z.2 (hPermZ.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hPerm : (seedU3W9 ++ Z.map Prod.snd).Perm H := (hPermZ.append_left _).trans h.perm
  have hNd := hPerm.symm.nodup h.nodup
  have hD : minDegree (seedU3W9 ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPerm]
    exact (search_minDegree_iff H).mpr h.deg
  have hrun := run_of_fits (coherent_of_semantics h.triples h.linear h.noFour h.residue)
    hFit' (fun e he => hPerm.mem_iff.mp he) hNd hD
  rwa [hF,hA] at hrun

#print axioms cycle_high_choicesU3
#print axioms Fits.all_true_used
#print axioms DataU3W9.cycleOwner
#print axioms run_filteredU3_true
end ShanDenseSearch
namespace ShanDenseSearch
open ShanDenseSemantics

def cycleMaskU3 (k : Mask) (b : Bool) : Mask := k + (if b then 8 else 1)

set_option maxHeartbeats 0 in
private theorem alternating_cycleU3 : ∀ a b c d e f : Bool,
    linearPair (cycleMaskU3 2304 a) (cycleMaskU3 6144 b) = true →
    linearPair (cycleMaskU3 6144 b) (cycleMaskU3 4608 c) = true →
    linearPair (cycleMaskU3 4608 c) (cycleMaskU3 1536 d) = true →
    linearPair (cycleMaskU3 1536 d) (cycleMaskU3 9216 e) = true →
    linearPair (cycleMaskU3 9216 e) (cycleMaskU3 8448 f) = true →
    (a=false ∧ b=true ∧ c=false ∧ d=true ∧ e=false ∧ f=true) ∨
    (a=true ∧ b=false ∧ c=true ∧ d=false ∧ e=true ∧ f=false) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem DataU3W9.high_or_opposite {m H E} (h : DataU3W9 m H E)
    (hn : ∀ t ∈ E, t ∉ lowMasksU3) : highCycleU3 ⊆ E ∨ oppositeCycleU3 ⊆ E := by
  have choose (k : Mask) (hk : k ∈ cycleKeysU3) : ∃ b : Bool, cycleMaskU3 k b ∈ E := by
    obtain ⟨t,ht,ho,hadm⟩ := h.cycleOwner hk
    rcases cycle_high_choicesU3 hk ho hadm (hn t ht) with h1|h8
    · subst t; exact ⟨false,ht⟩
    · subst t; exact ⟨true,ht⟩
  obtain ⟨a,ha⟩ := choose 2304 (by decide)
  obtain ⟨b,hb⟩ := choose 6144 (by decide)
  obtain ⟨c,hc⟩ := choose 4608 (by decide)
  obtain ⟨d,hd⟩ := choose 1536 (by decide)
  obtain ⟨e,he⟩ := choose 9216 (by decide)
  obtain ⟨f,hf⟩ := choose 8448 (by decide)
  have linearIn (x y : Mask) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) : linearPair x y = true :=
    (linearPairB_eq_true (h.triples x (h.memE hx)).1).mpr
      (h.linear x (h.memE hx) y (h.memE hy) hn)
  have h01 := linearIn _ _ ha hb ((show ∀ a b : Bool, cycleMaskU3 2304 a ≠ cycleMaskU3 6144 b by decide) a b)
  have h12 := linearIn _ _ hb hc ((show ∀ a b : Bool, cycleMaskU3 6144 a ≠ cycleMaskU3 4608 b by decide) b c)
  have h23 := linearIn _ _ hc hd ((show ∀ a b : Bool, cycleMaskU3 4608 a ≠ cycleMaskU3 1536 b by decide) c d)
  have h34 := linearIn _ _ hd he ((show ∀ a b : Bool, cycleMaskU3 1536 a ≠ cycleMaskU3 9216 b by decide) d e)
  have h45 := linearIn _ _ he hf ((show ∀ a b : Bool, cycleMaskU3 9216 a ≠ cycleMaskU3 8448 b by decide) e f)
  rcases alternating_cycleU3 a b c d e f h01 h12 h23 h34 h45 with hab|hab
  · rcases hab with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    apply Or.inl
    intro t ht
    simp [highCycleU3] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rcases hab with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    apply Or.inr
    intro t ht
    simp [oppositeCycleU3] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem opposite_flip_U3 : oppositeCycleU3.map (axisMaskU3W9 4) = highCycleU3 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem low_orbitsU3_true :
    lowMasksU3.all (fun t => (List.finRange 6).any (fun p =>
      (List.finRange 8).any (fun q => axisMaskU3W9 q (fRename8 p t) == 2306))) = true := by decide +kernel

theorem low_to_canon_U3 {t : Mask} (ht : t ∈ lowMasksU3) :
    ∃ p : Fin 6, ∃ q : Fin 8, axisMaskU3W9 q (fRename8 p t) = 2306 := by
  have h := List.all_eq_true.mp low_orbitsU3_true t ht
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp hp
  exact ⟨p,q,beq_iff_eq.mp hq⟩

theorem seedU3_Fperm : ∀ p : Fin 6, (seedU3W9.map (fRename8 p)).isPerm seedU3W9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem tag_fPermU3_true :
    (List.finRange 6).all (fun p => broadU3.all (fun t =>
      hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)) = true := by decide +kernel

theorem DataU3W9.fR {m H E} (h : DataU3W9 m H E) (p : Fin 6) :
    DataU3W9 m (H.map (fRename8 p)) (E.map (fRename8 p)) := by
  have hi := fPerm8_inj p
  have hs := fPerm8_surj p
  have htBound (t : Mask) (ht : t ∈ H) := (h.triples t ht).1
  have hp := List.isPerm_iff.mp (seedU3_Fperm p)
  have htag (t : Mask) (ht : t ∈ E) :
      hasTwoOn FLabels (fRename8 p t) = hasTwoOn FLabels t :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tag_fPermU3_true p (by simp)) t
      (h.coversBroad ht))
  refine ⟨?_, rename_nodup hi htBound h.nodup, ?_, rename_linear hi h.linear,
    rename_noFour hi htBound h.noFour, rename_remainderBound hi htBound h.residue,
    rename_minDegree hi hs h.deg, ?_, ?_, ?_, ?_⟩
  · have z := hp.symm.append_right (E.map (fRename8 p))
    have ex := h.perm.map (fRename8 p)
    rw [List.map_append] at ex
    exact z.trans ex
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (h.triples _ ha)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haa : ∀ x : Label, bit a x → x.val ∈ ALabels := by
      intro x hx
      have hh := htp (fPerm8 p x) ((bit_rename_at hi).mpr hx)
      exact ALabels_mem.mpr ((fPerm8_side p x).mp (ALabels_mem.mp hh))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureA a ha haa,rfl⟩)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haf : ∀ x : Label, bit a x → x.val ∈ FLabels := by
      intro x hx
      have hh := htp (fPerm8 p x) ((bit_rename_at hi).mpr hx)
      have hlow : 7 ≤ x.val := by
        have hz := (FLabels_mem.mp hh).1
        by_cases hlt : x.val < 7
        · have hz' := (fPerm8_side p x).mpr hlt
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

def lowAcceptU3 (t : Mask) : Bool := fKey t != 2304 || t == 2306
def highAcceptU3 (t : Mask) : Bool := !cycleKeysU3.contains (fKey t) || highCycleU3.contains t

set_option maxHeartbeats 0 in
private theorem low_conflictU3_true :
    broadU3.all (fun t => lowAcceptU3 t || !linearPair t 2306) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem high_conflictU3_true :
    broadU3.all (fun t => highAcceptU3 t || highCycleU3.any (fun s => !linearPair t s)) = true := by decide +kernel

theorem DataU3W9.lowAccept {m H E} (h : DataU3W9 m H E)
    (hcanon : 2306 ∈ E) : ∀ t ∈ E, lowAcceptU3 t = true := by
  intro t ht
  have htest := List.all_eq_true.mp low_conflictU3_true t (h.coversBroad ht)
  by_cases hEq : t = 2306
  · simp [hEq,lowAcceptU3]
  have hl : linearPair t 2306 = true :=
    (linearPairB_eq_true (h.triples t (h.memE ht)).1).mpr
      (h.linear t (h.memE ht) 2306 (h.memE hcanon) hEq)
  simpa [hl] using htest

theorem DataU3W9.highAccept {m H E} (h : DataU3W9 m H E)
    (hcanon : highCycleU3 ⊆ E) : ∀ t ∈ E, highAcceptU3 t = true := by
  intro t ht
  have htest := List.all_eq_true.mp high_conflictU3_true t (h.coversBroad ht)
  cases ha : highAcceptU3 t
  · simp [ha] at htest
    obtain ⟨s,hs,hns⟩ := htest
    have hne : t ≠ s := by
      intro r
      subst s
      have hn : fKey t ∈ cycleKeysU3 ∧ t ∉ highCycleU3 := by simpa [highAcceptU3] using ha
      exact hn.2 hs
    have hl : linearPair t s = true :=
      (linearPairB_eq_true (h.triples t (h.memE ht)).1).mpr
        (h.linear t (h.memE ht) s (h.memE (hcanon hs)) hne)
    simp [hl] at hns
  · rfl

def lowRunU3 (m : Nat) : Bool :=
  run 4 seedU3W9 (rowslotsU3W9.map (fun (k,o) => (k,o.filter lowAcceptU3))) 9 (m-16)
def highRunU3 (m : Nat) : Bool :=
  run 4 seedU3W9 (rowslotsU3W9.map (fun (k,o) => (k,o.filter highAcceptU3))) 9 (m-16)

theorem DataU3W9.cycleQuotient {m H E} (h : DataU3W9 m H E) :
    lowRunU3 m = true ∨ highRunU3 m = true := by
  by_cases hlow : ∃ t ∈ E, t ∈ lowMasksU3
  · obtain ⟨t,ht,htlow⟩ := hlow
    obtain ⟨p,q,hq⟩ := low_to_canon_U3 htlow
    have hd := (h.fR p).axis q
    have ht' : axisMaskU3W9 q (fRename8 p t) ∈ (E.map (fRename8 p)).map (axisMaskU3W9 q) :=
      List.mem_map.mpr ⟨fRename8 p t,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩
    rw [hq] at ht'
    exact Or.inl (run_filteredU3_true hd _ (hd.lowAccept ht'))
  · have hh : ∀ t ∈ E, t ∉ lowMasksU3 := fun t ht htl => hlow ⟨t,ht,htl⟩
    rcases h.high_or_opposite hh with hp|hp
    · exact Or.inr (run_filteredU3_true h _ (h.highAccept hp))
    · have hd := h.axis 4
      have hc : highCycleU3 ⊆ E.map (axisMaskU3W9 4) := by
        rw [← opposite_flip_U3]
        intro t ht
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact List.mem_map.mpr ⟨x,hp hx,rfl⟩
      exact Or.inr (run_filteredU3_true hd _ (hd.highAccept hc))

theorem exclude_DataU3W9_cycle {m H E} (a : lowRunU3 m = false) (b : highRunU3 m = false) :
    ¬ DataU3W9 m H E := by
  intro h
  rcases h.cycleQuotient with h1|h2 <;> simp_all

#print axioms DataU3W9.high_or_opposite
#print axioms DataU3W9.fR
#print axioms DataU3W9.cycleQuotient
#print axioms exclude_DataU3W9_cycle
end ShanDenseSearch

