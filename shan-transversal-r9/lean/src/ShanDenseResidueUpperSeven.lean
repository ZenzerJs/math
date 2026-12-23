import ShanDenseFourResidueShapes


namespace ShanDenseSemantics

def labelDegree (E : List Mask) (p : Label) : Nat :=
  (E.filter fun e => e.testBit p.val).length

theorem flatMap_length_le_uniform {α β : Type} {L : List α} {f : α → List β}
    {k : Nat} (h : ∀ x ∈ L, (f x).length ≤ k) : (L.flatMap f).length ≤ k*L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have h1 := h x (by simp)
      have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega

theorem flatMap_length_lt_if_one_lt {α β : Type} {L : List α} {f : α → List β}
    {k : Nat} (h : ∀ x ∈ L, (f x).length ≤ k)
    {z : α} (hz : z ∈ L) (hlt : (f z).length < k) :
    (L.flatMap f).length < k*L.length := by
  induction L with
  | nil => simp at hz
  | cons x xs ih =>
      have h1 := h x (by simp)
      have hh : ∀ a ∈ xs, (f a).length ≤ k := fun a ha => h a (List.mem_cons_of_mem _ ha)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      rcases List.mem_cons.mp hz with he | he
      · subst x
        have h2 := flatMap_length_le_uniform hh
        omega
      · have h2 := ih hh he
        omega

theorem nodup_length_le_one_of_equal {α : Type} {L : List α}
    (hn : L.Nodup) (h : ∀ x ∈ L, ∀ y ∈ L, x = y) : L.length ≤ 1 := by
  cases L with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have he := h x (by simp) y (by simp)
      subst y
      simp at hn

theorem coincident_centred_edges_unique {H : List Mask} (hl : Linear H)
    {p i : Label} (hpi : p ≠ i) {e f : Mask} (he : e ∈ H) (hf : f ∈ H)
    (hep : bit e p) (hfp : bit f p) (hei : bit e i) (hfi : bit f i) : e = f := by
  by_cases hh : e = f
  · exact hh
  · exact False.elim (hpi (hl e he f hf hh p i hep hfp hei hfi))

theorem residue_degree_le_three {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h4 : 4 ≤ (residue H a b).length) (p : Label) :
    labelDegree (residue H a b) p ≤ 3 := by
  classical
  let R := residue H a b
  have hRN : R.Nodup := hN.filter _
  have hI := residue_intersecting ha hb hab hn
  let R4 := R.take 4
  have hRN4 : R4.Nodup := hRN.sublist (List.take_sublist _ _)
  have hL4 : R4.length = 4 := List.length_take_of_le h4
  have hR4 : R4 ⊆ R := (List.take_sublist 4 R).subset
  have hnoStar := no_four_concurrent_in_residue htr hl ha hb hab hR4 hRN4 hL4 (p:=p)
  have hex : ∃ q ∈ R, ¬bit q p := by
    by_cases he : ∃ q ∈ R, ¬bit q p
    · exact he
    exfalso
    apply hnoStar
    intro q hq
    by_cases hp : bit q p
    · exact hp
    · exact False.elim (he ⟨q,hR4 hq,hp⟩)
  obtain ⟨q,hq,hqp⟩ := hex
  have hqH := (mem_residue.mp hq).1
  let centered := R.filter (fun e => e.testBit p.val)
  let buckets (i : Label) := centered.filter (fun e => e.testBit i.val)
  have hCN : centered.Nodup := hRN.filter _
  have hBucket : ∀ i ∈ support q, (buckets i).length ≤ 1 := by
    intro i hi
    have hpi : p ≠ i := fun he => hqp (he.symm ▸ mem_support.mp hi)
    apply nodup_length_le_one_of_equal (hCN.filter _)
    intro e he f hf
    rcases List.mem_filter.mp he with ⟨he,hei⟩
    rcases List.mem_filter.mp hf with ⟨hf,hfi⟩
    rcases List.mem_filter.mp he with ⟨he,hep⟩
    rcases List.mem_filter.mp hf with ⟨hf,hfp⟩
    exact coincident_centred_edges_unique hl hpi (mem_residue.mp he).1 (mem_residue.mp hf).1
      hep hfp hei hfi
  have hCover : centered ⊆ (support q).flatMap buckets := by
    intro e he
    rcases List.mem_filter.mp he with ⟨he,hep⟩
    have hD := hI q hq e he
    obtain ⟨i,hiQ,hiE⟩ := common_label_of_not_disjoint (htr q hqH).1 hD
    exact List.mem_flatMap.mpr ⟨i,mem_support.mpr hiQ,
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he,hep⟩,hiE⟩⟩
  have h1 := hCN.length_le_of_subset hCover
  have h2 := flatMap_length_le_uniform hBucket
  rw [(htr q hqH).2] at h2
  exact Nat.le_trans h1 h2

theorem filter_erase_bit {R : List Mask} (hRN : R.Nodup) (e : Mask) (p : Label) :
    ((R.erase e).filter (fun t => t.testBit p.val)) =
      (R.filter (fun t => t.testBit p.val)).erase e := by
  have hnF : (R.filter (fun t => t.testBit p.val)).Nodup := hRN.filter _
  rw [hRN.erase_eq_filter,hnF.erase_eq_filter]
  simp [List.filter_filter,Bool.and_comm]

theorem residue_erase_buckets_cover {H : List Mask} {a b t : Mask}
    (htr : ∀ e ∈ H, triple e) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) (ht : t ∈ residue H a b) :
    (residue H a b).erase t ⊆ (support t).flatMap (fun p =>
      ((residue H a b).erase t).filter (fun e => e.testBit p.val)) := by
  intro e he
  have heR := List.mem_of_mem_erase he
  have htH := (mem_residue.mp ht).1
  obtain ⟨p,hpT,hpE⟩ := common_label_of_not_disjoint (htr t htH).1
    (residue_intersecting ha hb hab hn t ht e heR)
  exact List.mem_flatMap.mpr ⟨p,mem_support.mpr hpT,List.mem_filter.mpr ⟨he,hpE⟩⟩

theorem residue_length_le_seven {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 7 := by
  let R := residue H a b
  change R.length ≤ 7
  by_cases h4 : 4 ≤ R.length
  · obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (show 0 < R.length by omega)
    have htH := (mem_residue.mp ht).1
    have hTN : R.Nodup := hN.filter _
    let buckets (p : Label) := (R.erase t).filter (fun e => e.testBit p.val)
    have hBucket : ∀ p ∈ support t, (buckets p).length ≤ 2 := by
      intro p hp
      have hle := residue_degree_le_three htr hl hN hn ha hb hab h4 p
      change labelDegree R p ≤ 3 at hle
      have htp : t ∈ R.filter (fun e => e.testBit p.val) := List.mem_filter.mpr ⟨ht, mem_support.mp hp⟩
      change ((R.erase t).filter (fun e => e.testBit p.val)).length ≤ 2
      rw [filter_erase_bit hTN, List.length_erase_of_mem htp]
      change labelDegree R p - 1 ≤ 2
      omega
    have hCover := residue_erase_buckets_cover htr hn ha hb hab ht
    have hA : (R.erase t).length ≤ ((support t).flatMap buckets).length :=
      (hTN.erase t).length_le_of_subset hCover
    have hB := flatMap_length_le_uniform hBucket
    rw [List.length_erase_of_mem ht] at hA
    rw [(htr t htH).2] at hB
    omega
  · omega

theorem degree_three_on_seven_residue {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h7 : (residue H a b).length = 7) {t : Mask} (ht : t ∈ residue H a b)
    {p : Label} (hp : bit t p) : labelDegree (residue H a b) p = 3 := by
  let R := residue H a b
  have h4 : 4 ≤ R.length := by change 4 ≤ (residue H a b).length; omega
  have htH := (mem_residue.mp ht).1
  have hTN : R.Nodup := hN.filter _
  let buckets (p : Label) := (R.erase t).filter (fun e => e.testBit p.val)
  have hEqLen (q : Label) (hq : q ∈ support t) : (buckets q).length = labelDegree R q - 1 := by
    have htq : t ∈ R.filter (fun e => e.testBit q.val) := List.mem_filter.mpr ⟨ht, mem_support.mp hq⟩
    change ((R.erase t).filter (fun e => e.testBit q.val)).length = _
    rw [filter_erase_bit hTN, List.length_erase_of_mem htq]
    rfl
  have hBucket : ∀ q ∈ support t, (buckets q).length ≤ 2 := by
    intro q hq
    have hle := residue_degree_le_three htr hl hN hn ha hb hab h4 q
    rw [hEqLen q hq]
    change labelDegree R q ≤ 3 at hle
    omega
  have hlow := residue_degree_le_three htr hl hN hn ha hb hab h4 p
  by_cases heq : labelDegree R p = 3
  · exact heq
  exfalso
  have hpM := mem_support.mpr hp
  have hpB : (buckets p).length < 2 := by
    rw [hEqLen p hpM]
    change labelDegree R p ≤ 3 at hlow
    omega
  have hCover := residue_erase_buckets_cover htr hn ha hb hab ht
  have hA : (R.erase t).length ≤ ((support t).flatMap buckets).length :=
    (hTN.erase t).length_le_of_subset hCover
  have hB := flatMap_length_lt_if_one_lt hBucket hpM hpB
  rw [List.length_erase_of_mem ht] at hA
  rw [(htr t htH).2] at hB
  have hR7 : R.length = 7 := h7
  rw [hR7] at hA
  omega

#print axioms residue_degree_le_three
#print axioms residue_length_le_seven
#print axioms degree_three_on_seven_residue
end ShanDenseSemantics


namespace ShanDenseSemantics

def usedLabels (E : List Mask) : List Label :=
  (List.finRange 14).filter (fun p => E.any (fun e => e.testBit p.val))

theorem mem_usedLabels {E : List Mask} {p : Label} :
    p ∈ usedLabels E ↔ ∃ e ∈ E, bit e p := by
  simp [usedLabels,List.mem_finRange,bit]

theorem usedLabels_filter_support {E : List Mask} {e : Mask} (he : e ∈ E) :
    ((usedLabels E).filter (fun p => e.testBit p.val)) = support e := by
  rw [usedLabels,List.filter_filter,support]
  apply List.filter_congr
  intro p _
  cases hp : e.testBit p.val
  · rfl
  · have hh : E.any (fun t => t.testBit p.val) = true := List.any_eq_true.mpr ⟨e,he,hp⟩
    simp [hh]

theorem incidence_add_edge (E : List Mask) (t : Mask) (V : List Label) :
    (V.map (labelDegree (t::E))).sum =
      (V.map (labelDegree E)).sum + (V.filter (fun p => t.testBit p.val)).length := by
  induction V with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      rw [ih]
      cases hx : t.testBit x.val <;> simp [labelDegree,hx] <;> omega

theorem incidence_transpose (E : List Mask) (V : List Label) :
    (V.map (labelDegree E)).sum =
      (E.map (fun e => (V.filter (fun p => e.testBit p.val)).length)).sum := by
  induction E with
  | nil =>
      induction V with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,ih]
        rfl
  | cons t E ih =>
      rw [incidence_add_edge, ih]
      simp only [List.map_cons,List.sum_cons,Nat.add_comm]

theorem sum_map_constant_nat {α : Type} {V : List α} {f : α → Nat} {k : Nat}
    (h : ∀ x ∈ V, f x = k) : (V.map f).sum = k*V.length := by
  induction V with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        List.length_cons,Nat.mul_succ]
      omega

theorem usedLabels_seven {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h7 : (residue H a b).length = 7) : (usedLabels (residue H a b)).length = 7 := by
  let R := residue H a b
  let V := usedLabels R
  have hleft : (V.map (labelDegree R)).sum = 3*V.length := by
    apply sum_map_constant_nat
    intro i hi
    obtain ⟨t,ht,hbit⟩ := mem_usedLabels.mp hi
    exact degree_three_on_seven_residue htr hl hN hn ha hb hab h7 ht hbit
  have hright :
      (R.map (fun e => (V.filter (fun p => e.testBit p.val)).length)).sum = 3*R.length := by
    apply sum_map_constant_nat
    intro e he
    change ((usedLabels R).filter (fun p => e.testBit p.val)).length = 3
    rw [usedLabels_filter_support he]
    exact (htr e (mem_residue.mp he).1).2
  have h := incidence_transpose R V
  rw [hleft,hright] at h
  change R.length = 7 at h7
  change V.length = 7
  omega

theorem seven_residue_pair_completed_unique {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h7 : (residue H a b).length = 7) {p q : Label}
    (hp : p ∈ usedLabels (residue H a b)) (hq : q ∈ usedLabels (residue H a b))
    (hne : p ≠ q) :
    ∃ t ∈ residue H a b, bit t p ∧ bit t q ∧
      ∀ e ∈ residue H a b, bit e p → bit e q → e = t := by
  let R := residue H a b
  let star := R.filter (fun t => t.testBit p.val)
  let V := usedLabels R
  have hRN : R.Nodup := hN.filter _
  have hStarN : star.Nodup := hRN.filter _
  have hVn : V.Nodup := (List.nodup_finRange 14).filter _
  have hVlen : V.length = 7 := usedLabels_seven htr hl hN hn ha hb hab h7
  have hStarMem (t : Mask) : t ∈ star ↔ t ∈ R ∧ bit t p := by
    simp [star,bit]
  obtain ⟨t,ht,hbit⟩ := mem_usedLabels.mp hp
  have hStarLen : star.length = 3 := degree_three_on_seven_residue htr hl hN hn ha hb hab h7 ht hbit
  have hStarLin : Linear star := fun x hx y hy hneq =>
    hl x (mem_residue.mp ((hStarMem x).mp hx).1).1
      y (mem_residue.mp ((hStarMem y).mp hy).1).1 hneq
  have hStarTr : ∀ e ∈ star, triple e :=
    fun e he => htr e (mem_residue.mp ((hStarMem e).mp he).1).1
  have hStarP : ∀ e ∈ star, bit e p := fun e he => ((hStarMem e).mp he).2
  have hLeavesN := starLeaves_nodup hStarN hStarLin hStarP
  have hLeavesLen := starLeaves_length hStarTr hStarP
  have hLeavesSub : starLeaves p star ⊆ V.erase p := by
    intro i hi
    obtain ⟨e,he,hiE,hne⟩ := mem_starLeaves.mp hi
    exact hVn.mem_erase_iff.mpr ⟨hne, mem_usedLabels.mpr ⟨e,((hStarMem e).mp he).1,hiE⟩⟩
  have hPerm : (starLeaves p star).Perm (V.erase p) := by
    apply list_perm_of_nodup_subset_length hLeavesN (hVn.erase p) hLeavesSub
    rw [hLeavesLen,hStarLen,List.length_erase_of_mem hp,hVlen]
  have hqE := hPerm.mem_iff.mpr (hVn.mem_erase_iff.mpr ⟨hne.symm,hq⟩)
  obtain ⟨e,he,hqE',_⟩ := mem_starLeaves.mp hqE
  have heR := ((hStarMem e).mp he).1
  have heP := ((hStarMem e).mp he).2
  refine ⟨e,heR,heP,hqE',?_⟩
  intro z hz hzP hzQ
  exact coincident_centred_edges_unique hl hne (mem_residue.mp hz).1 (mem_residue.mp heR).1
    hzP heP hzQ hqE'

#print axioms usedLabels_seven
#print axioms seven_residue_pair_completed_unique
end ShanDenseSemantics
