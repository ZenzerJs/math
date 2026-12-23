import ShanDenseFanoFourExtraction


namespace ShanDenseSemantics

def starLeaves (center : Label) (E : List Mask) : List Label :=
  E.flatMap (fun e => (support e).erase center)

theorem mem_starLeaves {center : Label} {E : List Mask} {i : Label} :
    i ∈ starLeaves center E ↔ ∃ e ∈ E, bit e i ∧ i ≠ center := by
  unfold starLeaves
  rw [List.mem_flatMap]
  have h (e : Mask) : i ∈ (support e).erase center ↔ i ≠ center ∧ i ∈ support e := by
    have hn : (support e).Nodup := (List.nodup_finRange 14).filter _
    exact hn.mem_erase_iff
  simp only [h,mem_support]
  constructor
  · rintro ⟨e,he,hne,hi⟩
    exact ⟨e,he,hi,hne⟩
  · rintro ⟨e,he,hi,hne⟩
    exact ⟨e,he,hne,hi⟩

theorem starLeaves_nodup {center : Label} {E : List Mask} (hn : E.Nodup)
    (hl : Linear E) (hc : ∀ e ∈ E, bit e center) : (starLeaves center E).Nodup := by
  induction E with
  | nil => simp [starLeaves]
  | cons e ee ih =>
      rcases List.nodup_cons.mp hn with ⟨hnot,hnn⟩
      have hRest := ih hnn
        (fun a ha b hb hne => hl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne)
        (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      change ((support e).erase center ++ starLeaves center ee).Nodup
      have hnS : (support e).Nodup := (List.nodup_finRange 14).filter _
      apply no_dup_append_of_neq (hnS.erase center) hRest
      intro x hx y hy hxy
      subst y
      obtain ⟨a,ha,haBit,_⟩ := mem_starLeaves.mp hy
      obtain ⟨hne,hxS⟩ := hnS.mem_erase_iff.mp hx
      have hea : e ≠ a := fun h => hnot (h.symm ▸ ha)
      apply hne
      symm
      exact hl e (by simp) a (List.mem_cons_of_mem _ ha) hea center x
        (hc e (by simp)) (hc a (List.mem_cons_of_mem _ ha)) (mem_support.mp hxS) haBit

theorem starLeaves_length {center : Label} {E : List Mask}
    (ht : ∀ e ∈ E, triple e) (hc : ∀ e ∈ E, bit e center) :
    (starLeaves center E).length = 2*E.length := by
  induction E with
  | nil => rfl
  | cons e ee ih =>
      have hb : center ∈ support e := mem_support.mpr (hc e (by simp))
      have hlen := (ht e (by simp)).2
      have hrest := ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
        (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      change ((support e).erase center ++ starLeaves center ee).length = 2*(e::ee).length
      rw [List.length_append,List.length_erase_of_mem hb,hlen,hrest,List.length_cons]
      omega

theorem no_four_concurrent_in_residue {H E : List Mask} {a b : Mask}
    (htr : ∀ e ∈ H, triple e) (hl : Linear H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (hsub : E ⊆ residue H a b) (hN : E.Nodup) (hLen : E.length = 4)
    {p : Label} : ¬ (∀ e ∈ E, bit e p) := by
  intro hc
  have hm : E ⊆ H := fun e he => (mem_residue.mp (hsub he)).1
  have hlE : Linear E := fun e he f hf hne => hl e (hm he) f (hm hf) hne
  let F := p :: starLeaves p E
  have hFN : F.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,starLeaves_nodup hN hlE hc⟩
    intro hp
    obtain ⟨e,he,h,hh⟩ := mem_starLeaves.mp hp
    exact hh rfl
  have hFlen : F.length = 9 := by
    change (p :: starLeaves p E).length = 9
    rw [List.length_cons,starLeaves_length (fun e he => htr e (hm he)) hc,hLen]
  have hFbit : ∀ x ∈ F, ∃ e ∈ E, bit e x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hpos : 0 < E.length := by omega
      obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hpos
      exact ⟨e,he,hc e he⟩
    · obtain ⟨e,he,h,_⟩ := mem_starLeaves.mp hx
      exact ⟨e,he,h⟩
  let A := support a ++ support b
  have hAN : A.Nodup := by
    apply no_dup_append_of_neq ((List.nodup_finRange 14).filter _) ((List.nodup_finRange 14).filter _)
    intro x hx y hy hh
    subst y
    exact no_common_of_disjoint (htr a ha).1 hab (mem_support.mp hx) (mem_support.mp hy)
  have hA6 : A.length = 6 := by
    simp [A,(htr a ha).2,(htr b hb).2]
  have hAF : ∀ x ∈ A, ∀ y ∈ F, x ≠ y := by
    intro x hx y hy hh
    subst y
    obtain ⟨e,he,hebit⟩ := hFbit x hy
    obtain ⟨_,hda,hdb⟩ := mem_residue.mp (hsub he)
    rcases List.mem_append.mp hx with h | h
    · exact no_common_of_disjoint (htr a ha).1 hda (mem_support.mp h) hebit
    · exact no_common_of_disjoint (htr b hb).1 hdb (mem_support.mp h) hebit
  have hnAll := no_dup_append_of_neq hAN hFN hAF
  have hcap := hnAll.length_le_of_subset (l₂ := List.finRange 14) (by
    intro x _
    exact List.mem_finRange x)
  rw [List.length_append,hA6,hFlen,List.length_finRange] at hcap
  omega

#print axioms no_four_concurrent_in_residue
end ShanDenseSemantics


namespace ShanDenseSemantics

def TripleConcurrent (E : List Mask) : Prop :=
  ∃ p : Label, ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ bit e₁ p ∧ bit e₂ p ∧ bit e₃ p

def basePasch : List Mask := [7,56,1792,6400,10752,13312]

def PaschFourPattern (H : List Mask) : Prop :=
  ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
    ∀ t ∈ basePasch, renameMask f t ∈ H

theorem paschFourPattern_of_named_roles {H : List Mask} (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hA : encodeLabels [f 0,f 1,f 2] ∈ H)
    (hB : encodeLabels [f 3,f 4,f 5] ∈ H)
    (h1 : encodeLabels [f 8,f 9,f 10] ∈ H)
    (h2 : encodeLabels [f 8,f 11,f 12] ∈ H)
    (h3 : encodeLabels [f 9,f 11,f 13] ∈ H)
    (h4 : encodeLabels [f 10,f 12,f 13] ∈ H) : PaschFourPattern H := by
  refine ⟨f,hi,hs,?_⟩
  intro t ht
  simp [basePasch] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · change renameMask f (encodeLabels ([0,1,2] : List Label)) ∈ H
    rw [rename_encode]
    exact hA
  · change renameMask f (encodeLabels ([3,4,5] : List Label)) ∈ H
    rw [rename_encode]
    exact hB
  · change renameMask f (encodeLabels ([8,9,10] : List Label)) ∈ H
    rw [rename_encode]
    exact h1
  · change renameMask f (encodeLabels ([8,11,12] : List Label)) ∈ H
    rw [rename_encode]
    exact h2
  · change renameMask f (encodeLabels ([9,11,13] : List Label)) ∈ H
    rw [rename_encode]
    exact h3
  · change renameMask f (encodeLabels ([10,12,13] : List Label)) ∈ H
    rw [rename_encode]
    exact h4

theorem exists_two_missing_roles {L : List Label} (h : L.length = 12) :
    ∃ x y : Label, x ∉ L ∧ y ∉ L ∧ x ≠ y := by
  classical
  by_cases hx : ∃ x : Label, x ∉ L
  · obtain ⟨x,hx⟩ := hx
    have hlen : (x::L).length = 13 := by simp [h]
    obtain ⟨y,hy⟩ := exists_missing_role hlen
    refine ⟨x,y,hx,fun ht => hy (List.mem_cons_of_mem _ ht),?_⟩
    intro he
    subst y
    exact hy (by simp)
  · exfalso
    have hsub : List.finRange 14 ⊆ L := by
      intro i _
      by_cases hi : i ∈ L
      · exact hi
      · exact False.elim (hx ⟨i,hi⟩)
    have hl := (List.nodup_finRange 14).length_le_of_subset hsub
    rw [List.length_finRange,h] at hl
    omega

theorem paschFourPattern_of_no_concurrent {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h4 : (residue H a b).length = 4) (hR : (residue H a b).Nodup)
    (hNC : ¬TripleConcurrent (residue H a b)) : PaschFourPattern H := by
  let R := residue H a b
  let c₁ := R[0]'(by change 0 < (residue H a b).length; omega)
  let c₂ := R[1]'(by change 1 < (residue H a b).length; omega)
  let c₃ := R[2]'(by change 2 < (residue H a b).length; omega)
  let c₄ := R[3]'(by change 3 < (residue H a b).length; omega)
  have hr : residue H a b = [c₁,c₂,c₃,c₄] := List.eq_getElem_of_length_eq_four R h4
  have h₁ : c₁ ∈ residue H a b := by rw [hr]; simp
  have h₂ : c₂ ∈ residue H a b := by rw [hr]; simp
  have h₃ : c₃ ∈ residue H a b := by rw [hr]; simp
  have h₄ : c₄ ∈ residue H a b := by rw [hr]; simp
  have hN : [c₁,c₂,c₃,c₄].Nodup := hr ▸ hR
  have hnC : c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₃ ≠ c₄ := by
    simpa [List.nodup_cons, and_assoc] using hN
  rcases hnC with ⟨hn12,hn13,hn14,hn23,hn24,hn34⟩
  have nc123 (p : Label) (h1 : bit c₁ p) (h2 : bit c₂ p) (h3 : bit c₃ p) : False :=
    hNC ⟨p,c₁,h₁,c₂,h₂,c₃,h₃,hn12,hn13,hn23,h1,h2,h3⟩
  have nc124 (p : Label) (h1 : bit c₁ p) (h2 : bit c₂ p) (h4 : bit c₄ p) : False :=
    hNC ⟨p,c₁,h₁,c₂,h₂,c₄,h₄,hn12,hn14,hn24,h1,h2,h4⟩
  have nc134 (p : Label) (h1 : bit c₁ p) (h3 : bit c₃ p) (h4 : bit c₄ p) : False :=
    hNC ⟨p,c₁,h₁,c₃,h₃,c₄,h₄,hn13,hn14,hn34,h1,h3,h4⟩
  have nc234 (p : Label) (h2 : bit c₂ p) (h3 : bit c₃ p) (h4 : bit c₄ p) : False :=
    hNC ⟨p,c₂,h₂,c₃,h₃,c₄,h₄,hn23,hn24,hn34,h2,h3,h4⟩
  have hI := residue_intersecting ha hb hab hn
  rcases mem_residue.mp h₁ with ⟨h1H,ha₁,hb₁⟩
  rcases mem_residue.mp h₂ with ⟨h2H,ha₂,hb₂⟩
  rcases mem_residue.mp h₃ with ⟨h3H,ha₃,hb₃⟩
  rcases mem_residue.mp h₄ with ⟨h4H,ha₄,hb₄⟩
  obtain ⟨x12,h12₁,h12₂⟩ := common_label_of_not_disjoint (htr c₁ h1H).1 (hI c₁ h₁ c₂ h₂)
  obtain ⟨x13,h13₁,h13₃⟩ := common_label_of_not_disjoint (htr c₁ h1H).1 (hI c₁ h₁ c₃ h₃)
  obtain ⟨x14,h14₁,h14₄⟩ := common_label_of_not_disjoint (htr c₁ h1H).1 (hI c₁ h₁ c₄ h₄)
  obtain ⟨x23,h23₂,h23₃⟩ := common_label_of_not_disjoint (htr c₂ h2H).1 (hI c₂ h₂ c₃ h₃)
  obtain ⟨x24,h24₂,h24₄⟩ := common_label_of_not_disjoint (htr c₂ h2H).1 (hI c₂ h₂ c₄ h₄)
  obtain ⟨x34,h34₃,h34₄⟩ := common_label_of_not_disjoint (htr c₃ h3H).1 (hI c₃ h₃ c₄ h₄)
  have n12_13 : x12 ≠ x13 := fun h => nc123 x12 h12₁ h12₂ (h.symm ▸ h13₃)
  have n12_14 : x12 ≠ x14 := fun h => nc124 x12 h12₁ h12₂ (h.symm ▸ h14₄)
  have n12_23 : x12 ≠ x23 := fun h => nc123 x12 h12₁ h12₂ (h.symm ▸ h23₃)
  have n12_24 : x12 ≠ x24 := fun h => nc124 x12 h12₁ h12₂ (h.symm ▸ h24₄)
  have n12_34 : x12 ≠ x34 := fun h => nc123 x12 h12₁ h12₂ (h.symm ▸ h34₃)
  have n13_14 : x13 ≠ x14 := fun h => nc134 x13 h13₁ h13₃ (h.symm ▸ h14₄)
  have n13_23 : x13 ≠ x23 := fun h => nc123 x13 h13₁ (h.symm ▸ h23₂) h13₃
  have n13_24 : x13 ≠ x24 := fun h => nc123 x13 h13₁ (h.symm ▸ h24₂) h13₃
  have n13_34 : x13 ≠ x34 := fun h => nc134 x13 h13₁ h13₃ (h.symm ▸ h34₄)
  have n14_23 : x14 ≠ x23 := fun h => nc124 x14 h14₁ (h.symm ▸ h23₂) h14₄
  have n14_24 : x14 ≠ x24 := fun h => nc124 x14 h14₁ (h.symm ▸ h24₂) h14₄
  have n14_34 : x14 ≠ x34 := fun h => nc134 x14 h14₁ (h.symm ▸ h34₃) h14₄
  have n23_24 : x23 ≠ x24 := fun h => nc234 x23 h23₂ h23₃ (h.symm ▸ h24₄)
  have n23_34 : x23 ≠ x34 := fun h => nc234 x23 h23₂ h23₃ (h.symm ▸ h34₄)
  have n24_34 : x24 ≠ x34 := fun h => nc234 x24 h24₂ (h.symm ▸ h34₃) h24₄
  have he1 := list_eq_of_three_support (htr c₁ h1H) h12₁ h13₁ h14₁ n12_13 n12_14 n13_14
  have he2 := list_eq_of_three_support (htr c₂ h2H) h12₂ h23₂ h24₂ n12_23 n12_24 n23_24
  have he3 := list_eq_of_three_support (htr c₃ h3H) h13₃ h23₃ h34₃ n13_23 n13_34 n23_34
  have he4 := list_eq_of_three_support (htr c₄ h4H) h14₄ h24₄ h34₄ n14_24 n14_34 n24_34
  let F := [x12,x13,x14,x23,x24,x34]
  have hFN : F.Nodup := by
    simp [F,n12_13,n12_14,n12_23,n12_24,n12_34,n13_14,n13_23,n13_24,n13_34,
      n14_23,n14_24,n14_34,n23_24,n23_34,n24_34]
  have hFbit (x : Label) (hx : x ∈ F) : bit c₁ x ∨ bit c₂ x ∨ bit c₃ x ∨ bit c₄ x := by
    simp [F] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl h12₁
    · exact .inl h13₁
    · exact .inl h14₁
    · exact .inr (.inl h23₂)
    · exact .inr (.inl h24₂)
    · exact .inr (.inr (.inl h34₃))
  obtain ⟨a₁,a₂,a₃,_,_,_,has,_⟩ := mask_of_support_three (htr a ha)
  obtain ⟨b₁,b₂,b₃,_,_,_,hbs,_⟩ := mask_of_support_three (htr b hb)
  have haem : a = encodeLabels [a₁,a₂,a₃] := by
    apply encode_of_support_perm (htr a ha).1
    rw [has]
  have hbem : b = encodeLabels [b₁,b₂,b₃] := by
    apply encode_of_support_perm (htr b hb).1
    rw [hbs]
  let A := support a ++ support b
  have hAN : A.Nodup := by
    apply no_dup_append_of_neq ((List.nodup_finRange 14).filter _) ((List.nodup_finRange 14).filter _)
    intro x hx y hy h
    subst y
    exact no_common_of_disjoint (htr a ha).1 hab (mem_support.mp hx) (mem_support.mp hy)
  have hAF : ∀ x ∈ A, ∀ y ∈ F, x ≠ y := by
    intro x hx y hy h
    subst y
    rcases List.mem_append.mp hx with h | h
    · have hA := mem_support.mp h
      rcases hFbit x hy with h1 | h2 | h3 | h4'
      · exact no_common_of_disjoint (htr a ha).1 ha₁ hA h1
      · exact no_common_of_disjoint (htr a ha).1 ha₂ hA h2
      · exact no_common_of_disjoint (htr a ha).1 ha₃ hA h3
      · exact no_common_of_disjoint (htr a ha).1 ha₄ hA h4'
    · have hB := mem_support.mp h
      rcases hFbit x hy with h1 | h2 | h3 | h4'
      · exact no_common_of_disjoint (htr b hb).1 hb₁ hB h1
      · exact no_common_of_disjoint (htr b hb).1 hb₂ hB h2
      · exact no_common_of_disjoint (htr b hb).1 hb₃ hB h3
      · exact no_common_of_disjoint (htr b hb).1 hb₄ hB h4'
  have h12 : (A ++ F).length = 12 := by simp [A,F,has,hbs]
  obtain ⟨z6,z7,hz6,hz7,hzne⟩ := exists_two_missing_roles h12
  have h6A : z6 ∉ A := fun h => hz6 (List.mem_append_left _ h)
  have h7A : z7 ∉ A := fun h => hz7 (List.mem_append_left _ h)
  have h6F : z6 ∉ F := fun h => hz6 (List.mem_append_right _ h)
  have h7F : z7 ∉ F := fun h => hz7 (List.mem_append_right _ h)
  have hFFN : (z6 :: z7 :: F).Nodup := by
    simp [List.nodup_cons,hzne,h6F,h7F,hFN]
  have hFinalN : (A ++ (z6 :: z7 :: F)).Nodup := by
    apply no_dup_append_of_neq hAN hFFN
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun h => h6A (h ▸ hx)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact fun h => h7A (h ▸ hx)
      · exact hAF x hx y hy
  let roles := [a₁,a₂,a₃,b₁,b₂,b₃,z6,z7,x12,x13,x14,x23,x24,x34]
  have hrolesN : roles.Nodup := by
    simpa [roles,A,F,has,hbs] using hFinalN
  obtain ⟨f,hfi,hfs,hf⟩ := role_map_assoc (L := roles) rfl hrolesN
  have f0 : f 0 = a₁ := hf 0
  have f1 : f 1 = a₂ := hf 1
  have f2 : f 2 = a₃ := hf 2
  have f3 : f 3 = b₁ := hf 3
  have f4 : f 4 = b₂ := hf 4
  have f5 : f 5 = b₃ := hf 5
  have f8 : f 8 = x12 := hf 8
  have f9 : f 9 = x13 := hf 9
  have f10 : f 10 = x14 := hf 10
  have f11 : f 11 = x23 := hf 11
  have f12 : f 12 = x24 := hf 12
  have f13 : f 13 = x34 := hf 13
  apply paschFourPattern_of_named_roles f hfi hfs
  · rw [f0,f1,f2,←haem]
    exact ha
  · rw [f3,f4,f5,←hbem]
    exact hb
  · rw [f8,f9,f10,←he1]
    exact h1H
  · rw [f8,f11,f12,←he2]
    exact h2H
  · rw [f9,f11,f13,←he3]
    exact h3H
  · rw [f10,f12,f13,←he4]
    exact h4H

theorem exact_four_residue_shapes {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hN : H.Nodup) (hn : ¬HasFour H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h4 : (residue H a b).length = 4) :
    FanoFourPattern H ∨ PaschFourPattern H := by
  classical
  have hR : (residue H a b).Nodup := hN.filter _
  by_cases hc : TripleConcurrent (residue H a b)
  · rcases hc with ⟨p,c₁,h₁,c₂,h₂,c₃,h₃,hn12,hn13,hn23,hp₁,hp₂,hp₃⟩
    have hnon := no_four_concurrent_in_residue htr hlin ha hb hab
      (E := residue H a b) (fun _ h => h) hR h4 (p := p)
    have hex : ∃ c₄ ∈ residue H a b, ¬bit c₄ p := by
      by_cases h : ∃ c₄ ∈ residue H a b, ¬bit c₄ p
      · exact h
      exfalso
      apply hnon
      intro c hc
      by_cases hp : bit c p
      · exact hp
      exact False.elim (h ⟨c,hc,hp⟩)
    obtain ⟨c₄,h₄,hp₄⟩ := hex
    exact .inl (fanoFourPattern_of_concurrent_residue htr hlin hn ha hb hab
      h₁ h₂ h₃ h₄ hn12 hn13 hn23 hp₁ hp₂ hp₃ hp₄)
  · exact .inr (paschFourPattern_of_no_concurrent htr hn ha hb hab h4 hR hc)

#print axioms paschFourPattern_of_no_concurrent
#print axioms exact_four_residue_shapes
end ShanDenseSemantics
