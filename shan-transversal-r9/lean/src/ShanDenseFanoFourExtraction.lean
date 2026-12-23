import ShanDenseFanoFourRoles


namespace ShanDenseSemantics

theorem encode_of_support_perm {t : Mask} {L : List Label} (ht : t < 2^14)
    (h : (support t).Perm L) : t = encodeLabels L := by
  apply mask_eq_of_bits ht (encodeLabels_lt L)
  intro i
  rw [← mem_support, bit_encodeLabels]
  exact h.mem_iff

theorem triple_completion {t : Mask} {x y : Label} (ht : triple t)
    (hx : bit t x) (hy : bit t y) (hxy : x ≠ y) :
    ∃ z : Label, z ≠ x ∧ z ≠ y ∧ (support t).Perm [x,y,z] ∧ t = encodeLabels [x,y,z] := by
  let S := support t
  have hN : S.Nodup := (List.nodup_finRange 14).filter _
  have hxS : x ∈ S := mem_support.mpr hx
  have hyS : y ∈ S := mem_support.mpr hy
  have hy' : y ∈ S.erase x := hN.mem_erase_iff.mpr ⟨hxy.symm,hyS⟩
  have hlen := ht.2
  have hRest : ((S.erase x).erase y).length = 1 := by
    rw [List.length_erase_of_mem hy', List.length_erase_of_mem hxS]
    change (support t).length - 1 - 1 = 1
    rw [hlen]
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hRest
  have hmem : z ∈ (S.erase x).erase y := by rw [hz]; simp
  have hzm := (hN.erase x).mem_erase_iff.mp hmem
  have hxz := (hN.mem_erase_iff.mp hzm.2).1
  have p := (List.perm_cons_erase hxS).trans ((List.perm_cons_erase hy').cons x)
  rw [hz] at p
  exact ⟨z,hxz,hzm.1,p,encode_of_support_perm ht.1 p⟩

theorem list_perm_of_nodup_subset_length {α : Type} [BEq α] [LawfulBEq α]
    {A B : List α} (hAn : A.Nodup) (hBn : B.Nodup) (hs : A ⊆ B)
    (hLen : A.length = B.length) : A.Perm B := by
  classical
  apply (List.perm_ext_iff_of_nodup hAn hBn).mpr
  intro t
  constructor
  · exact fun he => hs he
  · intro hB
    by_cases hA : t ∈ A
    · exact hA
    exfalso
    have hSub : A ⊆ B.erase t := by
      intro u hu
      have hne : u ≠ t := fun he => hA (he ▸ hu)
      exact hBn.mem_erase_iff.mpr ⟨hne,hs hu⟩
    have hle := hAn.length_le_of_subset hSub
    rw [List.length_erase_of_mem hB,hLen] at hle
    have hpos := List.length_pos_of_mem hB
    omega

theorem common_label_of_not_disjoint {a b : Mask} (ha : a < 2^14) (hb : ¬disjoint a b) :
    ∃ i : Label, bit a i ∧ bit b i := by
  classical
  by_cases h : ∃ i : Label, bit a i ∧ bit b i
  · exact h
  · exact False.elim (hb ((disjoint_labels_iff ha).mpr (fun i hi => h ⟨i,hi⟩)))

theorem no_common_of_disjoint {a b : Mask} {i : Label}
    (ha : a < 2^14) (hab : disjoint a b) (hi : bit a i) : ¬bit b i :=
  fun hj => (disjoint_labels_iff ha).mp hab i ⟨hi,hj⟩

theorem list_eq_of_three_support {t : Mask} {x y z : Label}
    (ht : triple t) (hx : bit t x) (hy : bit t y) (hz : bit t z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    t = encodeLabels [x,y,z] := by
  have hN : [x,y,z].Nodup := by simp [hxy,hxz,hyz]
  have hTN : (support t).Nodup := (List.nodup_finRange 14).filter _
  have hs : [x,y,z] ⊆ support t := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_support.mpr hx
    · exact mem_support.mpr hy
    · exact mem_support.mpr hz
  have hlen : [x,y,z].length = (support t).length := ht.2.symm
  exact encode_of_support_perm ht.1 (list_perm_of_nodup_subset_length hN hTN hs hlen).symm

theorem no_dup_append_of_neq {α : Type} {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA,hB,h⟩

theorem role_map_assoc {L : List Label} (hlen : L.length = 14) (hn : L.Nodup) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ∀ i : Label, f i = L[i.val]'(by rw [hlen]; exact i.isLt) := by
  let f (i : Label) := L[i.val]'(by rw [hlen]; exact i.isLt)
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.ext (hn.getElem_inj.mp h)
  have hp : L.Perm (List.finRange 14) :=
    list_perm_of_nodup_subset_length hn (List.nodup_finRange 14) (by intro i _; exact List.mem_finRange i)
      (hlen.trans List.length_finRange.symm)
  have hfs : Function.Surjective f := by
    intro j
    have hj := hp.mem_iff.mpr (List.mem_finRange j)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hj
    exact ⟨⟨i,by rw [← hlen]; exact hi⟩,he⟩
  exact ⟨f,hfi,hfs,fun _ => rfl⟩

theorem exists_missing_role {L : List Label} (h : L.length = 13) :
    ∃ i : Label, i ∉ L := by
  classical
  by_cases hx : ∃ i : Label, i ∉ L
  · exact hx
  exfalso
  have hsub : List.finRange 14 ⊆ L := by
    intro i _
    by_cases hi : i ∈ L
    · exact hi
    · exact False.elim (hx ⟨i,hi⟩)
  have hl := (List.nodup_finRange 14).length_le_of_subset hsub
  rw [List.length_finRange,h] at hl
  omega

#print axioms triple_completion
#print axioms role_map_assoc
end ShanDenseSemantics


namespace ShanDenseSemantics

theorem leaf_has_bit {t : Mask} {p x y : Label}
    (h : (support t).Perm [p,x,y]) {z : Label} (hz : z ∈ [x,y]) : bit t z :=
  mem_support.mp (h.mem_iff.mpr (List.mem_cons_of_mem _ hz))

theorem common_center_leaves_distinct {a b : Mask} {p x y : Label}
    (h : oneCommon a b) (hpa : bit a p) (hpb : bit b p)
    (hxa : bit a x) (hyb : bit b y) (hx : x ≠ p) : x ≠ y := by
  intro hxy
  subst y
  exact hx (h p x hpa hpb hxa hyb).symm

theorem fanoFourPattern_of_concurrent_residue {H : List Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hn : ¬ HasFour H)
    {a b c₁ c₂ c₃ c₄ : Mask} (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (hc₁ : c₁ ∈ residue H a b) (hc₂ : c₂ ∈ residue H a b)
    (hc₃ : c₃ ∈ residue H a b) (hc₄ : c₄ ∈ residue H a b)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    {p : Label} (hp₁ : bit c₁ p) (hp₂ : bit c₂ p) (hp₃ : bit c₃ p)
    (hp₄ : ¬bit c₄ p) : FanoFourPattern H := by
  have hInf := residue_intersecting ha hb hab hn
  rcases mem_residue.mp hc₁ with ⟨hc₁H,ha₁,hb₁⟩
  rcases mem_residue.mp hc₂ with ⟨hc₂H,ha₂,hb₂⟩
  rcases mem_residue.mp hc₃ with ⟨hc₃H,ha₃,hb₃⟩
  rcases mem_residue.mp hc₄ with ⟨hc₄H,_,_⟩
  obtain ⟨x₁,hx₁,hx₄₁⟩ := common_label_of_not_disjoint (htr c₁ hc₁H).1 (hInf c₁ hc₁ c₄ hc₄)
  obtain ⟨x₂,hx₂,hx₄₂⟩ := common_label_of_not_disjoint (htr c₂ hc₂H).1 (hInf c₂ hc₂ c₄ hc₄)
  obtain ⟨x₃,hx₃,hx₄₃⟩ := common_label_of_not_disjoint (htr c₃ hc₃H).1 (hInf c₃ hc₃ c₄ hc₄)
  have hx₁p : x₁ ≠ p := fun h => hp₄ (h ▸ hx₄₁)
  have hx₂p : x₂ ≠ p := fun h => hp₄ (h ▸ hx₄₂)
  have hx₃p : x₃ ≠ p := fun h => hp₄ (h ▸ hx₄₃)
  have hl12 := hl c₁ hc₁H c₂ hc₂H hc12
  have hl13 := hl c₁ hc₁H c₃ hc₃H hc13
  have hl23 := hl c₂ hc₂H c₃ hc₃H hc23
  have hx12 := common_center_leaves_distinct hl12 hp₁ hp₂ hx₁ hx₂ hx₁p
  have hx13 := common_center_leaves_distinct hl13 hp₁ hp₃ hx₁ hx₃ hx₁p
  have hx23 := common_center_leaves_distinct hl23 hp₂ hp₃ hx₂ hx₃ hx₂p
  obtain ⟨y₁,hy₁p,hy₁x,hperm1,he1⟩ := triple_completion (htr c₁ hc₁H) hp₁ hx₁ hx₁p.symm
  obtain ⟨y₂,hy₂p,hy₂x,hperm2,he2⟩ := triple_completion (htr c₂ hc₂H) hp₂ hx₂ hx₂p.symm
  obtain ⟨y₃,hy₃p,hy₃x,hperm3,he3⟩ := triple_completion (htr c₃ hc₃H) hp₃ hx₃ hx₃p.symm
  have he4 := list_eq_of_three_support (htr c₄ hc₄H) hx₄₁ hx₄₂ hx₄₃ hx12 hx13 hx23
  let B₁ := [x₁,y₁]
  let B₂ := [x₂,y₂]
  let B₃ := [x₃,y₃]
  have nop₁ : ∀ x ∈ B₁, x ≠ p := by
    intro x hx
    have hh : x = x₁ ∨ x = y₁ := by simpa [B₁] using hx
    rcases hh with rfl | rfl
    · exact hx₁p
    · exact hy₁p
  have nop₂ : ∀ x ∈ B₂, x ≠ p := by
    intro x hx
    have hh : x = x₂ ∨ x = y₂ := by simpa [B₂] using hx
    rcases hh with rfl | rfl
    · exact hx₂p
    · exact hy₂p
  have nop₃ : ∀ x ∈ B₃, x ≠ p := by
    intro x hx
    have hh : x = x₃ ∨ x = y₃ := by simpa [B₃] using hx
    rcases hh with rfl | rfl
    · exact hx₃p
    · exact hy₃p
  have hB₁ : B₁.Nodup := by simp [B₁,hy₁x.symm]
  have hB₂ : B₂.Nodup := by simp [B₂,hy₂x.symm]
  have hB₃ : B₃.Nodup := by simp [B₃,hy₃x.symm]
  have hB12 : ∀ x ∈ B₁, ∀ y ∈ B₂, x ≠ y := fun x hx y hy =>
    common_center_leaves_distinct hl12 hp₁ hp₂ (leaf_has_bit hperm1 hx) (leaf_has_bit hperm2 hy) (nop₁ x hx)
  have hB13 : ∀ x ∈ B₁, ∀ y ∈ B₃, x ≠ y := fun x hx y hy =>
    common_center_leaves_distinct hl13 hp₁ hp₃ (leaf_has_bit hperm1 hx) (leaf_has_bit hperm3 hy) (nop₁ x hx)
  have hB23 : ∀ x ∈ B₂, ∀ y ∈ B₃, x ≠ y := fun x hx y hy =>
    common_center_leaves_distinct hl23 hp₂ hp₃ (leaf_has_bit hperm2 hx) (leaf_has_bit hperm3 hy) (nop₂ x hx)
  let FF := p :: (B₁ ++ B₂ ++ B₃)
  have hFF : FF.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact nop₁ p h rfl
        · exact nop₂ p h rfl
      · exact nop₃ p h rfl
    · apply no_dup_append_of_neq (no_dup_append_of_neq hB₁ hB₂ hB12) hB₃
      intro x hx y hy
      exact (List.mem_append.mp hx).elim (fun h => hB13 x h y hy) (fun h => hB23 x h y hy)
  have bitsFF (x : Label) (hx : x ∈ FF) : bit c₁ x ∨ bit c₂ x ∨ bit c₃ x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl hp₁
    · rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl (leaf_has_bit hperm1 h)
        · exact .inr (.inl (leaf_has_bit hperm2 h))
      · exact .inr (.inr (leaf_has_bit hperm3 h))
  obtain ⟨a₁,a₂,a₃,_,_,_,has,_⟩ := mask_of_support_three (htr a ha)
  obtain ⟨b₁,b₂,b₃,_,_,_,hbs,_⟩ := mask_of_support_three (htr b hb)
  have haem : a = encodeLabels [a₁,a₂,a₃] := by
    apply encode_of_support_perm (htr a ha).1
    rw [has]
  have hbem : b = encodeLabels [b₁,b₂,b₃] := by
    apply encode_of_support_perm (htr b hb).1
    rw [hbs]
  let AA := support a ++ support b
  have hAAN : AA.Nodup := by
    apply no_dup_append_of_neq ((List.nodup_finRange 14).filter _) ((List.nodup_finRange 14).filter _)
    intro i hi j hj he
    subst j
    exact no_common_of_disjoint (htr a ha).1 hab (mem_support.mp hi) (mem_support.mp hj)
  have hAAFF : ∀ x ∈ AA, ∀ y ∈ FF, x ≠ y := by
    intro x hx y hy he
    subst y
    rcases List.mem_append.mp hx with ha' | hb'
    · have hbA := mem_support.mp ha'
      have htA := (htr a ha).1
      rcases bitsFF x hy with h | h | h
      · exact no_common_of_disjoint htA ha₁ hbA h
      · exact no_common_of_disjoint htA ha₂ hbA h
      · exact no_common_of_disjoint htA ha₃ hbA h
    · have hbB := mem_support.mp hb'
      have htB := (htr b hb).1
      rcases bitsFF x hy with h | h | h
      · exact no_common_of_disjoint htB hb₁ hbB h
      · exact no_common_of_disjoint htB hb₂ hbB h
      · exact no_common_of_disjoint htB hb₃ hbB h
  have hAA13 : (AA ++ FF).length = 13 := by
    simp [AA, has, hbs, FF, B₁, B₂, B₃]
  obtain ⟨z,hz⟩ := exists_missing_role hAA13
  have hzAA : z ∉ AA := fun h => hz (List.mem_append_left _ h)
  have hzFF : z ∉ FF := fun h => hz (List.mem_append_right _ h)
  have hFinalN : (AA ++ (z :: FF)).Nodup := by
    apply no_dup_append_of_neq hAAN (List.nodup_cons.mpr ⟨hzFF,hFF⟩)
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact fun h => hzAA (h ▸ hx)
    · exact hAAFF x hx y h
  let roles : List Label := [a₁,a₂,a₃,b₁,b₂,b₃,z,p,x₁,y₁,x₂,y₂,x₃,y₃]
  have hrolesN : roles.Nodup := by
    simpa [roles, AA, FF, B₁, B₂, B₃, has, hbs] using hFinalN
  obtain ⟨f,hfinj,hfsurj,hf⟩ := role_map_assoc (L := roles) rfl hrolesN
  have f0 : f 0 = a₁ := hf 0
  have f1 : f 1 = a₂ := hf 1
  have f2 : f 2 = a₃ := hf 2
  have f3 : f 3 = b₁ := hf 3
  have f4 : f 4 = b₂ := hf 4
  have f5 : f 5 = b₃ := hf 5
  have f7 : f 7 = p := hf 7
  have f8 : f 8 = x₁ := hf 8
  have f9 : f 9 = y₁ := hf 9
  have f10 : f 10 = x₂ := hf 10
  have f11 : f 11 = y₂ := hf 11
  have f12 : f 12 = x₃ := hf 12
  have f13 : f 13 = y₃ := hf 13
  apply fanoFourPattern_of_named_roles f hfinj hfsurj
  · rw [f0,f1,f2,←haem]
    exact ha
  · rw [f3,f4,f5,←hbem]
    exact hb
  · rw [f7,f8,f9,←he1]
    exact hc₁H
  · rw [f7,f10,f11,←he2]
    exact hc₂H
  · rw [f7,f12,f13,←he3]
    exact hc₃H
  · rw [f8,f10,f12,←he4]
    exact hc₄H

#print axioms fanoFourPattern_of_concurrent_residue
end ShanDenseSemantics
