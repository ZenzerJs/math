import ShanDenseNormalizedRow


namespace ShanDenseSemantics

def encodeLabels : List Label → Mask
  | [] => 0
  | i::is => vertexMask i.val ||| encodeLabels is

theorem bit_encodeLabels {i : Label} {L : List Label} :
    bit (encodeLabels L) i ↔ i ∈ L := by
  induction L with
  | nil => simp [encodeLabels, bit]
  | cons j js ih =>
      simp [encodeLabels, bit_or, bit_vertex, ih, Fin.ext_iff, eq_comm]

theorem encodeLabels_lt (L : List Label) : encodeLabels L < 2^14 := by
  induction L with
  | nil => decide
  | cons i is ih =>
      apply Nat.or_lt_two_pow _ ih
      simpa [vertexMask, Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (a := 2) (by decide) i.isLt

def renameMask (f : Label → Label) (t : Mask) : Mask :=
  encodeLabels ((support t).map f)

theorem rename_lt (f : Label → Label) (t : Mask) : renameMask f t < 2^14 :=
  encodeLabels_lt _

theorem bit_rename {f : Label → Label} {t : Mask} {i : Label} :
    bit (renameMask f t) i ↔ ∃ j : Label, bit t j ∧ f j = i := by
  unfold renameMask
  rw [bit_encodeLabels, List.mem_map]
  simp only [mem_support]

theorem bit_rename_at {f : Label → Label} (hf : Function.Injective f) {t : Mask} {i : Label} :
    bit (renameMask f t) (f i) ↔ bit t i := by
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := bit_rename.mp h
    exact hf hji ▸ hj
  · intro h
    exact bit_rename.mpr ⟨i,h,rfl⟩

theorem testBit_rename_at {f : Label → Label} (hf : Function.Injective f) (t : Mask) (i : Label) :
    (renameMask f t).testBit (f i).val = t.testBit i.val :=
  Bool.eq_iff_iff.mpr (bit_rename_at hf)

theorem rename_inj_bounded {f : Label → Label} (hf : Function.Injective f)
    {a b : Mask} (ha : a < 2^14) (hb : b < 2^14)
    (h : renameMask f a = renameMask f b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 14
  · have h' := congrArg (fun t : Mask => t.testBit (f ⟨i,hi⟩).val) h
    simpa only [testBit_rename_at hf] using h'
  · have hpow : 2^14 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]

theorem rename_triple {f : Label → Label} (hf : Function.Injective f)
    {t : Mask} (h : triple t) : triple (renameMask f t) := by
  refine ⟨rename_lt f t,?_⟩
  have hn₁ : (support (renameMask f t)).Nodup := (List.nodup_finRange 14).filter _
  have hn₂ : ((support t).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have hn : (support t).Nodup := (List.nodup_finRange 14).filter _
    exact (List.nodup_iff_pairwise_ne.mp hn).imp (fun hneq he => hneq (hf he))
  have p : (support (renameMask f t)).Perm ((support t).map f) := by
    apply (List.perm_ext_iff_of_nodup hn₁ hn₂).mpr
    intro i
    simp [mem_support, bit_rename, List.mem_map]
  rw [p.length_eq, List.length_map]
  exact h.2

theorem rename_disjoint_iff {f : Label → Label} (hf : Function.Injective f)
    {a b : Mask} (ha : a < 2^14) :
    disjoint (renameMask f a) (renameMask f b) ↔ disjoint a b := by
  rw [disjoint_labels_iff (rename_lt f a),disjoint_labels_iff ha]
  constructor
  · intro h i hi
    exact h (f i) ⟨(bit_rename_at hf).mpr hi.1,(bit_rename_at hf).mpr hi.2⟩
  · intro h i hi
    obtain ⟨x,hxa,hxi⟩ := bit_rename.mp hi.1
    obtain ⟨y,hyb,hyi⟩ := bit_rename.mp hi.2
    have hxy := hf (hxi.trans hyi.symm)
    exact h x ⟨hxa,hxy.symm ▸ hyb⟩

theorem rename_oneCommon {f : Label → Label} (hf : Function.Injective f)
    {a b : Mask} (h : oneCommon a b) :
    oneCommon (renameMask f a) (renameMask f b) := by
  intro i j hai hbi haj hbj
  obtain ⟨x,hxa,hxi⟩ := bit_rename.mp hai
  obtain ⟨x',hx'b,hx'i⟩ := bit_rename.mp hbi
  obtain ⟨y,hya,hyj⟩ := bit_rename.mp haj
  obtain ⟨y',hy'b,hy'j⟩ := bit_rename.mp hbj
  have hx := hf (hxi.trans hx'i.symm)
  have hy := hf (hyj.trans hy'j.symm)
  have hxy := h x y hxa (hx.symm ▸ hx'b) hya (hy.symm ▸ hy'b)
  exact hxi.symm.trans ((congrArg f hxy).trans hyj)

theorem rename_nodup {f : Label → Label} (hf : Function.Injective f)
    {H : List Mask} (ht : ∀ t ∈ H, t < 2^14) (hn : H.Nodup) :
    (H.map (renameMask f)).Nodup := by
  induction H with
  | nil => simp
  | cons t ts ih =>
      rw [List.map_cons, List.nodup_cons] at ⊢
      rcases List.nodup_cons.mp hn with ⟨htn,hts⟩
      constructor
      · intro hh
        obtain ⟨q,hq,heq⟩ := List.mem_map.mp hh
        have h' := rename_inj_bounded hf (ht q (List.mem_cons_of_mem _ hq))
           (ht t (by simp)) heq
        exact htn (h' ▸ hq)
      · exact ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)) hts

theorem rename_linear {f : Label → Label} (hf : Function.Injective f) {H : List Mask}
    (h : Linear H) : Linear (H.map (renameMask f)) := by
  intro a ha b hb hab
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact rename_oneCommon hf (h x hx y hy (fun he => hab (congrArg (renameMask f) he)))

theorem rename_noFour {f : Label → Label} (hf : Function.Injective f) {H : List Mask}
    (ht : ∀ t ∈ H, t < 2^14) (h : ¬HasFour H) : ¬HasFour (H.map (renameMask f)) := by
  intro hf4
  rcases hf4 with ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd⟩
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
  obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
  have ra (u : Mask) := rename_disjoint_iff (b := u) hf (ht a' ha')
  have rb (u : Mask) := rename_disjoint_iff (b := u) hf (ht b' hb')
  exact h ⟨a',ha',b',hb',c',hc',d',hd',(ra b').mp hab,(ra c').mp hac,(ra d').mp had,
    (rb c').mp hbc,(rb d').mp hbd,(rename_disjoint_iff hf (ht c' hc')).mp hcd⟩

theorem rename_minDegree {f : Label → Label} (hf : Function.Injective f)
    (hs : Function.Surjective f) {H : List Mask} (h : MinDegree H) :
    MinDegree (H.map (renameMask f)) := by
  intro i
  obtain ⟨j,rfl⟩ := hs i
  change 4 ≤ ((H.map (renameMask f)).filter (fun t => t.testBit (f j).val)).length
  rw [List.filter_map, List.length_map]
  simpa [Function.comp_def, testBit_rename_at hf] using h j

theorem rename_remainderBound {f : Label → Label} (hf : Function.Injective f)
    {H : List Mask} {cap : Nat} (ht : ∀ t ∈ H, t < 2^14) (h : RemainderBound cap H) :
    RemainderBound cap (H.map (renameMask f)) := by
  intro a ha b hb hab
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have h1 := rename_disjoint_iff (b := y) hf (ht x hx)
  have hEq : residue (H.map (renameMask f)) (renameMask f x) (renameMask f y) =
      (residue H x y).map (renameMask f) := by
    unfold residue
    rw [List.filter_map]
    have hPred (u : Mask) :
        ((disjointB (renameMask f x) (renameMask f u)) &&
          (disjointB (renameMask f y) (renameMask f u))) = (disjointB x u && disjointB y u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, disjointB_eq_true]
      rw [rename_disjoint_iff hf (ht x hx), rename_disjoint_iff hf (ht y hy)]
    simp [Function.comp_def, hPred]
  rw [hEq, List.length_map]
  exact h x hx y hy (h1.mp hab)

#print axioms rename_triple
#print axioms rename_linear
#print axioms rename_noFour
#print axioms rename_minDegree
#print axioms rename_remainderBound
end ShanDenseSemantics


namespace ShanDenseSemantics
open ShanDenseSearch (fanoSeed)

def p3 (p : Fin 6) (i : Fin 3) : Fin 3 :=
  let choices : List (List (Fin 3)) :=
    [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
  (((choices[p.val]?).getD [])[i.val]?).getD 0

def aPerm (l r : Fin 6) (i : Label) : Label :=
  if hl : i.val < 3 then
    ⟨(p3 l ⟨i.val,hl⟩).val, Nat.lt_trans (p3 l ⟨i.val,hl⟩).isLt (by decide)⟩
  else if hr : i.val < 6 then
    let j : Fin 3 := ⟨i.val-3, by omega⟩
    ⟨3+(p3 r j).val, by have := (p3 r j).isLt; omega⟩
  else i

set_option maxHeartbeats 0 in
theorem aPerm_injective : ∀ l r : Fin 6, Function.Injective (aPerm l r) := by
  change ∀ l r : Fin 6, ∀ i j : Label, aPerm l r i = aPerm l r j → i = j
  decide +kernel

set_option maxHeartbeats 0 in
theorem aPerm_surjective : ∀ l r : Fin 6, Function.Surjective (aPerm l r) := by
  change ∀ l r : Fin 6, ∀ j : Label, ∃ i : Label, aPerm l r i = j
  decide +kernel

set_option maxHeartbeats 0 in
theorem aPerm_preserves_A : ∀ l r : Fin 6, ∀ i : Label,
    (aPerm l r i).val < 7 ↔ i.val < 7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem aPerm_preserves_seed : ∀ l r : Fin 6,
    ([7,56] ++ fanoSeed).map (renameMask (aPerm l r)) = [7,56] ++ fanoSeed := by decide +kernel

def subfamilies : List Mask → List (List Mask)
  | [] => [[]]
  | p :: ps => let tails := subfamilies ps; tails ++ tails.map (p :: ·)

theorem filter_mem_subfamilies (p : Mask → Bool) (L : List Mask) :
    L.filter p ∈ subfamilies L := by
  induction L with
  | nil => simp [subfamilies]
  | cons q qs ih =>
      simp only [subfamilies, List.filter_cons]
      split
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
      · exact List.mem_append_left _ ih

def familyLinearB : List Mask → Bool
  | [] => true
  | p :: ps => ps.all (linearPairB p) && familyLinearB ps

theorem familyLinearB_of_Linear {H : List Mask} (hn : H.Nodup)
    (hb : ∀ t ∈ H, t < 2^14) (hl : Linear H) : familyLinearB H = true := by
  induction H with
  | nil => rfl
  | cons t ts ih =>
      rw [familyLinearB, Bool.and_eq_true]
      rcases List.nodup_cons.mp hn with ⟨ht, hts⟩
      constructor
      · apply List.all_eq_true.mpr
        intro q hq
        have htq : t ≠ q := fun h => ht (h.symm ▸ hq)
        exact (linearPairB_eq_true (hb t (by simp))).mpr
          (hl t (by simp) q (List.mem_cons_of_mem _ hq) htq)
      · exact ih hts (fun q hq => hb q (List.mem_cons_of_mem _ hq))
          (fun x hx y hy hne => hl x (List.mem_cons_of_mem _ hx)
            y (List.mem_cons_of_mem _ hy) hne)

def normalizedPureA (E : List Mask) : Bool :=
  (List.finRange 6).any (fun l =>
    (List.finRange 6).any (fun r =>
      (E.map (renameMask (aPerm l r))).isPerm ([73,82,100].take E.length)))

private def pureAOrbitCheck : Bool :=
  (subfamilies pureALinks).all fun E => !familyLinearB E || normalizedPureA E

set_option maxHeartbeats 0 in
private theorem pureAOrbitCheck_true : pureAOrbitCheck = true := by decide +kernel

theorem pureA_normalize {E : List Mask} (hn : E.Nodup)
    (hs : E ⊆ pureALinks) (hb : ∀ t ∈ E, t < 2^14) (hl : Linear E) :
    ∃ l r : Fin 6, (E.map (renameMask (aPerm l r))).Perm ([73,82,100].take E.length) := by
  let D := pureALinks.filter (fun t => E.contains t)
  have hDN : D.Nodup := (show pureALinks.Nodup from by decide).filter _
  have hperm : D.Perm E := by
    apply (List.perm_ext_iff_of_nodup hDN hn).mpr
    intro t
    simp [D, List.mem_filter]
    exact fun h => hs h
  have hDB : ∀ t ∈ D, t < 2^14 := fun t ht => hb t (hperm.mem_iff.mp ht)
  have hDL : Linear D := fun x hx y hy hxy =>
    hl x (hperm.mem_iff.mp hx) y (hperm.mem_iff.mp hy) hxy
  have hlin := familyLinearB_of_Linear hDN hDB hDL
  have hsub : D ∈ subfamilies pureALinks := filter_mem_subfamilies _ _
  have hver := List.all_eq_true.mp pureAOrbitCheck_true D hsub
  simp [hlin, normalizedPureA, List.isPerm_iff] at hver
  obtain ⟨l,r,hr⟩ := hver
  refine ⟨l,r,(hperm.symm.map _).trans ?_⟩
  simpa only [hperm.length_eq] using hr

theorem pureA_normalize_length {E : List Mask} (hn : E.Nodup)
    (hs : E ⊆ pureALinks) (hb : ∀ t ∈ E, t < 2^14) (hl : Linear E) :
    E.length ≤ 3 := by
  obtain ⟨_,_,h⟩ := pureA_normalize hn hs hb hl
  have hh := h.length_eq
  simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at hh
  omega

#print axioms aPerm_injective
#print axioms aPerm_surjective
#print axioms aPerm_preserves_A
#print axioms aPerm_preserves_seed
#print axioms pureA_normalize
#print axioms pureA_normalize_length
end ShanDenseSemantics

