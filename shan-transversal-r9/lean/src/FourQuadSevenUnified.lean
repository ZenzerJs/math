import B51ThreePhysicalHoleCap
local notation "SV_at_most_one_common" => b51Priv% ShanRankNineArithmetic.at_most_one_common
local notation "SV_commonPoint" => b51Priv% ShanRankNineArithmetic.commonPoint
local notation "SV_common_edge_unique" => b51Priv% ShanRankNineArithmetic.common_edge_unique
local notation "SV_idxOf_inj_for_mem" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.idxOf_inj_for_mem
local notation "SV_indicator_sum" => b51Priv% ShanRankNineArithmetic.indicator_sum
local notation "SV_length_two_as_pair" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.length_two_as_pair
local notation "SV_outerMatching" => b51Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "SV_outerPairPts" => b51Priv% ShanRankNineArithmetic.B50Common.outerPairPts
local notation "SV_outer_matching_separated" => b51Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "SV_outer_pairs_apart" => b51Priv% ShanRankNineArithmetic.B50Common.outer_pairs_apart
local notation "SV_outer_point_info" => b51Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "SV_outside_line_info" => b51Priv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "SV_picked_lines_cover_bound" => b51Priv% ShanRankNineArithmetic.B50Common.picked_lines_cover_bound
local notation "SV_quad_erase_packing" => b51Priv% ShanRankNineArithmetic.B50Common.quad_erase_packing
local notation "SV_quad_packing_disjoint" => b51Priv% ShanRankNineArithmetic.B50Common.quad_packing_disjoint
local notation "SV_quad_packing_nodup" => b51Priv% ShanRankNineArithmetic.B50Common.quad_packing_nodup
local notation "SV_quad_packing_stars_perm_outside" => b51Priv% ShanRankNineArithmetic.B50Common.quad_packing_stars_perm_outside
local notation "SV_quad_stars_nodup" => b51Priv% ShanRankNineArithmetic.B50Common.quad_stars_nodup
local notation "SV_quadruple_of_length_four" => b51Priv% ShanLoFaroSevenChecker.quadruple_of_length_four
local notation "SV_star_anchor_outer" => b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "SV_star_iff" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "SV_star_len" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "SV_sum_map_const" => b51Priv% ShanRankNineArithmetic.sum_map_const
local notation "SV_sum_map_le" => b51Priv% ShanRankNineArithmetic.sum_map_le
local notation "SV_transpose" => b51Priv% ShanRankNineArithmetic.transpose
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
namespace B51SevenFano
def labels := List.range 7
def sets := List.range 128
def pop (x : Nat) := (labels.filter x.testBit).length
def triples := sets.filter fun t => pop t == 3
def joins (x y : Nat) := pop (x &&& y) == 1
def search : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, T => [T]
  | _n+1, [], _ => []
  | n+1, x::L, T => (if T.all (joins x) then search n L (x::T) else []) ++ search (n+1) L T
def exponentPerm (q : List Nat) (e : Nat) :=
  labels.foldl (fun acc i => if e.testBit i then acc ||| (2^(q[i]?.getD 7)) else acc) 0
def standard : List Nat := [7,25,97,42,82,76,52]
def classify (W : List Nat) (q : List Nat) :=
  q.length == 7 && decide q.Nodup && q.all (· < 7) &&
    (W.map (exponentPerm q)).all standard.contains
theorem search_zero (C W : List Nat) : search 0 C W = [W] := by cases C <;> rfl
theorem search_complete {L U : List Nat} (hS : L.Sublist U) (hN : L.Nodup)
    (W : List Nat) (hBefore : ∀ x∈L, ∀ y∈W, joins x y=true)
    (hG : ∀ x∈L,∀ y∈L,x≠y → joins x y=true) :
    ∃ Y∈search L.length U W, Y.Perm (L.reverse ++ W) := by
  induction hS generalizing W with
  | slnil => exact ⟨W,by simp [search],by simp⟩
  | @cons L U a hsub ih =>
    obtain ⟨Y,hY,hP⟩ := ih hN W hBefore hG
    refine ⟨Y,?_,hP⟩
    cases L with
    | nil =>
      rw [List.length_nil,search_zero] at hY
      simpa only [List.length_nil,search_zero] using hY
    | cons x L =>
      rw [List.length_cons,search]
      exact List.mem_append_right _ hY
  | @cons_cons L U a hsub ih =>
    have ht := List.nodup_cons.mp hN
    have hBefore' : ∀ x∈L, ∀ y∈a::W, joins x y=true := by
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hG x (List.mem_cons_of_mem _ hx) y List.mem_cons_self (fun he => ht.1 (he ▸ hx))
      · exact hBefore x (List.mem_cons_of_mem _ hx) y hy
    have hg : ∀ x∈L,∀ y∈L,x≠y → joins x y=true := by
      intro x hx y hy hn
      exact hG x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hn
    obtain ⟨Y,hY,hP⟩ := ih ht.2 (a::W) hBefore' hg
    refine ⟨Y,?_,?_⟩
    · have hh := List.all_eq_true.mpr (hBefore a List.mem_cons_self)
      rw [List.length_cons,search,hh,ite_eq_left rfl]
      exact List.mem_append_left _ hY
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hP
#print axioms search_complete
def rows : List (List Nat × List Nat) := [([97,82,76,52,42,25,7],[0,1,2,3,4,5,6]),([97,84,74,50,44,25,7],[0,1,2,3,4,6,5]),([98,81,76,52,41,26,7],[0,1,2,3,5,4,6]),([98,84,73,49,44,26,7],[0,1,2,3,5,6,4]),([100,81,74,50,41,28,7],[0,1,2,3,6,4,5]),([100,82,73,49,42,28,7],[0,1,2,3,6,5,4]),([97,82,76,56,38,21,11],[0,1,3,2,4,5,6]),([97,88,70,50,44,21,11],[0,1,3,2,4,6,5]),([98,81,76,56,37,22,11],[0,1,3,2,5,4,6]),([98,88,69,49,44,22,11],[0,1,3,2,5,6,4]),([104,81,70,50,37,28,11],[0,1,3,2,6,4,5]),([104,82,69,49,38,28,11],[0,1,3,2,6,5,4]),([97,84,74,56,38,19,13],[0,1,3,4,2,5,6]),([97,88,70,52,42,19,13],[0,1,3,4,2,6,5]),([100,81,74,56,35,22,13],[0,1,3,4,5,2,6]),([100,88,67,49,42,22,13],[0,1,3,4,5,6,2]),([104,81,70,52,35,26,13],[0,1,3,4,6,2,5]),([104,84,67,49,38,26,13],[0,1,3,4,6,5,2]),([98,84,73,56,37,19,14],[0,1,3,5,2,4,6]),([98,88,69,52,41,19,14],[0,1,3,5,2,6,4]),([100,82,73,56,35,21,14],[0,1,3,5,4,2,6]),([100,88,67,50,41,21,14],[0,1,3,5,4,6,2]),([104,82,69,52,35,25,14],[0,1,3,5,6,2,4]),([104,84,67,50,37,25,14],[0,1,3,5,6,4,2]),([112,73,70,42,37,28,19],[0,1,3,6,2,4,5]),([112,74,69,41,38,28,19],[0,1,3,6,2,5,4]),([112,73,70,44,35,26,21],[0,1,3,6,4,2,5]),([112,76,67,41,38,26,21],[0,1,3,6,4,5,2]),([112,74,69,44,35,25,22],[0,1,3,6,5,2,4]),([112,76,67,42,37,25,22],[0,1,3,6,5,4,2])]
theorem all_shapes : rows.map Prod.fst = search 7 triples [] := by decide +kernel
theorem all_shapes_ok : rows.all (fun r => classify r.1 r.2) = true := by decide +kernel
theorem fano_shapes_normalize {L : List Nat} (hSub : L ⊆ triples) (hn : L.Nodup) (hl : L.length=7)
    (hG : ∀ x∈L,∀ y∈L,x≠y → joins x y=true) :
    ∃ P : List Nat, classify L P=true := by
  let C := triples.filter (fun e => L.contains e)
  have hcSub : C.Sublist triples := List.filter_sublist
  have hcMem (a : Nat) : a∈C ↔ a∈L := by
    simp only [C,List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h=>h.2,fun h=>⟨hSub h,h⟩⟩
  have hcN : C.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  have hp : C.Perm L := (List.perm_ext_iff_of_nodup hcN hn).mpr hcMem
  obtain ⟨Z,hZ,hP⟩ := search_complete hcSub hcN [] (by simp) (fun x hx y hy hne => hG x ((hcMem x).mp hx) y ((hcMem y).mp hy) hne)
  rw [hp.length_eq,hl,←all_shapes,List.mem_map] at hZ
  obtain ⟨⟨M,P⟩,hm,rfl⟩ := hZ
  have hmP : M.Perm L := (by simpa only [List.append_nil] using hP : M.Perm C.reverse).trans
    ((List.reverse_perm C).trans hp)
  have hh := List.all_eq_true.mp all_shapes_ok _ hm
  simp only [classify,Bool.and_eq_true,List.all_eq_true,List.mem_map] at hh ⊢
  refine ⟨P,hh.1,?_⟩
  rintro d ⟨e,he,rfl⟩
  exact hh.2 _ ⟨e,hmP.symm.subset he,rfl⟩
#print axioms fano_shapes_normalize
end B51SevenFano
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
private def b51Collect (B : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i::L => (if B i then 2^i else 0) ||| b51Collect B L
private theorem b51Collect_test (B : Nat → Bool) (J : List Nat) (i : Nat) :
    (b51Collect B J).testBit i = (J.contains i && B i) := by
  induction J with
  | nil => simp [b51Collect]
  | cons k J ih =>
    rw [b51Collect,Nat.testBit_or,ih]
    by_cases hki : k=i
    · subst k
      cases B i <;> simp
    · by_cases hb : B k=true
      · simp [hb,hki,Ne.symm hki]
      · simp [hb,Ne.symm hki]
private theorem b51Collect_bound (B : Nat → Bool) (J : List Nat) (h : ∀ a∈J, a<7) :
    b51Collect B J < 128 := by
  induction J with
  | nil => change 0<128; decide
  | cons i J ih =>
    have hi : 2^i<128 := Nat.pow_lt_pow_right (by decide : 1<2) (h i List.mem_cons_self)
    have hr := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    rw [b51Collect]
    apply Nat.or_lt_two_pow (n:=7) _ hr
    split <;> first | exact hi | decide
def sevenMask (K : Hypergraph) (x : Nat) : Nat :=
  b51Collect (fun i => (fanoSupport K)[i]?.any (fun e=>decide (x∈e))) (List.range 7)
theorem sevenMask_bit {K : Hypergraph} {x i : Nat} (h : i<(fanoSupport K).length)
    (hl : (fanoSupport K).length=7) :
    (sevenMask K x).testBit i = decide (x∈(fanoSupport K)[i]) := by
  have hi : i<7 := hl ▸ h
  simp [sevenMask,b51Collect_test,hi,List.getElem?_eq_getElem h]
theorem sevenMask_lt (K : Hypergraph) (x : Nat) : sevenMask K x<128 :=
    b51Collect_bound _ _ (fun _ h=>List.mem_range.mp h)
theorem sevenMask_membership {K : Hypergraph} {x : Nat} (hF : (fanoSupport K).length=7)
    {e : List Nat} (he : e∈fanoSupport K) :
    (sevenMask K x).testBit ((fanoSupport K).idxOf e)=true ↔ x∈e := by
  simp [sevenMask_bit (List.idxOf_lt_length_iff.mpr he) hF,List.getElem_idxOf]
private theorem star_subset_fano {K : Hypergraph} {x : Nat} (hx : x∈triples7 K) : K.star x ⊆ fanoSupport K := by
  intro e he
  obtain ⟨he,hxe⟩ := (SV_star_iff).mp he
  apply mem_fanoSupport.mpr
  refine ⟨he,?_⟩
  intro h
  have hm := mem_triplesOn.mpr ⟨hx,hxe⟩
  simp [h] at hm
theorem sevenMask_is_triple {K : Hypergraph} (hK : K.Valid) (hF : (fanoSupport K).length=7)
    {x : Nat} (hx : x∈triples7 K) :
    sevenMask K x∈B51SevenFano.triples := by
  let U := fanoSupport K
  let V := (List.range 7).filter (sevenMask K x).testBit
  let S := K.star x
  have hs : S ⊆ U := star_subset_fano hx
  have hN : S.Nodup := List.filter_sublist.nodup hK.2.1
  have hNs : (S.map U.idxOf).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hN).imp_of_mem
    intro a b ha hb hne eq
    exact hne ((SV_idxOf_inj_for_mem) (hs ha) (hs hb) eq)
  have hp : V.Perm (S.map U.idxOf) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup List.nodup_range) hNs).mpr
    intro i
    constructor
    · intro hi
      obtain ⟨hr,hb⟩ := List.mem_filter.mp hi
      have hi' : i<U.length := hF.symm ▸ List.mem_range.mp hr
      let e := U[i]
      have he : e∈U := List.getElem_mem hi'
      have hxE := decide_eq_true_eq.mp ((sevenMask_bit hi' hF).symm.trans hb)
      exact List.mem_map.mpr ⟨e,(SV_star_iff).mpr ⟨(mem_fanoSupport.mp he).1,hxE⟩,
          (List.filter_sublist.nodup hK.2.1 : U.Nodup).idxOf_getElem _ hi'⟩
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hF ▸ List.idxOf_lt_length_iff.mpr (hs he)),
        (sevenMask_membership hF (hs he)).mpr ((SV_star_iff).mp he).2⟩
  have h3 := hp.length_eq
  rw [List.length_map,(SV_star_len),(mem_triples7.mp hx).2] at h3
  simp only [B51SevenFano.triples,B51SevenFano.sets,B51SevenFano.pop,
    B51SevenFano.labels,List.mem_filter,List.mem_range,beq_iff_eq]
  exact ⟨sevenMask_lt K x,h3⟩
#print axioms sevenMask_is_triple

theorem sevenMask_pair_join {K : Hypergraph} (hK : K.Valid) (hF : (fanoSupport K).length=7)
    {x y : Nat} (hx : x∈triples7 K) (_hy : y∈triples7 K) (hxy : x≠y)
    (hMeet : ∃ e∈K.edges,x∈e ∧ y∈e) :
    B51SevenFano.joins (sevenMask K x) (sevenMask K y)=true := by
  obtain ⟨e,he,hxe,hye⟩ := hMeet
  let U := fanoSupport K
  have heF : e∈U := star_subset_fano hx ((SV_star_iff).mpr ⟨he,hxe⟩)
  let F := B51SevenFano.labels.filter (sevenMask K x &&& sevenMask K y).testBit
  have hh (i : Nat) : i∈F ↔ i=U.idxOf e := by
    constructor
    · intro hi
      obtain ⟨hr,hb⟩ := List.mem_filter.mp hi
      have hi' : i<U.length := hF.symm ▸ List.mem_range.mp hr
      have he' : U[i]∈U := List.getElem_mem hi'
      rw [Nat.testBit_and,sevenMask_bit hi' hF,sevenMask_bit hi' hF] at hb
      obtain ⟨hx',hy'⟩ := Bool.and_eq_true_iff.mp hb
      have heq : U[i]=e := (SV_common_edge_unique) hK hxy he (mem_fanoSupport.mp he').1
        hxe hye (decide_eq_true_eq.mp hx') (decide_eq_true_eq.mp hy')
      have hIdx : U.idxOf U[i] = i := (List.filter_sublist.nodup hK.2.1 : U.Nodup).idxOf_getElem i hi'
      exact hIdx.symm.trans (congrArg U.idxOf heq)
    · rintro rfl
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (hF ▸ List.idxOf_lt_length_iff.mpr heF),?_⟩
      rw [Nat.testBit_and,(sevenMask_membership hF heF).mpr hxe,(sevenMask_membership hF heF).mpr hye]
      rfl
  have p : F.Perm [U.idxOf e] := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup List.nodup_range) (by simp)).mpr
    intro i
    change i∈F ↔ i∈[U.idxOf e]
    simpa only [List.mem_singleton] using hh i
  exact beq_iff_eq.mpr p.length_eq
theorem sevenMask_injective {K : Hypergraph} (hK : K.Valid) (hF : (fanoSupport K).length=7)
    {x y : Nat} (hx : x∈triples7 K) (hy : y∈triples7 K) (hxy : x≠y)
    (hMeet : ∃ e∈K.edges,x∈e ∧ y∈e) : sevenMask K x≠sevenMask K y := by
  have hj := sevenMask_pair_join hK hF hx hy hxy hMeet
  have hm := sevenMask_is_triple hK hF hx
  intro h
  rw [← h] at hj
  simp [B51SevenFano.joins,Nat.and_self,beq_iff_eq] at hj
  have h3 := beq_iff_eq.mp (List.mem_filter.mp hm).2
  omega
theorem seven_physical_has_standard_labels {K : Hypergraph} (hK : K.Valid)
    (h : PhysicalFanoConfiguration K)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f) :
    ∃ P : List Nat, P.length=7 ∧ P.Nodup ∧ (∀ i∈P, i<7) ∧
      ∀ x∈triples7 K, B51SevenFano.exponentPerm P (sevenMask K x)∈B51SevenFano.standard := by
  let M := (triples7 K).map (sevenMask K)
  have hM : M⊆B51SevenFano.triples := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact sevenMask_is_triple hK h.sevenLabels hx
  have hN : M.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (List.filter_sublist.nodup hK.1)).imp_of_mem
    intro x y hx hy hne
    exact sevenMask_injective hK h.sevenLabels hx hy hne (hMeet x hx y hy)
  have hLen : M.length=7 := by rw [List.length_map,h.sevenTriples]
  have hj : ∀ x∈M,∀ y∈M,x≠y → B51SevenFano.joins x y=true := by
    intro m hm n hn hn'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
    exact sevenMask_pair_join hK h.sevenLabels hx hy (fun he=>hn' (congrArg (sevenMask K) he)) (hMeet x hx y hy)
  obtain ⟨P,hP⟩ := B51SevenFano.fano_shapes_normalize hM hN hLen hj
  simp only [B51SevenFano.classify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,List.mem_map] at hP
  refine ⟨P,hP.1.1.1,hP.1.1.2,hP.1.2,?_⟩
  intro x hx
  exact hP.2 _ ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
#print axioms seven_physical_has_standard_labels

theorem physical_t3_seven_labeled {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h7 : degreeCountOn (clear H Q) (clear H Q).vertices 3=7) :
    let K := clear H Q
    PhysicalFanoConfiguration K ∧
      ∃ P : List Nat, P.length=7 ∧ P.Nodup ∧ (∀ i∈P, i<7) ∧
        ∀ x∈triples7 K, B51SevenFano.exponentPerm P (sevenMask K x)∈B51SevenFano.standard := by
  have h := four_quad_seven_physical_configuration hH ht hm hQ hQ4 h7
  exact ⟨h,seven_physical_has_standard_labels (clear_valid hH Q) h
    (fun _ hx _ hy => residual_10_triples_intersect hH ht hm hQ hQ4 hx hy)⟩
#print axioms physical_t3_seven_labeled
end ShanRankNineArithmetic.B51Geometry
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
namespace B51Seven
structure Row where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr
def alphabet := List.range' 1 7
def diff (x y z : Nat) := x != y && x != z && y != z
def injections : List Row := alphabet.flatMap fun x => alphabet.flatMap fun y =>
  (alphabet.filter (fun z => diff x y z)).map fun z => ⟨x,y,z⟩
def separate (a b : Row) := a.x != b.x && a.y != b.y && a.z != b.z
def good (x y z : Nat) := x != 0 && y != 0 && z != 0 && diff x y z && (x ^^^ y ^^^ z) != 0
def contacts := alphabet.flatMap fun x => [Row.mk x 0 0, Row.mk 0 x 0, Row.mk 0 0 x]
def rain3 (a b c : Row) :=
  good a.x b.y c.z || good a.x c.y b.z || good b.x a.y c.z ||
  good b.x c.y a.z || good c.x a.y b.z || good c.x b.y a.z
def rain4 (a b c d : Row) := rain3 a b c || rain3 a b d || rain3 a c d || rain3 b c d
def extension (a b c : Row) := rain3 a b c ||
  contacts.all fun d => !(separate a d && separate b d && separate c d) || rain4 a b c d
def cell (a b : Row) := injections.all fun c => !(separate a c && separate b c) || extension a b c
theorem cell_sound {a b c d : Row} (hh : cell a b=true) (hc : c∈injections)
    (hac : separate a c=true) (hbc : separate b c=true)
    (hd : d∈contacts) (had : separate a d=true) (hbd : separate b d=true) (hcd : separate c d=true) :
    rain4 a b c d=true := by
  have h := List.all_eq_true.mp hh c hc
  simp only [hac,hbc,Bool.and_self,Bool.not_true,Bool.false_or,extension,Bool.or_eq_true] at h
  rcases h with h|h
  · simp [rain4,h]
  · have hw := List.all_eq_true.mp h d hd
    simpa only [had,hbd,hcd,Bool.and_self,Bool.not_true,Bool.false_or] using hw
def a3 : Row := ⟨1,2,3⟩
def a4 : Row := ⟨1,2,4⟩
theorem p3_214 : cell a3 ⟨2,1,4⟩ = true := by decide +kernel
theorem p3_215 : cell a3 ⟨2,1,5⟩ = true := by decide +kernel
theorem p3_216 : cell a3 ⟨2,1,6⟩ = true := by decide +kernel
theorem p3_217 : cell a3 ⟨2,1,7⟩ = true := by decide +kernel
def table_3_0 : List Row := [⟨2,1,4⟩,⟨2,1,5⟩,⟨2,1,6⟩,⟨2,1,7⟩]
theorem table_3_0_ok : table_3_0.all (cell a3) = true := by simp only [table_3_0, List.all_cons, List.all_nil,p3_214,p3_215,p3_216,p3_217,Bool.and_self]
theorem p3_231 : cell a3 ⟨2,3,1⟩ = true := by decide +kernel
theorem p3_234 : cell a3 ⟨2,3,4⟩ = true := by decide +kernel
theorem p3_235 : cell a3 ⟨2,3,5⟩ = true := by decide +kernel
theorem p3_236 : cell a3 ⟨2,3,6⟩ = true := by decide +kernel
def table_3_4 : List Row := [⟨2,3,1⟩,⟨2,3,4⟩,⟨2,3,5⟩,⟨2,3,6⟩]
theorem table_3_4_ok : table_3_4.all (cell a3) = true := by simp only [table_3_4, List.all_cons, List.all_nil,p3_231,p3_234,p3_235,p3_236,Bool.and_self]
theorem p3_237 : cell a3 ⟨2,3,7⟩ = true := by decide +kernel
theorem p3_241 : cell a3 ⟨2,4,1⟩ = true := by decide +kernel
theorem p3_245 : cell a3 ⟨2,4,5⟩ = true := by decide +kernel
theorem p3_246 : cell a3 ⟨2,4,6⟩ = true := by decide +kernel
def table_3_8 : List Row := [⟨2,3,7⟩,⟨2,4,1⟩,⟨2,4,5⟩,⟨2,4,6⟩]
theorem table_3_8_ok : table_3_8.all (cell a3) = true := by simp only [table_3_8, List.all_cons, List.all_nil,p3_237,p3_241,p3_245,p3_246,Bool.and_self]
theorem p3_247 : cell a3 ⟨2,4,7⟩ = true := by decide +kernel
theorem p3_251 : cell a3 ⟨2,5,1⟩ = true := by decide +kernel
theorem p3_254 : cell a3 ⟨2,5,4⟩ = true := by decide +kernel
theorem p3_256 : cell a3 ⟨2,5,6⟩ = true := by decide +kernel
def table_3_12 : List Row := [⟨2,4,7⟩,⟨2,5,1⟩,⟨2,5,4⟩,⟨2,5,6⟩]
theorem table_3_12_ok : table_3_12.all (cell a3) = true := by simp only [table_3_12, List.all_cons, List.all_nil,p3_247,p3_251,p3_254,p3_256,Bool.and_self]
theorem p3_257 : cell a3 ⟨2,5,7⟩ = true := by decide +kernel
theorem p3_261 : cell a3 ⟨2,6,1⟩ = true := by decide +kernel
theorem p3_264 : cell a3 ⟨2,6,4⟩ = true := by decide +kernel
theorem p3_265 : cell a3 ⟨2,6,5⟩ = true := by decide +kernel
def table_3_16 : List Row := [⟨2,5,7⟩,⟨2,6,1⟩,⟨2,6,4⟩,⟨2,6,5⟩]
theorem table_3_16_ok : table_3_16.all (cell a3) = true := by simp only [table_3_16, List.all_cons, List.all_nil,p3_257,p3_261,p3_264,p3_265,Bool.and_self]
theorem p3_267 : cell a3 ⟨2,6,7⟩ = true := by decide +kernel
theorem p3_271 : cell a3 ⟨2,7,1⟩ = true := by decide +kernel
theorem p3_274 : cell a3 ⟨2,7,4⟩ = true := by decide +kernel
theorem p3_275 : cell a3 ⟨2,7,5⟩ = true := by decide +kernel
def table_3_20 : List Row := [⟨2,6,7⟩,⟨2,7,1⟩,⟨2,7,4⟩,⟨2,7,5⟩]
theorem table_3_20_ok : table_3_20.all (cell a3) = true := by simp only [table_3_20, List.all_cons, List.all_nil,p3_267,p3_271,p3_274,p3_275,Bool.and_self]
theorem p3_276 : cell a3 ⟨2,7,6⟩ = true := by decide +kernel
theorem p3_312 : cell a3 ⟨3,1,2⟩ = true := by decide +kernel
theorem p3_314 : cell a3 ⟨3,1,4⟩ = true := by decide +kernel
theorem p3_315 : cell a3 ⟨3,1,5⟩ = true := by decide +kernel
def table_3_24 : List Row := [⟨2,7,6⟩,⟨3,1,2⟩,⟨3,1,4⟩,⟨3,1,5⟩]
theorem table_3_24_ok : table_3_24.all (cell a3) = true := by simp only [table_3_24, List.all_cons, List.all_nil,p3_276,p3_312,p3_314,p3_315,Bool.and_self]
theorem p3_316 : cell a3 ⟨3,1,6⟩ = true := by decide +kernel
theorem p3_317 : cell a3 ⟨3,1,7⟩ = true := by decide +kernel
theorem p3_341 : cell a3 ⟨3,4,1⟩ = true := by decide +kernel
theorem p3_342 : cell a3 ⟨3,4,2⟩ = true := by decide +kernel
def table_3_28 : List Row := [⟨3,1,6⟩,⟨3,1,7⟩,⟨3,4,1⟩,⟨3,4,2⟩]
theorem table_3_28_ok : table_3_28.all (cell a3) = true := by simp only [table_3_28, List.all_cons, List.all_nil,p3_316,p3_317,p3_341,p3_342,Bool.and_self]
theorem p3_345 : cell a3 ⟨3,4,5⟩ = true := by decide +kernel
theorem p3_346 : cell a3 ⟨3,4,6⟩ = true := by decide +kernel
theorem p3_347 : cell a3 ⟨3,4,7⟩ = true := by decide +kernel
theorem p3_351 : cell a3 ⟨3,5,1⟩ = true := by decide +kernel
def table_3_32 : List Row := [⟨3,4,5⟩,⟨3,4,6⟩,⟨3,4,7⟩,⟨3,5,1⟩]
theorem table_3_32_ok : table_3_32.all (cell a3) = true := by simp only [table_3_32, List.all_cons, List.all_nil,p3_345,p3_346,p3_347,p3_351,Bool.and_self]
theorem p3_352 : cell a3 ⟨3,5,2⟩ = true := by decide +kernel
theorem p3_354 : cell a3 ⟨3,5,4⟩ = true := by decide +kernel
theorem p3_356 : cell a3 ⟨3,5,6⟩ = true := by decide +kernel
theorem p3_357 : cell a3 ⟨3,5,7⟩ = true := by decide +kernel
def table_3_36 : List Row := [⟨3,5,2⟩,⟨3,5,4⟩,⟨3,5,6⟩,⟨3,5,7⟩]
theorem table_3_36_ok : table_3_36.all (cell a3) = true := by simp only [table_3_36, List.all_cons, List.all_nil,p3_352,p3_354,p3_356,p3_357,Bool.and_self]
theorem p3_361 : cell a3 ⟨3,6,1⟩ = true := by decide +kernel
theorem p3_362 : cell a3 ⟨3,6,2⟩ = true := by decide +kernel
theorem p3_364 : cell a3 ⟨3,6,4⟩ = true := by decide +kernel
theorem p3_365 : cell a3 ⟨3,6,5⟩ = true := by decide +kernel
def table_3_40 : List Row := [⟨3,6,1⟩,⟨3,6,2⟩,⟨3,6,4⟩,⟨3,6,5⟩]
theorem table_3_40_ok : table_3_40.all (cell a3) = true := by simp only [table_3_40, List.all_cons, List.all_nil,p3_361,p3_362,p3_364,p3_365,Bool.and_self]
theorem p3_367 : cell a3 ⟨3,6,7⟩ = true := by decide +kernel
theorem p3_371 : cell a3 ⟨3,7,1⟩ = true := by decide +kernel
theorem p3_372 : cell a3 ⟨3,7,2⟩ = true := by decide +kernel
theorem p3_374 : cell a3 ⟨3,7,4⟩ = true := by decide +kernel
def table_3_44 : List Row := [⟨3,6,7⟩,⟨3,7,1⟩,⟨3,7,2⟩,⟨3,7,4⟩]
theorem table_3_44_ok : table_3_44.all (cell a3) = true := by simp only [table_3_44, List.all_cons, List.all_nil,p3_367,p3_371,p3_372,p3_374,Bool.and_self]
theorem p3_375 : cell a3 ⟨3,7,5⟩ = true := by decide +kernel
theorem p3_376 : cell a3 ⟨3,7,6⟩ = true := by decide +kernel
theorem p3_412 : cell a3 ⟨4,1,2⟩ = true := by decide +kernel
theorem p3_415 : cell a3 ⟨4,1,5⟩ = true := by decide +kernel
def table_3_48 : List Row := [⟨3,7,5⟩,⟨3,7,6⟩,⟨4,1,2⟩,⟨4,1,5⟩]
theorem table_3_48_ok : table_3_48.all (cell a3) = true := by simp only [table_3_48, List.all_cons, List.all_nil,p3_375,p3_376,p3_412,p3_415,Bool.and_self]
theorem p3_416 : cell a3 ⟨4,1,6⟩ = true := by decide +kernel
theorem p3_417 : cell a3 ⟨4,1,7⟩ = true := by decide +kernel
theorem p3_431 : cell a3 ⟨4,3,1⟩ = true := by decide +kernel
theorem p3_432 : cell a3 ⟨4,3,2⟩ = true := by decide +kernel
def table_3_52 : List Row := [⟨4,1,6⟩,⟨4,1,7⟩,⟨4,3,1⟩,⟨4,3,2⟩]
theorem table_3_52_ok : table_3_52.all (cell a3) = true := by simp only [table_3_52, List.all_cons, List.all_nil,p3_416,p3_417,p3_431,p3_432,Bool.and_self]
theorem p3_435 : cell a3 ⟨4,3,5⟩ = true := by decide +kernel
theorem p3_436 : cell a3 ⟨4,3,6⟩ = true := by decide +kernel
theorem p3_437 : cell a3 ⟨4,3,7⟩ = true := by decide +kernel
theorem p3_451 : cell a3 ⟨4,5,1⟩ = true := by decide +kernel
def table_3_56 : List Row := [⟨4,3,5⟩,⟨4,3,6⟩,⟨4,3,7⟩,⟨4,5,1⟩]
theorem table_3_56_ok : table_3_56.all (cell a3) = true := by simp only [table_3_56, List.all_cons, List.all_nil,p3_435,p3_436,p3_437,p3_451,Bool.and_self]
theorem p3_452 : cell a3 ⟨4,5,2⟩ = true := by decide +kernel
theorem p3_456 : cell a3 ⟨4,5,6⟩ = true := by decide +kernel
theorem p3_457 : cell a3 ⟨4,5,7⟩ = true := by decide +kernel
theorem p3_461 : cell a3 ⟨4,6,1⟩ = true := by decide +kernel
def table_3_60 : List Row := [⟨4,5,2⟩,⟨4,5,6⟩,⟨4,5,7⟩,⟨4,6,1⟩]
theorem table_3_60_ok : table_3_60.all (cell a3) = true := by simp only [table_3_60, List.all_cons, List.all_nil,p3_452,p3_456,p3_457,p3_461,Bool.and_self]
theorem p3_462 : cell a3 ⟨4,6,2⟩ = true := by decide +kernel
theorem p3_465 : cell a3 ⟨4,6,5⟩ = true := by decide +kernel
theorem p3_467 : cell a3 ⟨4,6,7⟩ = true := by decide +kernel
theorem p3_471 : cell a3 ⟨4,7,1⟩ = true := by decide +kernel
def table_3_64 : List Row := [⟨4,6,2⟩,⟨4,6,5⟩,⟨4,6,7⟩,⟨4,7,1⟩]
theorem table_3_64_ok : table_3_64.all (cell a3) = true := by simp only [table_3_64, List.all_cons, List.all_nil,p3_462,p3_465,p3_467,p3_471,Bool.and_self]
theorem p3_472 : cell a3 ⟨4,7,2⟩ = true := by decide +kernel
theorem p3_475 : cell a3 ⟨4,7,5⟩ = true := by decide +kernel
theorem p3_476 : cell a3 ⟨4,7,6⟩ = true := by decide +kernel
theorem p3_512 : cell a3 ⟨5,1,2⟩ = true := by decide +kernel
def table_3_68 : List Row := [⟨4,7,2⟩,⟨4,7,5⟩,⟨4,7,6⟩,⟨5,1,2⟩]
theorem table_3_68_ok : table_3_68.all (cell a3) = true := by simp only [table_3_68, List.all_cons, List.all_nil,p3_472,p3_475,p3_476,p3_512,Bool.and_self]
theorem p3_514 : cell a3 ⟨5,1,4⟩ = true := by decide +kernel
theorem p3_516 : cell a3 ⟨5,1,6⟩ = true := by decide +kernel
theorem p3_517 : cell a3 ⟨5,1,7⟩ = true := by decide +kernel
theorem p3_531 : cell a3 ⟨5,3,1⟩ = true := by decide +kernel
def table_3_72 : List Row := [⟨5,1,4⟩,⟨5,1,6⟩,⟨5,1,7⟩,⟨5,3,1⟩]
theorem table_3_72_ok : table_3_72.all (cell a3) = true := by simp only [table_3_72, List.all_cons, List.all_nil,p3_514,p3_516,p3_517,p3_531,Bool.and_self]
theorem p3_532 : cell a3 ⟨5,3,2⟩ = true := by decide +kernel
theorem p3_534 : cell a3 ⟨5,3,4⟩ = true := by decide +kernel
theorem p3_536 : cell a3 ⟨5,3,6⟩ = true := by decide +kernel
theorem p3_537 : cell a3 ⟨5,3,7⟩ = true := by decide +kernel
def table_3_76 : List Row := [⟨5,3,2⟩,⟨5,3,4⟩,⟨5,3,6⟩,⟨5,3,7⟩]
theorem table_3_76_ok : table_3_76.all (cell a3) = true := by simp only [table_3_76, List.all_cons, List.all_nil,p3_532,p3_534,p3_536,p3_537,Bool.and_self]
theorem p3_541 : cell a3 ⟨5,4,1⟩ = true := by decide +kernel
theorem p3_542 : cell a3 ⟨5,4,2⟩ = true := by decide +kernel
theorem p3_546 : cell a3 ⟨5,4,6⟩ = true := by decide +kernel
theorem p3_547 : cell a3 ⟨5,4,7⟩ = true := by decide +kernel
def table_3_80 : List Row := [⟨5,4,1⟩,⟨5,4,2⟩,⟨5,4,6⟩,⟨5,4,7⟩]
theorem table_3_80_ok : table_3_80.all (cell a3) = true := by simp only [table_3_80, List.all_cons, List.all_nil,p3_541,p3_542,p3_546,p3_547,Bool.and_self]
theorem p3_561 : cell a3 ⟨5,6,1⟩ = true := by decide +kernel
theorem p3_562 : cell a3 ⟨5,6,2⟩ = true := by decide +kernel
theorem p3_564 : cell a3 ⟨5,6,4⟩ = true := by decide +kernel
theorem p3_567 : cell a3 ⟨5,6,7⟩ = true := by decide +kernel
def table_3_84 : List Row := [⟨5,6,1⟩,⟨5,6,2⟩,⟨5,6,4⟩,⟨5,6,7⟩]
theorem table_3_84_ok : table_3_84.all (cell a3) = true := by simp only [table_3_84, List.all_cons, List.all_nil,p3_561,p3_562,p3_564,p3_567,Bool.and_self]
theorem p3_571 : cell a3 ⟨5,7,1⟩ = true := by decide +kernel
theorem p3_572 : cell a3 ⟨5,7,2⟩ = true := by decide +kernel
theorem p3_574 : cell a3 ⟨5,7,4⟩ = true := by decide +kernel
theorem p3_576 : cell a3 ⟨5,7,6⟩ = true := by decide +kernel
def table_3_88 : List Row := [⟨5,7,1⟩,⟨5,7,2⟩,⟨5,7,4⟩,⟨5,7,6⟩]
theorem table_3_88_ok : table_3_88.all (cell a3) = true := by simp only [table_3_88, List.all_cons, List.all_nil,p3_571,p3_572,p3_574,p3_576,Bool.and_self]
theorem p3_612 : cell a3 ⟨6,1,2⟩ = true := by decide +kernel
theorem p3_614 : cell a3 ⟨6,1,4⟩ = true := by decide +kernel
theorem p3_615 : cell a3 ⟨6,1,5⟩ = true := by decide +kernel
theorem p3_617 : cell a3 ⟨6,1,7⟩ = true := by decide +kernel
def table_3_92 : List Row := [⟨6,1,2⟩,⟨6,1,4⟩,⟨6,1,5⟩,⟨6,1,7⟩]
theorem table_3_92_ok : table_3_92.all (cell a3) = true := by simp only [table_3_92, List.all_cons, List.all_nil,p3_612,p3_614,p3_615,p3_617,Bool.and_self]
theorem p3_631 : cell a3 ⟨6,3,1⟩ = true := by decide +kernel
theorem p3_632 : cell a3 ⟨6,3,2⟩ = true := by decide +kernel
theorem p3_634 : cell a3 ⟨6,3,4⟩ = true := by decide +kernel
theorem p3_635 : cell a3 ⟨6,3,5⟩ = true := by decide +kernel
def table_3_96 : List Row := [⟨6,3,1⟩,⟨6,3,2⟩,⟨6,3,4⟩,⟨6,3,5⟩]
theorem table_3_96_ok : table_3_96.all (cell a3) = true := by simp only [table_3_96, List.all_cons, List.all_nil,p3_631,p3_632,p3_634,p3_635,Bool.and_self]
theorem p3_637 : cell a3 ⟨6,3,7⟩ = true := by decide +kernel
theorem p3_641 : cell a3 ⟨6,4,1⟩ = true := by decide +kernel
theorem p3_642 : cell a3 ⟨6,4,2⟩ = true := by decide +kernel
theorem p3_645 : cell a3 ⟨6,4,5⟩ = true := by decide +kernel
def table_3_100 : List Row := [⟨6,3,7⟩,⟨6,4,1⟩,⟨6,4,2⟩,⟨6,4,5⟩]
theorem table_3_100_ok : table_3_100.all (cell a3) = true := by simp only [table_3_100, List.all_cons, List.all_nil,p3_637,p3_641,p3_642,p3_645,Bool.and_self]
theorem p3_647 : cell a3 ⟨6,4,7⟩ = true := by decide +kernel
theorem p3_651 : cell a3 ⟨6,5,1⟩ = true := by decide +kernel
theorem p3_652 : cell a3 ⟨6,5,2⟩ = true := by decide +kernel
theorem p3_654 : cell a3 ⟨6,5,4⟩ = true := by decide +kernel
def table_3_104 : List Row := [⟨6,4,7⟩,⟨6,5,1⟩,⟨6,5,2⟩,⟨6,5,4⟩]
theorem table_3_104_ok : table_3_104.all (cell a3) = true := by simp only [table_3_104, List.all_cons, List.all_nil,p3_647,p3_651,p3_652,p3_654,Bool.and_self]
theorem p3_657 : cell a3 ⟨6,5,7⟩ = true := by decide +kernel
theorem p3_671 : cell a3 ⟨6,7,1⟩ = true := by decide +kernel
theorem p3_672 : cell a3 ⟨6,7,2⟩ = true := by decide +kernel
theorem p3_674 : cell a3 ⟨6,7,4⟩ = true := by decide +kernel
def table_3_108 : List Row := [⟨6,5,7⟩,⟨6,7,1⟩,⟨6,7,2⟩,⟨6,7,4⟩]
theorem table_3_108_ok : table_3_108.all (cell a3) = true := by simp only [table_3_108, List.all_cons, List.all_nil,p3_657,p3_671,p3_672,p3_674,Bool.and_self]
theorem p3_675 : cell a3 ⟨6,7,5⟩ = true := by decide +kernel
theorem p3_712 : cell a3 ⟨7,1,2⟩ = true := by decide +kernel
theorem p3_714 : cell a3 ⟨7,1,4⟩ = true := by decide +kernel
theorem p3_715 : cell a3 ⟨7,1,5⟩ = true := by decide +kernel
def table_3_112 : List Row := [⟨6,7,5⟩,⟨7,1,2⟩,⟨7,1,4⟩,⟨7,1,5⟩]
theorem table_3_112_ok : table_3_112.all (cell a3) = true := by simp only [table_3_112, List.all_cons, List.all_nil,p3_675,p3_712,p3_714,p3_715,Bool.and_self]
theorem p3_716 : cell a3 ⟨7,1,6⟩ = true := by decide +kernel
theorem p3_731 : cell a3 ⟨7,3,1⟩ = true := by decide +kernel
theorem p3_732 : cell a3 ⟨7,3,2⟩ = true := by decide +kernel
theorem p3_734 : cell a3 ⟨7,3,4⟩ = true := by decide +kernel
def table_3_116 : List Row := [⟨7,1,6⟩,⟨7,3,1⟩,⟨7,3,2⟩,⟨7,3,4⟩]
theorem table_3_116_ok : table_3_116.all (cell a3) = true := by simp only [table_3_116, List.all_cons, List.all_nil,p3_716,p3_731,p3_732,p3_734,Bool.and_self]
theorem p3_735 : cell a3 ⟨7,3,5⟩ = true := by decide +kernel
theorem p3_736 : cell a3 ⟨7,3,6⟩ = true := by decide +kernel
theorem p3_741 : cell a3 ⟨7,4,1⟩ = true := by decide +kernel
theorem p3_742 : cell a3 ⟨7,4,2⟩ = true := by decide +kernel
def table_3_120 : List Row := [⟨7,3,5⟩,⟨7,3,6⟩,⟨7,4,1⟩,⟨7,4,2⟩]
theorem table_3_120_ok : table_3_120.all (cell a3) = true := by simp only [table_3_120, List.all_cons, List.all_nil,p3_735,p3_736,p3_741,p3_742,Bool.and_self]
theorem p3_745 : cell a3 ⟨7,4,5⟩ = true := by decide +kernel
theorem p3_746 : cell a3 ⟨7,4,6⟩ = true := by decide +kernel
theorem p3_751 : cell a3 ⟨7,5,1⟩ = true := by decide +kernel
theorem p3_752 : cell a3 ⟨7,5,2⟩ = true := by decide +kernel
def table_3_124 : List Row := [⟨7,4,5⟩,⟨7,4,6⟩,⟨7,5,1⟩,⟨7,5,2⟩]
theorem table_3_124_ok : table_3_124.all (cell a3) = true := by simp only [table_3_124, List.all_cons, List.all_nil,p3_745,p3_746,p3_751,p3_752,Bool.and_self]
theorem p3_754 : cell a3 ⟨7,5,4⟩ = true := by decide +kernel
theorem p3_756 : cell a3 ⟨7,5,6⟩ = true := by decide +kernel
theorem p3_761 : cell a3 ⟨7,6,1⟩ = true := by decide +kernel
theorem p3_762 : cell a3 ⟨7,6,2⟩ = true := by decide +kernel
def table_3_128 : List Row := [⟨7,5,4⟩,⟨7,5,6⟩,⟨7,6,1⟩,⟨7,6,2⟩]
theorem table_3_128_ok : table_3_128.all (cell a3) = true := by simp only [table_3_128, List.all_cons, List.all_nil,p3_754,p3_756,p3_761,p3_762,Bool.and_self]
theorem p3_764 : cell a3 ⟨7,6,4⟩ = true := by decide +kernel
theorem p3_765 : cell a3 ⟨7,6,5⟩ = true := by decide +kernel
def table_3_132 : List Row := [⟨7,6,4⟩,⟨7,6,5⟩]
theorem table_3_132_ok : table_3_132.all (cell a3) = true := by simp only [table_3_132, List.all_cons, List.all_nil,p3_764,p3_765,Bool.and_self]
def table3 := table_3_0 ++ table_3_4 ++ table_3_8 ++ table_3_12 ++ table_3_16 ++ table_3_20 ++ table_3_24 ++ table_3_28 ++ table_3_32 ++ table_3_36 ++ table_3_40 ++ table_3_44 ++ table_3_48 ++ table_3_52 ++ table_3_56 ++ table_3_60 ++ table_3_64 ++ table_3_68 ++ table_3_72 ++ table_3_76 ++ table_3_80 ++ table_3_84 ++ table_3_88 ++ table_3_92 ++ table_3_96 ++ table_3_100 ++ table_3_104 ++ table_3_108 ++ table_3_112 ++ table_3_116 ++ table_3_120 ++ table_3_124 ++ table_3_128 ++ table_3_132
theorem covered3 : table3 = injections.filter (separate a3) := by decide +kernel
theorem table3_ok : table3.all (cell a3) = true := by simp only [table3,List.all_append,table_3_0_ok,table_3_4_ok,table_3_8_ok,table_3_12_ok,table_3_16_ok,table_3_20_ok,table_3_24_ok,table_3_28_ok,table_3_32_ok,table_3_36_ok,table_3_40_ok,table_3_44_ok,table_3_48_ok,table_3_52_ok,table_3_56_ok,table_3_60_ok,table_3_64_ok,table_3_68_ok,table_3_72_ok,table_3_76_ok,table_3_80_ok,table_3_84_ok,table_3_88_ok,table_3_92_ok,table_3_96_ok,table_3_100_ok,table_3_104_ok,table_3_108_ok,table_3_112_ok,table_3_116_ok,table_3_120_ok,table_3_124_ok,table_3_128_ok,table_3_132_ok,Bool.and_self]
theorem normalized3 (b : Row) (hb : b ∈ injections) (hs : separate a3 b = true) : cell a3 b=true :=
  List.all_eq_true.mp table3_ok b (covered3 ▸ List.mem_filter.mpr ⟨hb,hs⟩)
#print axioms normalized3
theorem p4_213 : cell a4 ⟨2,1,3⟩ = true := by decide +kernel
theorem p4_215 : cell a4 ⟨2,1,5⟩ = true := by decide +kernel
theorem p4_216 : cell a4 ⟨2,1,6⟩ = true := by decide +kernel
theorem p4_217 : cell a4 ⟨2,1,7⟩ = true := by decide +kernel
def table_4_0 : List Row := [⟨2,1,3⟩,⟨2,1,5⟩,⟨2,1,6⟩,⟨2,1,7⟩]
theorem table_4_0_ok : table_4_0.all (cell a4) = true := by simp only [table_4_0, List.all_cons, List.all_nil,p4_213,p4_215,p4_216,p4_217,Bool.and_self]
theorem p4_231 : cell a4 ⟨2,3,1⟩ = true := by decide +kernel
theorem p4_235 : cell a4 ⟨2,3,5⟩ = true := by decide +kernel
theorem p4_236 : cell a4 ⟨2,3,6⟩ = true := by decide +kernel
theorem p4_237 : cell a4 ⟨2,3,7⟩ = true := by decide +kernel
def table_4_4 : List Row := [⟨2,3,1⟩,⟨2,3,5⟩,⟨2,3,6⟩,⟨2,3,7⟩]
theorem table_4_4_ok : table_4_4.all (cell a4) = true := by simp only [table_4_4, List.all_cons, List.all_nil,p4_231,p4_235,p4_236,p4_237,Bool.and_self]
theorem p4_241 : cell a4 ⟨2,4,1⟩ = true := by decide +kernel
theorem p4_243 : cell a4 ⟨2,4,3⟩ = true := by decide +kernel
theorem p4_245 : cell a4 ⟨2,4,5⟩ = true := by decide +kernel
theorem p4_246 : cell a4 ⟨2,4,6⟩ = true := by decide +kernel
def table_4_8 : List Row := [⟨2,4,1⟩,⟨2,4,3⟩,⟨2,4,5⟩,⟨2,4,6⟩]
theorem table_4_8_ok : table_4_8.all (cell a4) = true := by simp only [table_4_8, List.all_cons, List.all_nil,p4_241,p4_243,p4_245,p4_246,Bool.and_self]
theorem p4_247 : cell a4 ⟨2,4,7⟩ = true := by decide +kernel
theorem p4_251 : cell a4 ⟨2,5,1⟩ = true := by decide +kernel
theorem p4_253 : cell a4 ⟨2,5,3⟩ = true := by decide +kernel
theorem p4_256 : cell a4 ⟨2,5,6⟩ = true := by decide +kernel
def table_4_12 : List Row := [⟨2,4,7⟩,⟨2,5,1⟩,⟨2,5,3⟩,⟨2,5,6⟩]
theorem table_4_12_ok : table_4_12.all (cell a4) = true := by simp only [table_4_12, List.all_cons, List.all_nil,p4_247,p4_251,p4_253,p4_256,Bool.and_self]
theorem p4_257 : cell a4 ⟨2,5,7⟩ = true := by decide +kernel
theorem p4_261 : cell a4 ⟨2,6,1⟩ = true := by decide +kernel
theorem p4_263 : cell a4 ⟨2,6,3⟩ = true := by decide +kernel
theorem p4_265 : cell a4 ⟨2,6,5⟩ = true := by decide +kernel
def table_4_16 : List Row := [⟨2,5,7⟩,⟨2,6,1⟩,⟨2,6,3⟩,⟨2,6,5⟩]
theorem table_4_16_ok : table_4_16.all (cell a4) = true := by simp only [table_4_16, List.all_cons, List.all_nil,p4_257,p4_261,p4_263,p4_265,Bool.and_self]
theorem p4_267 : cell a4 ⟨2,6,7⟩ = true := by decide +kernel
theorem p4_271 : cell a4 ⟨2,7,1⟩ = true := by decide +kernel
theorem p4_273 : cell a4 ⟨2,7,3⟩ = true := by decide +kernel
theorem p4_275 : cell a4 ⟨2,7,5⟩ = true := by decide +kernel
def table_4_20 : List Row := [⟨2,6,7⟩,⟨2,7,1⟩,⟨2,7,3⟩,⟨2,7,5⟩]
theorem table_4_20_ok : table_4_20.all (cell a4) = true := by simp only [table_4_20, List.all_cons, List.all_nil,p4_267,p4_271,p4_273,p4_275,Bool.and_self]
theorem p4_276 : cell a4 ⟨2,7,6⟩ = true := by decide +kernel
theorem p4_312 : cell a4 ⟨3,1,2⟩ = true := by decide +kernel
theorem p4_315 : cell a4 ⟨3,1,5⟩ = true := by decide +kernel
theorem p4_316 : cell a4 ⟨3,1,6⟩ = true := by decide +kernel
def table_4_24 : List Row := [⟨2,7,6⟩,⟨3,1,2⟩,⟨3,1,5⟩,⟨3,1,6⟩]
theorem table_4_24_ok : table_4_24.all (cell a4) = true := by simp only [table_4_24, List.all_cons, List.all_nil,p4_276,p4_312,p4_315,p4_316,Bool.and_self]
theorem p4_317 : cell a4 ⟨3,1,7⟩ = true := by decide +kernel
theorem p4_341 : cell a4 ⟨3,4,1⟩ = true := by decide +kernel
theorem p4_342 : cell a4 ⟨3,4,2⟩ = true := by decide +kernel
theorem p4_345 : cell a4 ⟨3,4,5⟩ = true := by decide +kernel
def table_4_28 : List Row := [⟨3,1,7⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,4,5⟩]
theorem table_4_28_ok : table_4_28.all (cell a4) = true := by simp only [table_4_28, List.all_cons, List.all_nil,p4_317,p4_341,p4_342,p4_345,Bool.and_self]
theorem p4_346 : cell a4 ⟨3,4,6⟩ = true := by decide +kernel
theorem p4_347 : cell a4 ⟨3,4,7⟩ = true := by decide +kernel
theorem p4_351 : cell a4 ⟨3,5,1⟩ = true := by decide +kernel
theorem p4_352 : cell a4 ⟨3,5,2⟩ = true := by decide +kernel
def table_4_32 : List Row := [⟨3,4,6⟩,⟨3,4,7⟩,⟨3,5,1⟩,⟨3,5,2⟩]
theorem table_4_32_ok : table_4_32.all (cell a4) = true := by simp only [table_4_32, List.all_cons, List.all_nil,p4_346,p4_347,p4_351,p4_352,Bool.and_self]
theorem p4_356 : cell a4 ⟨3,5,6⟩ = true := by decide +kernel
theorem p4_357 : cell a4 ⟨3,5,7⟩ = true := by decide +kernel
theorem p4_361 : cell a4 ⟨3,6,1⟩ = true := by decide +kernel
theorem p4_362 : cell a4 ⟨3,6,2⟩ = true := by decide +kernel
def table_4_36 : List Row := [⟨3,5,6⟩,⟨3,5,7⟩,⟨3,6,1⟩,⟨3,6,2⟩]
theorem table_4_36_ok : table_4_36.all (cell a4) = true := by simp only [table_4_36, List.all_cons, List.all_nil,p4_356,p4_357,p4_361,p4_362,Bool.and_self]
theorem p4_365 : cell a4 ⟨3,6,5⟩ = true := by decide +kernel
theorem p4_367 : cell a4 ⟨3,6,7⟩ = true := by decide +kernel
theorem p4_371 : cell a4 ⟨3,7,1⟩ = true := by decide +kernel
theorem p4_372 : cell a4 ⟨3,7,2⟩ = true := by decide +kernel
def table_4_40 : List Row := [⟨3,6,5⟩,⟨3,6,7⟩,⟨3,7,1⟩,⟨3,7,2⟩]
theorem table_4_40_ok : table_4_40.all (cell a4) = true := by simp only [table_4_40, List.all_cons, List.all_nil,p4_365,p4_367,p4_371,p4_372,Bool.and_self]
theorem p4_375 : cell a4 ⟨3,7,5⟩ = true := by decide +kernel
theorem p4_376 : cell a4 ⟨3,7,6⟩ = true := by decide +kernel
theorem p4_412 : cell a4 ⟨4,1,2⟩ = true := by decide +kernel
theorem p4_413 : cell a4 ⟨4,1,3⟩ = true := by decide +kernel
def table_4_44 : List Row := [⟨3,7,5⟩,⟨3,7,6⟩,⟨4,1,2⟩,⟨4,1,3⟩]
theorem table_4_44_ok : table_4_44.all (cell a4) = true := by simp only [table_4_44, List.all_cons, List.all_nil,p4_375,p4_376,p4_412,p4_413,Bool.and_self]
theorem p4_415 : cell a4 ⟨4,1,5⟩ = true := by decide +kernel
theorem p4_416 : cell a4 ⟨4,1,6⟩ = true := by decide +kernel
theorem p4_417 : cell a4 ⟨4,1,7⟩ = true := by decide +kernel
theorem p4_431 : cell a4 ⟨4,3,1⟩ = true := by decide +kernel
def table_4_48 : List Row := [⟨4,1,5⟩,⟨4,1,6⟩,⟨4,1,7⟩,⟨4,3,1⟩]
theorem table_4_48_ok : table_4_48.all (cell a4) = true := by simp only [table_4_48, List.all_cons, List.all_nil,p4_415,p4_416,p4_417,p4_431,Bool.and_self]
theorem p4_432 : cell a4 ⟨4,3,2⟩ = true := by decide +kernel
theorem p4_435 : cell a4 ⟨4,3,5⟩ = true := by decide +kernel
theorem p4_436 : cell a4 ⟨4,3,6⟩ = true := by decide +kernel
theorem p4_437 : cell a4 ⟨4,3,7⟩ = true := by decide +kernel
def table_4_52 : List Row := [⟨4,3,2⟩,⟨4,3,5⟩,⟨4,3,6⟩,⟨4,3,7⟩]
theorem table_4_52_ok : table_4_52.all (cell a4) = true := by simp only [table_4_52, List.all_cons, List.all_nil,p4_432,p4_435,p4_436,p4_437,Bool.and_self]
theorem p4_451 : cell a4 ⟨4,5,1⟩ = true := by decide +kernel
theorem p4_452 : cell a4 ⟨4,5,2⟩ = true := by decide +kernel
theorem p4_453 : cell a4 ⟨4,5,3⟩ = true := by decide +kernel
theorem p4_456 : cell a4 ⟨4,5,6⟩ = true := by decide +kernel
def table_4_56 : List Row := [⟨4,5,1⟩,⟨4,5,2⟩,⟨4,5,3⟩,⟨4,5,6⟩]
theorem table_4_56_ok : table_4_56.all (cell a4) = true := by simp only [table_4_56, List.all_cons, List.all_nil,p4_451,p4_452,p4_453,p4_456,Bool.and_self]
theorem p4_457 : cell a4 ⟨4,5,7⟩ = true := by decide +kernel
theorem p4_461 : cell a4 ⟨4,6,1⟩ = true := by decide +kernel
theorem p4_462 : cell a4 ⟨4,6,2⟩ = true := by decide +kernel
theorem p4_463 : cell a4 ⟨4,6,3⟩ = true := by decide +kernel
def table_4_60 : List Row := [⟨4,5,7⟩,⟨4,6,1⟩,⟨4,6,2⟩,⟨4,6,3⟩]
theorem table_4_60_ok : table_4_60.all (cell a4) = true := by simp only [table_4_60, List.all_cons, List.all_nil,p4_457,p4_461,p4_462,p4_463,Bool.and_self]
theorem p4_465 : cell a4 ⟨4,6,5⟩ = true := by decide +kernel
theorem p4_467 : cell a4 ⟨4,6,7⟩ = true := by decide +kernel
theorem p4_471 : cell a4 ⟨4,7,1⟩ = true := by decide +kernel
theorem p4_472 : cell a4 ⟨4,7,2⟩ = true := by decide +kernel
def table_4_64 : List Row := [⟨4,6,5⟩,⟨4,6,7⟩,⟨4,7,1⟩,⟨4,7,2⟩]
theorem table_4_64_ok : table_4_64.all (cell a4) = true := by simp only [table_4_64, List.all_cons, List.all_nil,p4_465,p4_467,p4_471,p4_472,Bool.and_self]
theorem p4_473 : cell a4 ⟨4,7,3⟩ = true := by decide +kernel
theorem p4_475 : cell a4 ⟨4,7,5⟩ = true := by decide +kernel
theorem p4_476 : cell a4 ⟨4,7,6⟩ = true := by decide +kernel
theorem p4_512 : cell a4 ⟨5,1,2⟩ = true := by decide +kernel
def table_4_68 : List Row := [⟨4,7,3⟩,⟨4,7,5⟩,⟨4,7,6⟩,⟨5,1,2⟩]
theorem table_4_68_ok : table_4_68.all (cell a4) = true := by simp only [table_4_68, List.all_cons, List.all_nil,p4_473,p4_475,p4_476,p4_512,Bool.and_self]
theorem p4_513 : cell a4 ⟨5,1,3⟩ = true := by decide +kernel
theorem p4_516 : cell a4 ⟨5,1,6⟩ = true := by decide +kernel
theorem p4_517 : cell a4 ⟨5,1,7⟩ = true := by decide +kernel
theorem p4_531 : cell a4 ⟨5,3,1⟩ = true := by decide +kernel
def table_4_72 : List Row := [⟨5,1,3⟩,⟨5,1,6⟩,⟨5,1,7⟩,⟨5,3,1⟩]
theorem table_4_72_ok : table_4_72.all (cell a4) = true := by simp only [table_4_72, List.all_cons, List.all_nil,p4_513,p4_516,p4_517,p4_531,Bool.and_self]
theorem p4_532 : cell a4 ⟨5,3,2⟩ = true := by decide +kernel
theorem p4_536 : cell a4 ⟨5,3,6⟩ = true := by decide +kernel
theorem p4_537 : cell a4 ⟨5,3,7⟩ = true := by decide +kernel
theorem p4_541 : cell a4 ⟨5,4,1⟩ = true := by decide +kernel
def table_4_76 : List Row := [⟨5,3,2⟩,⟨5,3,6⟩,⟨5,3,7⟩,⟨5,4,1⟩]
theorem table_4_76_ok : table_4_76.all (cell a4) = true := by simp only [table_4_76, List.all_cons, List.all_nil,p4_532,p4_536,p4_537,p4_541,Bool.and_self]
theorem p4_542 : cell a4 ⟨5,4,2⟩ = true := by decide +kernel
theorem p4_543 : cell a4 ⟨5,4,3⟩ = true := by decide +kernel
theorem p4_546 : cell a4 ⟨5,4,6⟩ = true := by decide +kernel
theorem p4_547 : cell a4 ⟨5,4,7⟩ = true := by decide +kernel
def table_4_80 : List Row := [⟨5,4,2⟩,⟨5,4,3⟩,⟨5,4,6⟩,⟨5,4,7⟩]
theorem table_4_80_ok : table_4_80.all (cell a4) = true := by simp only [table_4_80, List.all_cons, List.all_nil,p4_542,p4_543,p4_546,p4_547,Bool.and_self]
theorem p4_561 : cell a4 ⟨5,6,1⟩ = true := by decide +kernel
theorem p4_562 : cell a4 ⟨5,6,2⟩ = true := by decide +kernel
theorem p4_563 : cell a4 ⟨5,6,3⟩ = true := by decide +kernel
theorem p4_567 : cell a4 ⟨5,6,7⟩ = true := by decide +kernel
def table_4_84 : List Row := [⟨5,6,1⟩,⟨5,6,2⟩,⟨5,6,3⟩,⟨5,6,7⟩]
theorem table_4_84_ok : table_4_84.all (cell a4) = true := by simp only [table_4_84, List.all_cons, List.all_nil,p4_561,p4_562,p4_563,p4_567,Bool.and_self]
theorem p4_571 : cell a4 ⟨5,7,1⟩ = true := by decide +kernel
theorem p4_572 : cell a4 ⟨5,7,2⟩ = true := by decide +kernel
theorem p4_573 : cell a4 ⟨5,7,3⟩ = true := by decide +kernel
theorem p4_576 : cell a4 ⟨5,7,6⟩ = true := by decide +kernel
def table_4_88 : List Row := [⟨5,7,1⟩,⟨5,7,2⟩,⟨5,7,3⟩,⟨5,7,6⟩]
theorem table_4_88_ok : table_4_88.all (cell a4) = true := by simp only [table_4_88, List.all_cons, List.all_nil,p4_571,p4_572,p4_573,p4_576,Bool.and_self]
theorem p4_612 : cell a4 ⟨6,1,2⟩ = true := by decide +kernel
theorem p4_613 : cell a4 ⟨6,1,3⟩ = true := by decide +kernel
theorem p4_615 : cell a4 ⟨6,1,5⟩ = true := by decide +kernel
theorem p4_617 : cell a4 ⟨6,1,7⟩ = true := by decide +kernel
def table_4_92 : List Row := [⟨6,1,2⟩,⟨6,1,3⟩,⟨6,1,5⟩,⟨6,1,7⟩]
theorem table_4_92_ok : table_4_92.all (cell a4) = true := by simp only [table_4_92, List.all_cons, List.all_nil,p4_612,p4_613,p4_615,p4_617,Bool.and_self]
theorem p4_631 : cell a4 ⟨6,3,1⟩ = true := by decide +kernel
theorem p4_632 : cell a4 ⟨6,3,2⟩ = true := by decide +kernel
theorem p4_635 : cell a4 ⟨6,3,5⟩ = true := by decide +kernel
theorem p4_637 : cell a4 ⟨6,3,7⟩ = true := by decide +kernel
def table_4_96 : List Row := [⟨6,3,1⟩,⟨6,3,2⟩,⟨6,3,5⟩,⟨6,3,7⟩]
theorem table_4_96_ok : table_4_96.all (cell a4) = true := by simp only [table_4_96, List.all_cons, List.all_nil,p4_631,p4_632,p4_635,p4_637,Bool.and_self]
theorem p4_641 : cell a4 ⟨6,4,1⟩ = true := by decide +kernel
theorem p4_642 : cell a4 ⟨6,4,2⟩ = true := by decide +kernel
theorem p4_643 : cell a4 ⟨6,4,3⟩ = true := by decide +kernel
theorem p4_645 : cell a4 ⟨6,4,5⟩ = true := by decide +kernel
def table_4_100 : List Row := [⟨6,4,1⟩,⟨6,4,2⟩,⟨6,4,3⟩,⟨6,4,5⟩]
theorem table_4_100_ok : table_4_100.all (cell a4) = true := by simp only [table_4_100, List.all_cons, List.all_nil,p4_641,p4_642,p4_643,p4_645,Bool.and_self]
theorem p4_647 : cell a4 ⟨6,4,7⟩ = true := by decide +kernel
theorem p4_651 : cell a4 ⟨6,5,1⟩ = true := by decide +kernel
theorem p4_652 : cell a4 ⟨6,5,2⟩ = true := by decide +kernel
theorem p4_653 : cell a4 ⟨6,5,3⟩ = true := by decide +kernel
def table_4_104 : List Row := [⟨6,4,7⟩,⟨6,5,1⟩,⟨6,5,2⟩,⟨6,5,3⟩]
theorem table_4_104_ok : table_4_104.all (cell a4) = true := by simp only [table_4_104, List.all_cons, List.all_nil,p4_647,p4_651,p4_652,p4_653,Bool.and_self]
theorem p4_657 : cell a4 ⟨6,5,7⟩ = true := by decide +kernel
theorem p4_671 : cell a4 ⟨6,7,1⟩ = true := by decide +kernel
theorem p4_672 : cell a4 ⟨6,7,2⟩ = true := by decide +kernel
theorem p4_673 : cell a4 ⟨6,7,3⟩ = true := by decide +kernel
def table_4_108 : List Row := [⟨6,5,7⟩,⟨6,7,1⟩,⟨6,7,2⟩,⟨6,7,3⟩]
theorem table_4_108_ok : table_4_108.all (cell a4) = true := by simp only [table_4_108, List.all_cons, List.all_nil,p4_657,p4_671,p4_672,p4_673,Bool.and_self]
theorem p4_675 : cell a4 ⟨6,7,5⟩ = true := by decide +kernel
theorem p4_712 : cell a4 ⟨7,1,2⟩ = true := by decide +kernel
theorem p4_713 : cell a4 ⟨7,1,3⟩ = true := by decide +kernel
theorem p4_715 : cell a4 ⟨7,1,5⟩ = true := by decide +kernel
def table_4_112 : List Row := [⟨6,7,5⟩,⟨7,1,2⟩,⟨7,1,3⟩,⟨7,1,5⟩]
theorem table_4_112_ok : table_4_112.all (cell a4) = true := by simp only [table_4_112, List.all_cons, List.all_nil,p4_675,p4_712,p4_713,p4_715,Bool.and_self]
theorem p4_716 : cell a4 ⟨7,1,6⟩ = true := by decide +kernel
theorem p4_731 : cell a4 ⟨7,3,1⟩ = true := by decide +kernel
theorem p4_732 : cell a4 ⟨7,3,2⟩ = true := by decide +kernel
theorem p4_735 : cell a4 ⟨7,3,5⟩ = true := by decide +kernel
def table_4_116 : List Row := [⟨7,1,6⟩,⟨7,3,1⟩,⟨7,3,2⟩,⟨7,3,5⟩]
theorem table_4_116_ok : table_4_116.all (cell a4) = true := by simp only [table_4_116, List.all_cons, List.all_nil,p4_716,p4_731,p4_732,p4_735,Bool.and_self]
theorem p4_736 : cell a4 ⟨7,3,6⟩ = true := by decide +kernel
theorem p4_741 : cell a4 ⟨7,4,1⟩ = true := by decide +kernel
theorem p4_742 : cell a4 ⟨7,4,2⟩ = true := by decide +kernel
theorem p4_743 : cell a4 ⟨7,4,3⟩ = true := by decide +kernel
def table_4_120 : List Row := [⟨7,3,6⟩,⟨7,4,1⟩,⟨7,4,2⟩,⟨7,4,3⟩]
theorem table_4_120_ok : table_4_120.all (cell a4) = true := by simp only [table_4_120, List.all_cons, List.all_nil,p4_736,p4_741,p4_742,p4_743,Bool.and_self]
theorem p4_745 : cell a4 ⟨7,4,5⟩ = true := by decide +kernel
theorem p4_746 : cell a4 ⟨7,4,6⟩ = true := by decide +kernel
theorem p4_751 : cell a4 ⟨7,5,1⟩ = true := by decide +kernel
theorem p4_752 : cell a4 ⟨7,5,2⟩ = true := by decide +kernel
def table_4_124 : List Row := [⟨7,4,5⟩,⟨7,4,6⟩,⟨7,5,1⟩,⟨7,5,2⟩]
theorem table_4_124_ok : table_4_124.all (cell a4) = true := by simp only [table_4_124, List.all_cons, List.all_nil,p4_745,p4_746,p4_751,p4_752,Bool.and_self]
theorem p4_753 : cell a4 ⟨7,5,3⟩ = true := by decide +kernel
theorem p4_756 : cell a4 ⟨7,5,6⟩ = true := by decide +kernel
theorem p4_761 : cell a4 ⟨7,6,1⟩ = true := by decide +kernel
theorem p4_762 : cell a4 ⟨7,6,2⟩ = true := by decide +kernel
def table_4_128 : List Row := [⟨7,5,3⟩,⟨7,5,6⟩,⟨7,6,1⟩,⟨7,6,2⟩]
theorem table_4_128_ok : table_4_128.all (cell a4) = true := by simp only [table_4_128, List.all_cons, List.all_nil,p4_753,p4_756,p4_761,p4_762,Bool.and_self]
theorem p4_763 : cell a4 ⟨7,6,3⟩ = true := by decide +kernel
theorem p4_765 : cell a4 ⟨7,6,5⟩ = true := by decide +kernel
def table_4_132 : List Row := [⟨7,6,3⟩,⟨7,6,5⟩]
theorem table_4_132_ok : table_4_132.all (cell a4) = true := by simp only [table_4_132, List.all_cons, List.all_nil,p4_763,p4_765,Bool.and_self]
def table4 := table_4_0 ++ table_4_4 ++ table_4_8 ++ table_4_12 ++ table_4_16 ++ table_4_20 ++ table_4_24 ++ table_4_28 ++ table_4_32 ++ table_4_36 ++ table_4_40 ++ table_4_44 ++ table_4_48 ++ table_4_52 ++ table_4_56 ++ table_4_60 ++ table_4_64 ++ table_4_68 ++ table_4_72 ++ table_4_76 ++ table_4_80 ++ table_4_84 ++ table_4_88 ++ table_4_92 ++ table_4_96 ++ table_4_100 ++ table_4_104 ++ table_4_108 ++ table_4_112 ++ table_4_116 ++ table_4_120 ++ table_4_124 ++ table_4_128 ++ table_4_132
theorem covered4 : table4 = injections.filter (separate a4) := by decide +kernel
theorem table4_ok : table4.all (cell a4) = true := by simp only [table4,List.all_append,table_4_0_ok,table_4_4_ok,table_4_8_ok,table_4_12_ok,table_4_16_ok,table_4_20_ok,table_4_24_ok,table_4_28_ok,table_4_32_ok,table_4_36_ok,table_4_40_ok,table_4_44_ok,table_4_48_ok,table_4_52_ok,table_4_56_ok,table_4_60_ok,table_4_64_ok,table_4_68_ok,table_4_72_ok,table_4_76_ok,table_4_80_ok,table_4_84_ok,table_4_88_ok,table_4_92_ok,table_4_96_ok,table_4_100_ok,table_4_104_ok,table_4_108_ok,table_4_112_ok,table_4_116_ok,table_4_120_ok,table_4_124_ok,table_4_128_ok,table_4_132_ok,Bool.and_self]
theorem normalized4 (b : Row) (hb : b ∈ injections) (hs : separate a4 b = true) : cell a4 b=true :=
  List.all_eq_true.mp table4_ok b (covered4 ▸ List.mem_filter.mpr ⟨hb,hs⟩)
#print axioms normalized4
theorem good_iff {x y z : Nat} : good x y z = true ↔
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ^^^ y ^^^ z) ≠ 0 := by
  simp only [good,diff,Bool.and_eq_true,bne_iff_ne]
  grind
def at4 (a b c d : Row) : Fin 4 → Row
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
theorem witness {a b c d : Row} (h : rain4 a b c d = true) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      good ((at4 a b c d i).x) ((at4 a b c d j).y) ((at4 a b c d k).z) = true := by
  simp only [rain4,rain3,Bool.or_eq_true,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,1,2,by decide,by decide,by decide,h⟩
  · exact ⟨0,2,1,by decide,by decide,by decide,h⟩
  · exact ⟨1,0,2,by decide,by decide,by decide,h⟩
  · exact ⟨1,2,0,by decide,by decide,by decide,h⟩
  · exact ⟨2,0,1,by decide,by decide,by decide,h⟩
  · exact ⟨2,1,0,by decide,by decide,by decide,h⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,h⟩
  · exact ⟨0,3,1,by decide,by decide,by decide,h⟩
  · exact ⟨1,0,3,by decide,by decide,by decide,h⟩
  · exact ⟨1,3,0,by decide,by decide,by decide,h⟩
  · exact ⟨3,0,1,by decide,by decide,by decide,h⟩
  · exact ⟨3,1,0,by decide,by decide,by decide,h⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,h⟩
  · exact ⟨0,3,2,by decide,by decide,by decide,h⟩
  · exact ⟨2,0,3,by decide,by decide,by decide,h⟩
  · exact ⟨2,3,0,by decide,by decide,by decide,h⟩
  · exact ⟨3,0,2,by decide,by decide,by decide,h⟩
  · exact ⟨3,2,0,by decide,by decide,by decide,h⟩
  · exact ⟨1,2,3,by decide,by decide,by decide,h⟩
  · exact ⟨1,3,2,by decide,by decide,by decide,h⟩
  · exact ⟨2,1,3,by decide,by decide,by decide,h⟩
  · exact ⟨2,3,1,by decide,by decide,by decide,h⟩
  · exact ⟨3,1,2,by decide,by decide,by decide,h⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,h⟩
#print axioms witness
theorem normalized_contact {a b c d : Row}
    (ha : a=a3 ∨ a=a4) (hb : b∈injections) (hc : c∈injections) (hd : d∈contacts)
    (hab : separate a b=true) (hac : separate a c=true) (hbc : separate b c=true)
    (had : separate a d=true) (hbd : separate b d=true) (hcd : separate c d=true) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      good ((at4 a b c d i).x) ((at4 a b c d j).y) ((at4 a b c d k).z) = true := by
  apply witness
  apply cell_sound _ hc hac hbc hd had hbd hcd
  rcases ha with rfl|rfl
  · exact normalized3 b hb hab
  · exact normalized4 b hb hab
#print axioms normalized_contact
end B51Seven

namespace B51Seven
def value (P : List Nat) (x : Nat) : Nat := P[x]?.getD 8
def transform (P : List Nat) (a : Row) : Row := ⟨value P a.x,value P a.y,value P a.z⟩
def vecs := List.range 8
def glOK (P : List Nat) : Bool :=
  value P 0 == 0 &&
  vecs.all (fun x => value P x < 8) &&
  vecs.all (fun x => vecs.all (fun y => (value P x == value P y) == (x == y))) &&
  vecs.all (fun x => vecs.all (fun y => value P (x ^^^ y) == (value P x ^^^ value P y))) &&
  vecs.all (fun y => vecs.any (fun x => value P x == y))
instance : BEq Row where beq x y := decide (x=y)
def sendsToRepresentative (a : Row) (P : List Nat) :=
  transform P a == a3 || transform P a == a4
def isNorm (a : Row) (P : List Nat) :=
  glOK P && sendsToRepresentative a P
def chooseOK (p : Row × List Nat) := isNorm p.1 p.2
theorem row_separate {a b : Row} :
    separate a b = true ↔ a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.z ≠ b.z := by
  simp only [separate, Bool.and_eq_true, bne_iff_ne, and_assoc]
theorem memAlphabet {x : Nat} : x∈alphabet ↔ 0<x ∧ x<8 := by simp [alphabet]; omega
theorem memInjections {a : Row} : a∈injections ↔
    a.x∈alphabet ∧ a.y∈alphabet ∧ a.z∈alphabet ∧ diff a.x a.y a.z=true := by
  cases a with
  | mk x y z =>
    simp [injections, List.mem_flatMap, List.mem_filter, List.mem_map, and_assoc]
    constructor
    · rintro ⟨u,hu,v,hv,w,hw,hd,rfl,rfl,rfl⟩
      exact ⟨hu,hv,hw,hd⟩
    · rintro ⟨hx,hy,hz,hh⟩
      exact ⟨x,hx,y,hy,z,hz,hh,rfl,rfl,rfl⟩
theorem glFacts {P : List Nat} (hp : glOK P=true) :
    value P 0=0 ∧ (∀ x, x<8 → value P x<8) ∧
    (∀ x y, x<8 → y<8 → (value P x=value P y ↔ x=y)) ∧
    (∀ x y, x<8 → y<8 → value P (x ^^^ y)=value P x ^^^ value P y) := by
  simp only [glOK,Bool.and_eq_true, List.all_eq_true,vecs,List.mem_range,decide_eq_true_eq] at hp
  have hp := hp.1
  refine ⟨beq_iff_eq.mp hp.1.1.1,hp.1.1.2,?_,?_⟩
  · intro x y hx hy
    have h := hp.1.2 x hx y hy
    constructor
    · intro e
      simp [e] at h
      exact h
    · rintro rfl
      rfl
  · intro x y hx hy
    exact beq_iff_eq.mp (hp.2 x hx y hy)
theorem glSurjective {P : List Nat} (hp : glOK P=true) (y : Nat) (hy : y<8) :
    ∃ x<8, value P x=y := by
  simp only [glOK,Bool.and_eq_true,List.all_eq_true,vecs,List.mem_range] at hp
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp (hp.2 y hy)
  exact ⟨x,List.mem_range.mp hx,beq_iff_eq.mp h⟩
#print axioms glSurjective
def gp_0 : List (Row × List Nat) := [(⟨1,2,3⟩,[0,1,2,3,4,5,6,7]),(⟨1,2,4⟩,[0,1,2,3,4,5,6,7]),(⟨1,2,5⟩,[0,1,2,3,5,4,7,6]),(⟨1,2,6⟩,[0,1,2,3,6,7,4,5]),(⟨1,2,7⟩,[0,1,2,3,7,6,5,4])]
theorem gp_0_ok : gp_0.all chooseOK = true := by decide +kernel
def gp_5 : List (Row × List Nat) := [(⟨1,3,2⟩,[0,1,3,2,4,5,7,6]),(⟨1,3,4⟩,[0,1,3,2,4,5,7,6]),(⟨1,3,5⟩,[0,1,3,2,5,4,6,7]),(⟨1,3,6⟩,[0,1,3,2,7,6,4,5]),(⟨1,3,7⟩,[0,1,3,2,6,7,5,4])]
theorem gp_5_ok : gp_5.all chooseOK = true := by decide +kernel
def gp_10 : List (Row × List Nat) := [(⟨1,4,2⟩,[0,1,4,5,2,3,6,7]),(⟨1,4,3⟩,[0,1,5,4,2,3,7,6]),(⟨1,4,5⟩,[0,1,4,5,2,3,6,7]),(⟨1,4,6⟩,[0,1,6,7,2,3,4,5]),(⟨1,4,7⟩,[0,1,7,6,2,3,5,4])]
theorem gp_10_ok : gp_10.all chooseOK = true := by decide +kernel
def gp_15 : List (Row × List Nat) := [(⟨1,5,2⟩,[0,1,4,5,3,2,7,6]),(⟨1,5,3⟩,[0,1,5,4,3,2,6,7]),(⟨1,5,4⟩,[0,1,4,5,3,2,7,6]),(⟨1,5,6⟩,[0,1,7,6,3,2,4,5]),(⟨1,5,7⟩,[0,1,6,7,3,2,5,4])]
theorem gp_15_ok : gp_15.all chooseOK = true := by decide +kernel
def gp_20 : List (Row × List Nat) := [(⟨1,6,2⟩,[0,1,4,5,6,7,2,3]),(⟨1,6,3⟩,[0,1,5,4,7,6,2,3]),(⟨1,6,4⟩,[0,1,6,7,4,5,2,3]),(⟨1,6,5⟩,[0,1,7,6,5,4,2,3]),(⟨1,6,7⟩,[0,1,4,5,6,7,2,3])]
theorem gp_20_ok : gp_20.all chooseOK = true := by decide +kernel
def gp_25 : List (Row × List Nat) := [(⟨1,7,2⟩,[0,1,4,5,7,6,3,2]),(⟨1,7,3⟩,[0,1,5,4,6,7,3,2]),(⟨1,7,4⟩,[0,1,7,6,4,5,3,2]),(⟨1,7,5⟩,[0,1,6,7,5,4,3,2]),(⟨1,7,6⟩,[0,1,4,5,7,6,3,2])]
theorem gp_25_ok : gp_25.all chooseOK = true := by decide +kernel
def gp_30 : List (Row × List Nat) := [(⟨2,1,3⟩,[0,2,1,3,4,6,5,7]),(⟨2,1,4⟩,[0,2,1,3,4,6,5,7]),(⟨2,1,5⟩,[0,2,1,3,6,4,7,5]),(⟨2,1,6⟩,[0,2,1,3,5,7,4,6]),(⟨2,1,7⟩,[0,2,1,3,7,5,6,4])]
theorem gp_30_ok : gp_30.all chooseOK = true := by decide +kernel
def gp_35 : List (Row × List Nat) := [(⟨2,3,1⟩,[0,3,1,2,4,7,5,6]),(⟨2,3,4⟩,[0,3,1,2,4,7,5,6]),(⟨2,3,5⟩,[0,3,1,2,7,4,6,5]),(⟨2,3,6⟩,[0,3,1,2,5,6,4,7]),(⟨2,3,7⟩,[0,3,1,2,6,5,7,4])]
theorem gp_35_ok : gp_35.all chooseOK = true := by decide +kernel
def gp_40 : List (Row × List Nat) := [(⟨2,4,1⟩,[0,4,1,5,2,6,3,7]),(⟨2,4,3⟩,[0,5,1,4,2,7,3,6]),(⟨2,4,5⟩,[0,6,1,7,2,4,3,5]),(⟨2,4,6⟩,[0,4,1,5,2,6,3,7]),(⟨2,4,7⟩,[0,7,1,6,2,5,3,4])]
theorem gp_40_ok : gp_40.all chooseOK = true := by decide +kernel
def gp_45 : List (Row × List Nat) := [(⟨2,5,1⟩,[0,4,1,5,6,2,7,3]),(⟨2,5,3⟩,[0,5,1,4,7,2,6,3]),(⟨2,5,4⟩,[0,6,1,7,4,2,5,3]),(⟨2,5,6⟩,[0,7,1,6,5,2,4,3]),(⟨2,5,7⟩,[0,4,1,5,6,2,7,3])]
theorem gp_45_ok : gp_45.all chooseOK = true := by decide +kernel
def gp_50 : List (Row × List Nat) := [(⟨2,6,1⟩,[0,4,1,5,3,7,2,6]),(⟨2,6,3⟩,[0,5,1,4,3,6,2,7]),(⟨2,6,4⟩,[0,4,1,5,3,7,2,6]),(⟨2,6,5⟩,[0,7,1,6,3,4,2,5]),(⟨2,6,7⟩,[0,6,1,7,3,5,2,4])]
theorem gp_50_ok : gp_50.all chooseOK = true := by decide +kernel
def gp_55 : List (Row × List Nat) := [(⟨2,7,1⟩,[0,4,1,5,7,3,6,2]),(⟨2,7,3⟩,[0,5,1,4,6,3,7,2]),(⟨2,7,4⟩,[0,7,1,6,4,3,5,2]),(⟨2,7,5⟩,[0,4,1,5,7,3,6,2]),(⟨2,7,6⟩,[0,6,1,7,5,3,4,2])]
theorem gp_55_ok : gp_55.all chooseOK = true := by decide +kernel
def gp_60 : List (Row × List Nat) := [(⟨3,1,2⟩,[0,2,3,1,4,6,7,5]),(⟨3,1,4⟩,[0,2,3,1,4,6,7,5]),(⟨3,1,5⟩,[0,2,3,1,6,4,5,7]),(⟨3,1,6⟩,[0,2,3,1,7,5,4,6]),(⟨3,1,7⟩,[0,2,3,1,5,7,6,4])]
theorem gp_60_ok : gp_60.all chooseOK = true := by decide +kernel
def gp_65 : List (Row × List Nat) := [(⟨3,2,1⟩,[0,3,2,1,4,7,6,5]),(⟨3,2,4⟩,[0,3,2,1,4,7,6,5]),(⟨3,2,5⟩,[0,3,2,1,7,4,5,6]),(⟨3,2,6⟩,[0,3,2,1,6,5,4,7]),(⟨3,2,7⟩,[0,3,2,1,5,6,7,4])]
theorem gp_65_ok : gp_65.all chooseOK = true := by decide +kernel
def gp_70 : List (Row × List Nat) := [(⟨3,4,1⟩,[0,4,5,1,2,6,7,3]),(⟨3,4,2⟩,[0,5,4,1,2,7,6,3]),(⟨3,4,5⟩,[0,6,7,1,2,4,5,3]),(⟨3,4,6⟩,[0,7,6,1,2,5,4,3]),(⟨3,4,7⟩,[0,4,5,1,2,6,7,3])]
theorem gp_70_ok : gp_70.all chooseOK = true := by decide +kernel
def gp_75 : List (Row × List Nat) := [(⟨3,5,1⟩,[0,4,5,1,6,2,3,7]),(⟨3,5,2⟩,[0,5,4,1,7,2,3,6]),(⟨3,5,4⟩,[0,6,7,1,4,2,3,5]),(⟨3,5,6⟩,[0,4,5,1,6,2,3,7]),(⟨3,5,7⟩,[0,7,6,1,5,2,3,4])]
theorem gp_75_ok : gp_75.all chooseOK = true := by decide +kernel
def gp_80 : List (Row × List Nat) := [(⟨3,6,1⟩,[0,4,5,1,7,3,2,6]),(⟨3,6,2⟩,[0,5,4,1,6,3,2,7]),(⟨3,6,4⟩,[0,7,6,1,4,3,2,5]),(⟨3,6,5⟩,[0,4,5,1,7,3,2,6]),(⟨3,6,7⟩,[0,6,7,1,5,3,2,4])]
theorem gp_80_ok : gp_80.all chooseOK = true := by decide +kernel
def gp_85 : List (Row × List Nat) := [(⟨3,7,1⟩,[0,4,5,1,3,7,6,2]),(⟨3,7,2⟩,[0,5,4,1,3,6,7,2]),(⟨3,7,4⟩,[0,4,5,1,3,7,6,2]),(⟨3,7,5⟩,[0,7,6,1,3,4,5,2]),(⟨3,7,6⟩,[0,6,7,1,3,5,4,2])]
theorem gp_85_ok : gp_85.all chooseOK = true := by decide +kernel
def gp_90 : List (Row × List Nat) := [(⟨4,1,2⟩,[0,2,4,6,1,3,5,7]),(⟨4,1,3⟩,[0,2,6,4,1,3,7,5]),(⟨4,1,5⟩,[0,2,4,6,1,3,5,7]),(⟨4,1,6⟩,[0,2,5,7,1,3,4,6]),(⟨4,1,7⟩,[0,2,7,5,1,3,6,4])]
theorem gp_90_ok : gp_90.all chooseOK = true := by decide +kernel
def gp_95 : List (Row × List Nat) := [(⟨4,2,1⟩,[0,4,2,6,1,5,3,7]),(⟨4,2,3⟩,[0,6,2,4,1,7,3,5]),(⟨4,2,5⟩,[0,5,2,7,1,4,3,6]),(⟨4,2,6⟩,[0,4,2,6,1,5,3,7]),(⟨4,2,7⟩,[0,7,2,5,1,6,3,4])]
theorem gp_95_ok : gp_95.all chooseOK = true := by decide +kernel
def gp_100 : List (Row × List Nat) := [(⟨4,3,1⟩,[0,4,6,2,1,5,7,3]),(⟨4,3,2⟩,[0,6,4,2,1,7,5,3]),(⟨4,3,5⟩,[0,5,7,2,1,4,6,3]),(⟨4,3,6⟩,[0,7,5,2,1,6,4,3]),(⟨4,3,7⟩,[0,4,6,2,1,5,7,3])]
theorem gp_100_ok : gp_100.all chooseOK = true := by decide +kernel
def gp_105 : List (Row × List Nat) := [(⟨4,5,1⟩,[0,3,4,7,1,2,5,6]),(⟨4,5,2⟩,[0,3,4,7,1,2,5,6]),(⟨4,5,3⟩,[0,3,7,4,1,2,6,5]),(⟨4,5,6⟩,[0,3,5,6,1,2,4,7]),(⟨4,5,7⟩,[0,3,6,5,1,2,7,4])]
theorem gp_105_ok : gp_105.all chooseOK = true := by decide +kernel
def gp_110 : List (Row × List Nat) := [(⟨4,6,1⟩,[0,4,3,7,1,5,2,6]),(⟨4,6,2⟩,[0,4,3,7,1,5,2,6]),(⟨4,6,3⟩,[0,7,3,4,1,6,2,5]),(⟨4,6,5⟩,[0,5,3,6,1,4,2,7]),(⟨4,6,7⟩,[0,6,3,5,1,7,2,4])]
theorem gp_110_ok : gp_110.all chooseOK = true := by decide +kernel
def gp_115 : List (Row × List Nat) := [(⟨4,7,1⟩,[0,4,7,3,1,5,6,2]),(⟨4,7,2⟩,[0,7,4,3,1,6,5,2]),(⟨4,7,3⟩,[0,4,7,3,1,5,6,2]),(⟨4,7,5⟩,[0,5,6,3,1,4,7,2]),(⟨4,7,6⟩,[0,6,5,3,1,7,4,2])]
theorem gp_115_ok : gp_115.all chooseOK = true := by decide +kernel
def gp_120 : List (Row × List Nat) := [(⟨5,1,2⟩,[0,2,4,6,3,1,7,5]),(⟨5,1,3⟩,[0,2,6,4,3,1,5,7]),(⟨5,1,4⟩,[0,2,4,6,3,1,7,5]),(⟨5,1,6⟩,[0,2,7,5,3,1,4,6]),(⟨5,1,7⟩,[0,2,5,7,3,1,6,4])]
theorem gp_120_ok : gp_120.all chooseOK = true := by decide +kernel
def gp_125 : List (Row × List Nat) := [(⟨5,2,1⟩,[0,4,2,6,5,1,7,3]),(⟨5,2,3⟩,[0,6,2,4,7,1,5,3]),(⟨5,2,4⟩,[0,5,2,7,4,1,6,3]),(⟨5,2,6⟩,[0,7,2,5,6,1,4,3]),(⟨5,2,7⟩,[0,4,2,6,5,1,7,3])]
theorem gp_125_ok : gp_125.all chooseOK = true := by decide +kernel
def gp_130 : List (Row × List Nat) := [(⟨5,3,1⟩,[0,4,6,2,5,1,3,7]),(⟨5,3,2⟩,[0,6,4,2,7,1,3,5]),(⟨5,3,4⟩,[0,5,7,2,4,1,3,6]),(⟨5,3,6⟩,[0,4,6,2,5,1,3,7]),(⟨5,3,7⟩,[0,7,5,2,6,1,3,4])]
theorem gp_130_ok : gp_130.all chooseOK = true := by decide +kernel
def gp_135 : List (Row × List Nat) := [(⟨5,4,1⟩,[0,3,4,7,2,1,6,5]),(⟨5,4,2⟩,[0,3,4,7,2,1,6,5]),(⟨5,4,3⟩,[0,3,7,4,2,1,5,6]),(⟨5,4,6⟩,[0,3,6,5,2,1,4,7]),(⟨5,4,7⟩,[0,3,5,6,2,1,7,4])]
theorem gp_135_ok : gp_135.all chooseOK = true := by decide +kernel
def gp_140 : List (Row × List Nat) := [(⟨5,6,1⟩,[0,4,7,3,5,1,2,6]),(⟨5,6,2⟩,[0,7,4,3,6,1,2,5]),(⟨5,6,3⟩,[0,4,7,3,5,1,2,6]),(⟨5,6,4⟩,[0,5,6,3,4,1,2,7]),(⟨5,6,7⟩,[0,6,5,3,7,1,2,4])]
theorem gp_140_ok : gp_140.all chooseOK = true := by decide +kernel
def gp_145 : List (Row × List Nat) := [(⟨5,7,1⟩,[0,4,3,7,5,1,6,2]),(⟨5,7,2⟩,[0,4,3,7,5,1,6,2]),(⟨5,7,3⟩,[0,7,3,4,6,1,5,2]),(⟨5,7,4⟩,[0,5,3,6,4,1,7,2]),(⟨5,7,6⟩,[0,6,3,5,7,1,4,2])]
theorem gp_145_ok : gp_145.all chooseOK = true := by decide +kernel
def gp_150 : List (Row × List Nat) := [(⟨6,1,2⟩,[0,2,4,6,5,7,1,3]),(⟨6,1,3⟩,[0,2,6,4,7,5,1,3]),(⟨6,1,4⟩,[0,2,5,7,4,6,1,3]),(⟨6,1,5⟩,[0,2,7,5,6,4,1,3]),(⟨6,1,7⟩,[0,2,4,6,5,7,1,3])]
theorem gp_150_ok : gp_150.all chooseOK = true := by decide +kernel
def gp_155 : List (Row × List Nat) := [(⟨6,2,1⟩,[0,4,2,6,3,7,1,5]),(⟨6,2,3⟩,[0,6,2,4,3,5,1,7]),(⟨6,2,4⟩,[0,4,2,6,3,7,1,5]),(⟨6,2,5⟩,[0,7,2,5,3,4,1,6]),(⟨6,2,7⟩,[0,5,2,7,3,6,1,4])]
theorem gp_155_ok : gp_155.all chooseOK = true := by decide +kernel
def gp_160 : List (Row × List Nat) := [(⟨6,3,1⟩,[0,4,6,2,7,3,1,5]),(⟨6,3,2⟩,[0,6,4,2,5,3,1,7]),(⟨6,3,4⟩,[0,7,5,2,4,3,1,6]),(⟨6,3,5⟩,[0,4,6,2,7,3,1,5]),(⟨6,3,7⟩,[0,5,7,2,6,3,1,4])]
theorem gp_160_ok : gp_160.all chooseOK = true := by decide +kernel
def gp_165 : List (Row × List Nat) := [(⟨6,4,1⟩,[0,4,3,7,2,6,1,5]),(⟨6,4,2⟩,[0,4,3,7,2,6,1,5]),(⟨6,4,3⟩,[0,7,3,4,2,5,1,6]),(⟨6,4,5⟩,[0,6,3,5,2,4,1,7]),(⟨6,4,7⟩,[0,5,3,6,2,7,1,4])]
theorem gp_165_ok : gp_165.all chooseOK = true := by decide +kernel
def gp_170 : List (Row × List Nat) := [(⟨6,5,1⟩,[0,4,7,3,6,2,1,5]),(⟨6,5,2⟩,[0,7,4,3,5,2,1,6]),(⟨6,5,3⟩,[0,4,7,3,6,2,1,5]),(⟨6,5,4⟩,[0,6,5,3,4,2,1,7]),(⟨6,5,7⟩,[0,5,6,3,7,2,1,4])]
theorem gp_170_ok : gp_170.all chooseOK = true := by decide +kernel
def gp_175 : List (Row × List Nat) := [(⟨6,7,1⟩,[0,3,4,7,5,6,1,2]),(⟨6,7,2⟩,[0,3,4,7,5,6,1,2]),(⟨6,7,3⟩,[0,3,7,4,6,5,1,2]),(⟨6,7,4⟩,[0,3,5,6,4,7,1,2]),(⟨6,7,5⟩,[0,3,6,5,7,4,1,2])]
theorem gp_175_ok : gp_175.all chooseOK = true := by decide +kernel
def gp_180 : List (Row × List Nat) := [(⟨7,1,2⟩,[0,2,4,6,7,5,3,1]),(⟨7,1,3⟩,[0,2,6,4,5,7,3,1]),(⟨7,1,4⟩,[0,2,7,5,4,6,3,1]),(⟨7,1,5⟩,[0,2,5,7,6,4,3,1]),(⟨7,1,6⟩,[0,2,4,6,7,5,3,1])]
theorem gp_180_ok : gp_180.all chooseOK = true := by decide +kernel
def gp_185 : List (Row × List Nat) := [(⟨7,2,1⟩,[0,4,2,6,7,3,5,1]),(⟨7,2,3⟩,[0,6,2,4,5,3,7,1]),(⟨7,2,4⟩,[0,7,2,5,4,3,6,1]),(⟨7,2,5⟩,[0,4,2,6,7,3,5,1]),(⟨7,2,6⟩,[0,5,2,7,6,3,4,1])]
theorem gp_185_ok : gp_185.all chooseOK = true := by decide +kernel
def gp_190 : List (Row × List Nat) := [(⟨7,3,1⟩,[0,4,6,2,3,7,5,1]),(⟨7,3,2⟩,[0,6,4,2,3,5,7,1]),(⟨7,3,4⟩,[0,4,6,2,3,7,5,1]),(⟨7,3,5⟩,[0,7,5,2,3,4,6,1]),(⟨7,3,6⟩,[0,5,7,2,3,6,4,1])]
theorem gp_190_ok : gp_190.all chooseOK = true := by decide +kernel
def gp_195 : List (Row × List Nat) := [(⟨7,4,1⟩,[0,4,7,3,2,6,5,1]),(⟨7,4,2⟩,[0,7,4,3,2,5,6,1]),(⟨7,4,3⟩,[0,4,7,3,2,6,5,1]),(⟨7,4,5⟩,[0,6,5,3,2,4,7,1]),(⟨7,4,6⟩,[0,5,6,3,2,7,4,1])]
theorem gp_195_ok : gp_195.all chooseOK = true := by decide +kernel
def gp_200 : List (Row × List Nat) := [(⟨7,5,1⟩,[0,4,3,7,6,2,5,1]),(⟨7,5,2⟩,[0,4,3,7,6,2,5,1]),(⟨7,5,3⟩,[0,7,3,4,5,2,6,1]),(⟨7,5,4⟩,[0,6,3,5,4,2,7,1]),(⟨7,5,6⟩,[0,5,3,6,7,2,4,1])]
theorem gp_200_ok : gp_200.all chooseOK = true := by decide +kernel
def gp_205 : List (Row × List Nat) := [(⟨7,6,1⟩,[0,3,4,7,6,5,2,1]),(⟨7,6,2⟩,[0,3,4,7,6,5,2,1]),(⟨7,6,3⟩,[0,3,7,4,5,6,2,1]),(⟨7,6,4⟩,[0,3,6,5,4,7,2,1]),(⟨7,6,5⟩,[0,3,5,6,7,4,2,1])]
theorem gp_205_ok : gp_205.all chooseOK = true := by decide +kernel
def choices := gp_0 ++ gp_5 ++ gp_10 ++ gp_15 ++ gp_20 ++ gp_25 ++ gp_30 ++ gp_35 ++ gp_40 ++ gp_45 ++ gp_50 ++ gp_55 ++ gp_60 ++ gp_65 ++ gp_70 ++ gp_75 ++ gp_80 ++ gp_85 ++ gp_90 ++ gp_95 ++ gp_100 ++ gp_105 ++ gp_110 ++ gp_115 ++ gp_120 ++ gp_125 ++ gp_130 ++ gp_135 ++ gp_140 ++ gp_145 ++ gp_150 ++ gp_155 ++ gp_160 ++ gp_165 ++ gp_170 ++ gp_175 ++ gp_180 ++ gp_185 ++ gp_190 ++ gp_195 ++ gp_200 ++ gp_205
theorem choices_cover : choices.map Prod.fst = injections := by decide +kernel
theorem choices_ok : choices.all chooseOK = true := by simp only [choices,List.all_append,gp_0_ok,gp_5_ok,gp_10_ok,gp_15_ok,gp_20_ok,gp_25_ok,gp_30_ok,gp_35_ok,gp_40_ok,gp_45_ok,gp_50_ok,gp_55_ok,gp_60_ok,gp_65_ok,gp_70_ok,gp_75_ok,gp_80_ok,gp_85_ok,gp_90_ok,gp_95_ok,gp_100_ok,gp_105_ok,gp_110_ok,gp_115_ok,gp_120_ok,gp_125_ok,gp_130_ok,gp_135_ok,gp_140_ok,gp_145_ok,gp_150_ok,gp_155_ok,gp_160_ok,gp_165_ok,gp_170_ok,gp_175_ok,gp_180_ok,gp_185_ok,gp_190_ok,gp_195_ok,gp_200_ok,gp_205_ok,Bool.and_self]
theorem normalize_first {a : Row} (ha : a∈injections) :
    ∃ P : List Nat, glOK P=true ∧ (transform P a=a3 ∨ transform P a=a4) := by
  rw [← choices_cover,List.mem_map] at ha
  obtain ⟨⟨b,p⟩,hb,rfl⟩ := ha
  have h := List.all_eq_true.mp choices_ok _ hb
  simpa only [chooseOK,isNorm,sendsToRepresentative,Bool.and_eq_true,Bool.or_eq_true,BEq.beq,decide_eq_true_eq] using (show ∃ q, isNorm b q=true from ⟨p,h⟩)
#print axioms normalize_first
def inCube (a : Row) : Prop := a.x<8 ∧ a.y<8 ∧ a.z<8
theorem cube_injections {a : Row} (ha : a∈injections) : inCube a := by
  obtain ⟨hx,hy,hz,_⟩ := memInjections.mp ha
  exact ⟨(memAlphabet.mp hx).2,(memAlphabet.mp hy).2,(memAlphabet.mp hz).2⟩
theorem memContacts {a : Row} : a∈contacts ↔ ∃ x∈alphabet, a=⟨x,0,0⟩ ∨ a=⟨0,x,0⟩ ∨ a=⟨0,0,x⟩ := by
  simp only [contacts,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
theorem cube_contacts {a : Row} (ha : a∈contacts) : inCube a := by
  obtain ⟨x,hx,h⟩ := memContacts.mp ha
  have hx' := (memAlphabet.mp hx).2
  rcases h with rfl|rfl|rfl <;> simp [inCube,hx']
theorem preservesAlphabet {P : List Nat} (hp : glOK P = true) {x : Nat} (hx : x∈alphabet) :
    value P x∈alphabet := by
  obtain ⟨hz,hr,hi,_⟩ := glFacts hp
  obtain ⟨hx₁,hx₂⟩ := memAlphabet.mp hx
  apply memAlphabet.mpr
  have hn : value P x ≠ 0 := by
    rw [← hz]
    exact fun h => (Nat.ne_of_gt hx₁) ((hi x 0 hx₂ (by decide)).mp h)
  exact ⟨Nat.pos_of_ne_zero hn,hr x hx₂⟩
theorem transforms_injection {P : List Nat} (hp : glOK P = true) {a : Row} (ha : a∈injections) :
    transform P a∈injections := by
  obtain ⟨_,_,hi,_⟩ := glFacts hp
  obtain ⟨hx,hy,hz,hd⟩ := memInjections.mp ha
  obtain ⟨hx',hy',hz'⟩ := cube_injections ha
  simp only [diff,Bool.and_eq_true,bne_iff_ne] at hd
  apply memInjections.mpr
  refine ⟨preservesAlphabet hp hx,preservesAlphabet hp hy,preservesAlphabet hp hz,?_⟩
  simp only [transform,diff,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨fun he => hd.1.1 ((hi _ _ hx' hy').mp he),fun he => hd.1.2 ((hi _ _ hx' hz').mp he)⟩,
    fun he => hd.2 ((hi _ _ hy' hz').mp he)⟩
theorem transforms_contact {P : List Nat} (hp : glOK P = true) {a : Row} (ha : a∈contacts) :
    transform P a∈contacts := by
  have hz := (glFacts hp).1
  obtain ⟨x,hx,h⟩ := memContacts.mp ha
  apply memContacts.mpr
  refine ⟨value P x,preservesAlphabet hp hx,?_⟩
  rcases h with rfl|rfl|rfl <;> simp [transform,hz]
theorem transforms_separate {P : List Nat} (hp : glOK P=true) {a b : Row}
    (ha : inCube a) (hb : inCube b) (h : separate a b=true) :
    separate (transform P a) (transform P b)=true := by
  obtain ⟨_,_,hi,_⟩ := glFacts hp
  obtain ⟨h1,h2,h3⟩ := row_separate.mp h
  exact row_separate.mpr ⟨fun e => h1 ((hi _ _ ha.1 hb.1).mp e),
    fun e => h2 ((hi _ _ ha.2.1 hb.2.1).mp e),fun e => h3 ((hi _ _ ha.2.2 hb.2.2).mp e)⟩
theorem good_reflect {P : List Nat} (hp : glOK P=true) {x y z : Nat}
    (hx : x<8) (hy : y<8) (hz : z<8) (hg : good (value P x) (value P y) (value P z)=true) :
    good x y z=true := by
  obtain ⟨h0,_,_,hxor⟩ := glFacts hp
  have hxy := hxor x y hx hy
  have hxy' : x ^^^ y < 8 := Nat.xor_lt_two_pow (n:=3) hx hy
  have hxyz := hxor (x ^^^ y) z hxy' hz
  rw [hxy] at hxyz
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := good_iff.mp hg
  refine good_iff.mpr ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact h1 h0
  · rintro rfl
    exact h2 h0
  · rintro rfl
    exact h3 h0
  · rintro rfl
    exact h4 rfl
  · rintro rfl
    exact h5 rfl
  · rintro rfl
    exact h6 rfl
  · intro hh
    rw [hh,h0] at hxyz
    exact h7 hxyz.symm
theorem fin4_cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +kernel
theorem at4_cube {a b c d : Row} (ha : inCube a) (hb : inCube b) (hc : inCube c)
    (hd : inCube d) (i : Fin 4) : inCube (at4 a b c d i) := by
  rcases fin4_cases i with rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
theorem at4_transform (P : List Nat) (a b c d : Row) (i : Fin 4) :
    at4 (transform P a) (transform P b) (transform P c) (transform P d) i =
    transform P (at4 a b c d i) := by
  rcases fin4_cases i with rfl|rfl|rfl|rfl <;> rfl
theorem arbitrary_contact {a b c d : Row}
    (ha : a∈injections) (hb : b∈injections) (hc : c∈injections) (hd : d∈contacts)
    (hab : separate a b=true) (hac : separate a c=true) (hbc : separate b c=true)
    (had : separate a d=true) (hbd : separate b d=true) (hcd : separate c d=true) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      good ((at4 a b c d i).x) ((at4 a b c d j).y) ((at4 a b c d k).z) = true := by
  obtain ⟨P,hP,hA⟩ := normalize_first ha
  have ca := cube_injections ha
  have cb := cube_injections hb
  have cc := cube_injections hc
  have cd := cube_contacts hd
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := normalized_contact hA
     (transforms_injection hP hb) (transforms_injection hP hc) (transforms_contact hP hd)
     (transforms_separate hP ca cb hab) (transforms_separate hP ca cc hac) (transforms_separate hP cb cc hbc)
     (transforms_separate hP ca cd had) (transforms_separate hP cb cd hbd) (transforms_separate hP cc cd hcd)
  simp only [at4_transform] at h
  simp only [transform] at h
  exact ⟨i,j,k,hij,hik,hjk,good_reflect hP (at4_cube ca cb cc cd i).1
    (at4_cube ca cb cc cd j).2.1 (at4_cube ca cb cc cd k).2.2 h⟩
#print axioms arbitrary_contact
theorem representative_is_line {a : Row} {P : List Nat}
    (ha : a∈injections) (hp : glOK P=true) :
    (a.x ^^^ a.y ^^^ a.z = 0 ↔
      (transform P a).x ^^^ (transform P a).y ^^^ (transform P a).z = 0) := by
  obtain ⟨h0,_,hI,hadd⟩ := glFacts hp
  obtain ⟨hx,hy,hz⟩ := cube_injections ha
  have hxy : a.x ^^^ a.y < 8 := Nat.xor_lt_two_pow (n:=3) hx hy
  have hxyz : a.x ^^^ a.y ^^^ a.z < 8 := Nat.xor_lt_two_pow (n:=3) hxy hz
  have h := hI (a.x ^^^ a.y ^^^ a.z) 0 hxyz (by decide)
  rw [h0,hadd _ _ hxy hz,hadd _ _ hx hy] at h
  exact h.symm
#print axioms representative_is_line
end B51Seven
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem outside_label_degree_two {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    (hD : ∀ x,K.degree x≤3) {f : List Nat} (hf : f∈fanoOutside K) {x : Nat} (hxf : x∈f) :
    K.degree x=2 := by
  have hfK : f∈K.edges := (List.mem_filter.mp hf).1
  have hfN : f∉fanoSupport K := by simpa using (List.mem_filter.mp hf).2
  have hxV := (hK.2.2.1 f hfK).2.2 hxf
  have hpos : 0<K.degree x := List.countP_pos_iff.mpr ⟨f,hfK,decide_eq_true hxf⟩
  have h1 : K.degree x≠1 := fun hh =>
    List.countP_eq_zero.mp (hC.noOutsideSingleton f hf) x hxf (decide_eq_true hh)
  have h3 : K.degree x≠3 := by
    intro hh
    have ht : x∈triplesOn K f := mem_triplesOn.mpr ⟨mem_triples7.mpr ⟨hxV,hh⟩,hxf⟩
    exact hfN (mem_fanoSupport.mpr ⟨hfK,fun h=>by simp [h] at ht⟩)
  have hu := hD x
  omega
theorem outside_exterior_pair_cover {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hC : PhysicalFanoConfiguration K) (hD : ∀ x,K.degree x≤3)
    {e f : List Nat} (he : e∈outsideLines H K) (hf : f∈fanoOutside K) :
    ∃ x∈(SV_outerPairPts) K e, f∈K.star x := by
  obtain ⟨heH,_⟩ := (SV_outside_line_info).mp he
  have hfK : f∈K.edges := (List.mem_filter.mp hf).1
  obtain ⟨x,hxe,hxf⟩ := (SV_commonPoint) hH heH (hSub hfK)
  exact ⟨x,(SV_outer_point_info).mpr ⟨hxe,outside_label_degree_two hK hC hD hf hxf⟩,
    (SV_star_iff).mpr ⟨hfK,hxf⟩⟩
theorem no_pair_inside_fano {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    {x : Nat} (hx : K.degree x=2) {f g : List Nat}
    (hf : f∈K.star x) (hg : g∈K.star x) (hne : f≠g) :
    ¬(f∈fanoSupport K ∧ g∈fanoSupport K) := by
  intro Hfg
  obtain ⟨y,hy,hyf,hyg,_⟩ := hC.exactlyOne f Hfg.1 g Hfg.2 hne
  have eq := (SV_at_most_one_common) hK ((SV_star_iff).mp hf).1 ((SV_star_iff).mp hg).1 hne
    ((SV_star_iff).mp hf).2 hyf ((SV_star_iff).mp hg).2 hyg
  have h3 := (mem_triples7.mp hy).2
  subst y
  omega
theorem mem_fano_outside {K : Hypergraph} {f : List Nat} : f∈fanoOutside K ↔ f∈K.edges ∧ f∉fanoSupport K := by
  simp [fanoOutside]
theorem outside_partition {K : Hypergraph} {f : List Nat} (hf : f∈K.edges) :
    f∈fanoSupport K ∨ f∈fanoOutside K := by
  classical
  by_cases hh : f∈fanoSupport K
  · exact Or.inl hh
  · exact Or.inr (mem_fano_outside.mpr ⟨hf,hh⟩)
def internalPair (K : Hypergraph) (x : Nat) : Bool :=
  (K.degree x == 2) && (K.star x).all (fanoOutside K).contains
theorem internalPair_iff {K : Hypergraph} {x : Nat} :
    internalPair K x=true ↔ K.degree x=2 ∧ K.star x⊆fanoOutside K := by
  simp only [internalPair,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem]
  rfl
def badExterior (K : Hypergraph) (e : List Nat) : Bool := e.any (internalPair K)
theorem badExterior_iff {K : Hypergraph} {e : List Nat} :
    badExterior K e=true ↔ ∃ x∈e,K.degree x=2 ∧ K.star x⊆fanoOutside K := by
  simp only [badExterior,List.any_eq_true,internalPair_iff]
#print axioms outside_exterior_pair_cover
#print axioms no_pair_inside_fano

def internalPoints (H K : Hypergraph) := H.vertices.filter (internalPair K)
private theorem internal_missing {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    {x : Nat} (hx : internalPair K x=true) :
    ∃ e∈fanoOutside K,e∉K.star x := by
  classical
  apply Classical.byContradiction
  intro hh
  have hS : fanoOutside K ⊆ K.star x := by
    intro e he
    apply Classical.byContradiction
    exact fun h=>hh ⟨e,he,h⟩
  have hN : (fanoOutside K).Nodup → False := fun hn => by
    have hb := hn.length_le_of_subset hS
    rw [hC.threeOutside,(SV_star_len),(internalPair_iff.mp hx).1] at hb
    omega
  exact hN (List.filter_sublist.nodup hK.2.1)
private theorem internal_missing_unique {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    {x : Nat} (hx : internalPair K x=true) {e f : List Nat}
    (he : e∈fanoOutside K) (hf : f∈fanoOutside K) (heN : e∉K.star x) (hfN : f∉K.star x) : e=f := by
  classical
  apply Classical.byContradiction
  intro hne
  have hn : (e::f::K.star x).Nodup := List.nodup_cons.mpr ⟨
    (fun h=> (List.mem_cons.mp h).elim hne heN),
    List.nodup_cons.mpr ⟨hfN,List.filter_sublist.nodup hK.2.1⟩⟩
  have hs : e::f::K.star x ⊆ fanoOutside K := fun _ h =>
    (List.mem_cons.mp h).elim (fun r=>r ▸ he) (fun h=>
      (List.mem_cons.mp h).elim (fun r=>r ▸ hf) (fun h₀ => (internalPair_iff.mp hx).2 h₀))
  have hb := hn.length_le_of_subset hs
  rw [List.length_cons,List.length_cons,hC.threeOutside,(SV_star_len),(internalPair_iff.mp hx).1] at hb
  omega
theorem internal_points_at_most_three {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hC : PhysicalFanoConfiguration K) : (internalPoints H K).length≤3 := by
  classical
  let T := internalPoints H K
  have hB (x : Nat) (hx : x∈T) : internalPair K x=true := (List.mem_filter.mp hx).2
  let F (x : Nat) := if h : x∈T then Classical.choose (internal_missing hK hC (hB x h)) else []
  have hSpec (x : Nat) (hx : x∈T) : F x∈fanoOutside K ∧ F x∉K.star x := by
    simpa [F,hx] using Classical.choose_spec (internal_missing hK hC (hB x hx))
  have hN : (T.map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (List.filter_sublist.nodup hH.1)).imp_of_mem
    intro x y hx hy hxy e
    have hs : K.star x⊆K.star y := by
      intro f hf
      apply Classical.byContradiction
      intro h
      have hh := internal_missing_unique hK hC (hB y hy)
        ((internalPair_iff.mp (hB x hx)).2 hf) (hSpec y hy).1 h (hSpec y hy).2
      exact (hSpec x hx).2 (e.trans hh.symm ▸ hf)
    have heL : (K.star x).length=2 := ((SV_star_len) K x).trans (internalPair_iff.mp (hB x hx)).1
    obtain ⟨f,g,hfg⟩ := (SV_length_two_as_pair) _ heL
    have hN : ([f,g] : List (List Nat)).Nodup :=
      hfg ▸ (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup)
    have hn : f≠g := by simpa using hN
    have hf : f∈K.star x := by simp [hfg]
    have hg : g∈K.star x := by simp [hfg]
    exact hxy ((SV_at_most_one_common) hK ((SV_star_iff).mp hf).1 ((SV_star_iff).mp hg).1 hn
      ((SV_star_iff).mp hf).2 ((SV_star_iff).mp (hs hf)).2 ((SV_star_iff).mp hg).2 ((SV_star_iff).mp (hs hg)).2)
  have hBound := hN.length_le_of_subset (l₂:=fanoOutside K) (fun _ h=>by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (hSpec x hx).1)
  rw [List.length_map,hC.threeOutside] at hBound
  exact hBound
theorem internal_point_exterior_at_most_two {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hd : H.maxDegree=4)
    {x : Nat} (hx : x∈internalPoints H K) :
    (outsideLines H K).countP (fun e=>decide (x∈e))≤2 := by
  let O := (outsideLines H K).filter (fun e=>decide (x∈e))
  have hCN : (K.star x ++ O).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,
      List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1),?_⟩
    intro f hf g hg eq
    exact ((SV_outside_line_info).mp (List.mem_filter.mp hg).1).2 (eq ▸ ((SV_star_iff).mp hf).1)
  have hSub' : K.star x++O ⊆ H.star x := by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact (SV_star_iff).mpr ⟨hSub ((SV_star_iff).mp hf).1,((SV_star_iff).mp hf).2⟩
    · exact (SV_star_iff).mpr ⟨((SV_outside_line_info).mp (List.mem_filter.mp hf).1).1,
        decide_eq_true_eq.mp (List.mem_filter.mp hf).2⟩
  have hb := hCN.length_le_of_subset hSub'
  rw [List.length_append,(SV_star_len),(SV_star_len),(internalPair_iff.mp (List.mem_filter.mp hx).2).1] at hb
  have hUp := degree_le_maxDegree H (List.mem_filter.mp hx).1
  rw [hd] at hUp
  rw [List.countP_eq_length_filter]
  change O.length≤2
  omega
theorem bad_exterior_at_most_six {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hC : PhysicalFanoConfiguration K) (hd : H.maxDegree=4) :
    (outsideLines H K).countP (badExterior K)≤6 := by
  let T := internalPoints H K
  let O := outsideLines H K
  have hCompare := (SV_sum_map_le) O (fun e=>if badExterior K e then 1 else 0)
    (fun e=>T.countP (fun x=>decide (x∈e))) (fun e he=>by
      split
      · rename_i h
        obtain ⟨x,hxe,hI⟩ := List.any_eq_true.mp h
        have hxV := (hH.2.2.1 e ((SV_outside_line_info).mp he).1).2.2 hxe
        exact List.countP_pos_iff.mpr ⟨x,List.mem_filter.mpr ⟨hxV,hI⟩,decide_eq_true hxe⟩
      · exact Nat.zero_le _)
  have hTrans := (SV_transpose) O T (fun e x=>decide (x∈e))
  rw [(SV_indicator_sum),hTrans] at hCompare
  change O.countP (badExterior K) ≤ (T.map (fun x=>O.countP (fun e=>decide (x∈e)))).sum at hCompare
  change O.countP (badExterior K)≤6
  have hc := (SV_sum_map_le) T (fun x=>O.countP (fun e=>decide (x∈e))) (fun _=>2)
    (fun _ hx=>internal_point_exterior_at_most_two hH hK hSub hd hx)
  rw [(SV_sum_map_const)] at hc
  have hCap : T.length≤3 := internal_points_at_most_three hH hK hC
  omega
#print axioms internal_points_at_most_three
#print axioms bad_exterior_at_most_six

theorem three_clean_links_at_some_anchor {H : Hypergraph} (hH : H.Valid)
    (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (hC : PhysicalFanoConfiguration (clear H Q)) :
    ∃ a∈Q,(H.star a).countP (badExterior (clear H Q))≤1 := by
  classical
  let K := clear H Q
  let bad := badExterior K
  have hK := clear_valid hH Q
  have hCap := bad_exterior_at_most_six hH hK (clear_edges_sublist H Q).subset hC hd
  have hPerm := (SV_quad_packing_stars_perm_outside) hH hQ
  have hEq := hPerm.countP_eq (p:=bad)
  rw [List.countP_flatMap] at hEq
  change (Q.map (fun a=>(H.star a).countP bad)).sum = (outsideLines H K).countP bad at hEq
  apply Classical.byContradiction
  intro hn
  have hLo (a : Nat) (ha : a∈Q) : 2≤(H.star a).countP bad := by
    by_cases hh : (H.star a).countP bad≤1
    · exact False.elim (hn ⟨a,ha,hh⟩)
    · omega
  have hB := (SV_sum_map_le) Q (fun _=>2) (fun a=>(H.star a).countP bad) hLo
  rw [(SV_sum_map_const),hQ4] at hB
  change (outsideLines H K).countP bad≤6 at hCap
  omega
def Contact (K : Hypergraph) (e w f : List Nat) : Prop :=
  w∈fanoOutside K ∧ f∈fanoSupport K ∧ ∃ x∈e,K.degree x=2 ∧ w∈K.star x ∧ f∈K.star x
theorem clean_link_covers_outsiders {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hC : PhysicalFanoConfiguration K) (hD : ∀ x,K.degree x≤3)
    {e : List Nat} (he : e∈outsideLines H K) (hClean : badExterior K e=false)
    {w : List Nat} (hw : w∈fanoOutside K) :
    ∃ f,Contact K e w f := by
  obtain ⟨x,hx,hwx⟩ := outside_exterior_pair_cover hH hK hSub hC hD he hw
  obtain ⟨hxe,hx2⟩ := (SV_outer_point_info).mp hx
  have hOuter : ¬K.star x⊆fanoOutside K := by
    intro h
    have hbad : badExterior K e=true := badExterior_iff.mpr ⟨x,hxe,hx2,h⟩
    rw [hClean] at hbad
    contradiction
  have hExists : ∃ f∈K.star x,f∈fanoSupport K := by
    classical
    apply Classical.byContradiction
    intro hh
    apply hOuter
    intro f hf
    exact (outside_partition ((SV_star_iff).mp hf).1).resolve_left (fun h=>hh ⟨f,hf,h⟩)
  obtain ⟨f,hf,hff⟩ := hExists
  exact ⟨f,hw,hff,x,hxe,hx2,hwx,hf⟩
theorem exterior_has_contact {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hC : PhysicalFanoConfiguration K) (hD : ∀ x,K.degree x≤3)
    {e : List Nat} (he : e∈outsideLines H K) :
    ∃ w f,Contact K e w f := by
  classical
  apply Classical.byContradiction
  intro hn
  have hAll (x : Nat) (hx : x∈(SV_outerPairPts) K e) {w : List Nat}
      (hw : w∈fanoOutside K) (hwx : w∈K.star x) : K.star x⊆fanoOutside K := by
    intro f hf
    rcases outside_partition ((SV_star_iff).mp hf).1 with hfF|hfW
    · exact False.elim (hn ⟨w,f,hw,hfF,x,((SV_outer_point_info).mp hx).1,((SV_outer_point_info).mp hx).2,hwx,hf⟩)
    · exact hfW
  have hNonempty : fanoOutside K≠[] := by
    intro hh
    have hl := hC.threeOutside
    simp [hh] at hl
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hNonempty
  obtain ⟨x,hx,hwx⟩ := outside_exterior_pair_cover hH hK hSub hC hD he hw
  have hX := hAll x hx hw hwx
  have hLenX : (K.star x).length=2 := ((SV_star_len) K x).trans ((SV_outer_point_info).mp hx).2
  have hMiss : ∃ v∈fanoOutside K,v∉K.star x := by
    apply Classical.byContradiction
    intro h
    have hsub : fanoOutside K⊆K.star x := by
      intro v hv
      apply Classical.byContradiction
      exact fun hn=>h ⟨v,hv,hn⟩
    have hbound := (List.filter_sublist.nodup hK.2.1 : (fanoOutside K).Nodup).length_le_of_subset hsub
    change (fanoOutside K).length≤(K.star x).length at hbound
    rw [hC.threeOutside,hLenX] at hbound
    omega
  obtain ⟨v,hv,hvn⟩ := hMiss
  obtain ⟨y,hy,hvy⟩ := outside_exterior_pair_cover hH hK hSub hC hD he hv
  have hnxy : x≠y := fun h=>hvn (h ▸ hvy)
  have hY := hAll y hy hv hvy
  have hND : (K.star x ++ K.star y).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,List.filter_sublist.nodup hK.2.1,?_⟩
    intro u hu t ht eq
    exact (SV_outer_pairs_apart) hH hSub he hx hy hnxy u hu (eq ▸ ht)
  have hBound := hND.length_le_of_subset (l₂:=fanoOutside K)
    (fun _ hh => (List.mem_append.mp hh).elim (fun h=>hX h) (fun h=>hY h))
  rw [List.length_append,hLenX,(SV_star_len),((SV_outer_point_info).mp hy).2,hC.threeOutside] at hBound
  omega
#print axioms three_clean_links_at_some_anchor
#print axioms clean_link_covers_outsiders
#print axioms exterior_has_contact

private theorem clean_four_permute {α : Type} (bad : α→Bool) (U : List α)
    (hl : U.length=4) (hb : U.countP bad≤1) :
    ∃ e f g d, U.Perm [e,f,g,d] ∧ bad e=false ∧ bad f=false ∧ bad g=false := by
  obtain ⟨e,f,g,d,hh⟩ := (SV_quadruple_of_length_four) U hl
  subst U
  cases he : bad e <;> cases hf : bad f <;> cases hg : bad g <;> cases hd : bad d
  · refine ⟨e,f,g,d,?_,he,hf,hg⟩
    exact .rfl
  · refine ⟨e,f,g,d,?_,he,hf,hg⟩
    exact .rfl
  · refine ⟨e,f,d,g,?_,he,hf,hd⟩
    let v : Fin 4 → α := fun i=>[e,f,g,d][i.val]'(by simp)
    have hperm : ([0,1,2,3] : List (Fin 4)).Perm [0,1,3,2] := by decide +kernel
    exact hperm.map v
  · simp_all
  · refine ⟨e,g,d,f,?_,he,hg,hd⟩
    let v : Fin 4 → α := fun i=>[e,f,g,d][i.val]'(by simp)
    have hperm : ([0,1,2,3] : List (Fin 4)).Perm [0,2,3,1] := by decide +kernel
    exact hperm.map v
  · simp_all
  · simp_all
  · simp_all
  · refine ⟨f,g,d,e,?_,hf,hg,hd⟩
    let v : Fin 4 → α := fun i=>[e,f,g,d][i.val]'(by simp)
    have hperm : ([0,1,2,3] : List (Fin 4)).Perm [1,2,3,0] := by decide +kernel
    exact hperm.map v
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all

structure ExteriorContactGroup (H K : Hypergraph) (a : Nat) where
  first : List Nat
  second : List Nat
  third : List Nat
  fourth : List Nat
  group : (H.star a).Perm [first,second,third,fourth]
  firstCover : ∀ w∈fanoOutside K, ∃ f,Contact K first w f
  secondCover : ∀ w∈fanoOutside K, ∃ f,Contact K second w f
  thirdCover : ∀ w∈fanoOutside K, ∃ f,Contact K third w f
  fourthContact : ∃ w f,Contact K fourth w f
theorem physical_t3_seven_exterior_group {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h7 : degreeCountOn (clear H Q) (clear H Q).vertices 3=7) :
    let K := clear H Q
    PhysicalFanoConfiguration K ∧
    (∃ P : List Nat, P.length=7 ∧ P.Nodup ∧ (∀ i∈P, i<7) ∧
      ∀ x∈triples7 K, B51SevenFano.exponentPerm P (sevenMask K x)∈B51SevenFano.standard) ∧
    ∃ a∈Q, Nonempty (ExteriorContactGroup H K a) := by
  let K := clear H Q
  obtain ⟨hC,hLabel⟩ := physical_t3_seven_labeled hH ht hm hQ hQ4 h7
  obtain ⟨hK,_,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨a,ha,hB⟩ := three_clean_links_at_some_anchor hH hd hQ hQ4 hC
  obtain ⟨e,f,g,d,hP,he,hf,hg⟩ := clean_four_permute (badExterior K) (H.star a)
    (((SV_star_len) H a).trans (hQ.1 a ha).2) hB
  have hSub := (clear_edges_sublist H Q).subset
  have eA : e∈H.star a := hP.symm.subset (by simp)
  have fA : f∈H.star a := hP.symm.subset (by simp)
  have gA : g∈H.star a := hP.symm.subset (by simp)
  have dA : d∈H.star a := hP.symm.subset (by simp)
  exact ⟨hC,hLabel,a,ha,⟨⟨e,f,g,d,hP,
    (fun _ hw => clean_link_covers_outsiders hH hK hSub hC hD ((SV_star_anchor_outer) ha eA) he hw),
    (fun _ hw => clean_link_covers_outsiders hH hK hSub hC hD ((SV_star_anchor_outer) ha fA) hf hw),
    (fun _ hw => clean_link_covers_outsiders hH hK hSub hC hD ((SV_star_anchor_outer) ha gA) hg hw),
    exterior_has_contact hH hK hSub hC hD ((SV_star_anchor_outer) ha dA)⟩⟩⟩
#print axioms physical_t3_seven_exterior_group

theorem contact_index_functional {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges⊆H.edges) {e w f g : List Nat} (he : e∈outsideLines H K)
    (hf : Contact K e w f) (hg : Contact K e w g) : f=g := by
  classical
  obtain ⟨hw,hfF,x,hxe,hx2,hwx,hfx⟩ := hf
  obtain ⟨_,hgF,y,hye,hy2,hwy,hgy⟩ := hg
  have heq : x=y := by
    by_cases h : x=y
    · exact h
    exact False.elim ((SV_outer_pairs_apart) hH hSub he ((SV_outer_point_info).mpr ⟨hxe,hx2⟩)
      ((SV_outer_point_info).mpr ⟨hye,hy2⟩) h w hwx hwy)
  subst y
  by_cases h : f=g
  · exact h
  exfalso
  have hS : [w,f,g] ⊆ K.star x := by
    intro k hk
    rcases (show k=w ∨ k=f ∨ k=g by simpa using hk) with rfl|rfl|rfl <;> assumption
  have hwf : w≠f := fun hh=>(mem_fano_outside.mp hw).2 (hh ▸ hfF)
  have hwg : w≠g := fun hh=>(mem_fano_outside.mp hw).2 (hh ▸ hgF)
  have hN : ([w,f,g] : List (List Nat)).Nodup := by simp [hwf,hwg,h]
  have hb := hN.length_le_of_subset hS
  have hl := ((SV_star_len) K x).trans hx2
  change 3≤(K.star x).length at hb
  omega
theorem contact_index_injective {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges⊆H.edges) {e v w f : List Nat} (he : e∈outsideLines H K)
    (hv : Contact K e v f) (hw : Contact K e w f) : v=w := by
  classical
  obtain ⟨hv,hfF,x,hxe,hx2,hvx,hfx⟩ := hv
  obtain ⟨hw,_,y,hye,hy2,hwy,hfy⟩ := hw
  have heq : x=y := by
    by_cases h : x=y
    · exact h
    exact False.elim ((SV_outer_pairs_apart) hH hSub he ((SV_outer_point_info).mpr ⟨hxe,hx2⟩)
      ((SV_outer_point_info).mpr ⟨hye,hy2⟩) h f hfx hfy)
  subst y
  by_cases h : v=w
  · exact h
  exfalso
  have hS : [v,w,f] ⊆ K.star x := by
    intro k hk
    rcases (show k=v ∨ k=w ∨ k=f by simpa using hk) with rfl|rfl|rfl <;> assumption
  have hvf : v≠f := fun hh=>(mem_fano_outside.mp hv).2 (hh ▸ hfF)
  have hwf : w≠f := fun hh=>(mem_fano_outside.mp hw).2 (hh ▸ hfF)
  have hN : ([v,w,f] : List (List Nat)).Nodup := by simp [h,hvf,hwf]
  have hb := hN.length_le_of_subset hS
  have hl := ((SV_star_len) K x).trans hx2
  change 3≤(K.star x).length at hb
  omega
theorem contact_separated_across_anchor {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} {a : Nat} (ha : a∈Q) {e f : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f) {w z : List Nat}
    (hE : Contact (clear H Q) e w z) (hF : Contact (clear H Q) f w z) : False := by
  let K := clear H Q
  obtain ⟨hw,hz,x,hxe,hx2,hwx,hzx⟩ := hE
  obtain ⟨_,_,y,hyf,hy2,hwy,hzy⟩ := hF
  have hn : w≠z := fun eq=>(mem_fano_outside.mp hw).2 (eq ▸ hz)
  have hM := (SV_outer_matching_separated) hH ha he hf hne
  have hx : K.star x∈((SV_outerMatching) hH (clear_valid hH Q) (clear_edges_sublist H Q).subset
      e ((SV_star_anchor_outer) ha he)).blocks := List.mem_map.mpr ⟨x,(SV_outer_point_info).mpr ⟨hxe,hx2⟩,rfl⟩
  have hy : K.star y∈((SV_outerMatching) hH (clear_valid hH Q) (clear_edges_sublist H Q).subset
      f ((SV_star_anchor_outer) ha hf)).blocks := List.mem_map.mpr ⟨y,(SV_outer_point_info).mpr ⟨hyf,hy2⟩,rfl⟩
  exact hn (hM _ hx _ hy w z hwx hzx hwy hzy)
#print axioms contact_index_functional
#print axioms contact_index_injective
#print axioms contact_separated_across_anchor

def sevenOutsideAt (K : Hypergraph) (j : Fin 3) : List Nat := (fanoOutside K)[j.val]?.getD []
theorem sevenOutsideAt_mem {K : Hypergraph} (hC : PhysicalFanoConfiguration K) (j : Fin 3) :
    sevenOutsideAt K j∈fanoOutside K := by
  have hj : j.val<(fanoOutside K).length := hC.threeOutside.symm ▸ j.isLt
  simp [sevenOutsideAt,List.getElem?_eq_getElem hj]
theorem sevenOutsideAt_inj {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    {i j : Fin 3} (eq : sevenOutsideAt K i=sevenOutsideAt K j) : i=j := by
  have hi : i.val<(fanoOutside K).length := hC.threeOutside.symm ▸ i.isLt
  have hj : j.val<(fanoOutside K).length := hC.threeOutside.symm ▸ j.isLt
  have hn : (fanoOutside K).Nodup := List.filter_sublist.nodup hK.2.1
  apply Fin.ext
  exact (hn.getElem_inj).mp (by simpa only [sevenOutsideAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using eq)
theorem sevenOutsideAt_surj {K : Hypergraph} (hC : PhysicalFanoConfiguration K)
    {w : List Nat} (hw : w∈fanoOutside K) : ∃ j,sevenOutsideAt K j=w := by
  obtain ⟨j,hj,hEq⟩ := List.mem_iff_getElem.mp hw
  refine ⟨⟨j,hC.threeOutside ▸ hj⟩,?_⟩
  simpa only [sevenOutsideAt,List.getElem?_eq_getElem hj,Option.getD_some] using hEq
def fanoCode (K : Hypergraph) (P : List Nat) (f : List Nat) :=
  P[(fanoSupport K).idxOf f]?.getD 7 + 1
theorem fanoCode_memAlphabet {K : Hypergraph} (hC : PhysicalFanoConfiguration K)
    {P : List Nat} (hlen : P.length=7) (hP : ∀ i∈P,i<7)
    {f : List Nat} (hf : f∈fanoSupport K) : fanoCode K P f∈B51Seven.alphabet := by
  have h : (fanoSupport K).idxOf f<P.length := by rw [hlen,←hC.sevenLabels]; exact List.idxOf_lt_length_iff.mpr hf
  rw [B51Seven.memAlphabet,fanoCode,List.getElem?_eq_getElem h,Option.getD_some]
  have hb := hP _ (List.getElem_mem h)
  omega
theorem fanoCode_inj {K : Hypergraph} (hC : PhysicalFanoConfiguration K) {P : List Nat} (hP : P.Nodup)
    (hlen : P.length=7) {f g : List Nat} (hf : f∈fanoSupport K) (hg : g∈fanoSupport K)
    (eq : fanoCode K P f=fanoCode K P g) : f=g := by
  have hF : (fanoSupport K).idxOf f<P.length := by rw [hlen,←hC.sevenLabels]; exact List.idxOf_lt_length_iff.mpr hf
  have hG : (fanoSupport K).idxOf g<P.length := by rw [hlen,←hC.sevenLabels]; exact List.idxOf_lt_length_iff.mpr hg
  simp only [fanoCode,List.getElem?_eq_getElem hF,List.getElem?_eq_getElem hG,Option.getD_some,Nat.add_right_cancel_iff] at eq
  exact (SV_idxOf_inj_for_mem) hf hg (hP.getElem_inj.mp eq)
def rowAt (R : B51Seven.Row) : Fin 3 → Nat
  | 0 => R.x
  | 1 => R.y
  | 2 => R.z
def rowFrom (F : Fin 3 → Nat) : B51Seven.Row := ⟨F 0,F 1,F 2⟩
private theorem fin3_cases_b51 : ∀ i : Fin 3,i=0∨i=1∨i=2 := by decide +kernel
theorem rowAt_from (F : Fin 3 → Nat) (i : Fin 3) : rowAt (rowFrom F) i=F i := by
  rcases fin3_cases_b51 i with rfl|rfl|rfl <;> rfl
def rowRealized (K : Hypergraph) (P : List Nat) (e : List Nat) (R : B51Seven.Row) : Prop :=
  ∀ i, rowAt R i≠0 → ∃ f,Contact K e (sevenOutsideAt K i) f ∧ rowAt R i=fanoCode K P f
theorem full_contact_row {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid) (hSub : K.edges⊆H.edges)
    (hC : PhysicalFanoConfiguration K) {P : List Nat} (hlen : P.length=7) (hpN : P.Nodup) (hP : ∀ i∈P,i<7)
    {e : List Nat} (he : e∈outsideLines H K) (hcov : ∀ w∈fanoOutside K, ∃ f,Contact K e w f) :
    ∃ R∈B51Seven.injections,rowRealized K P e R := by
  classical
  let F (i : Fin 3) := Classical.choose (hcov (sevenOutsideAt K i) (sevenOutsideAt_mem hC i))
  have hF (i : Fin 3) : Contact K e (sevenOutsideAt K i) (F i) :=
    Classical.choose_spec (hcov (sevenOutsideAt K i) (sevenOutsideAt_mem hC i))
  have hi (i j : Fin 3) (hn : i≠j) : F i≠F j := by
    intro eq
    exact hn (sevenOutsideAt_inj hK hC (contact_index_injective hH hSub he (hF i) (eq.symm ▸ hF j)))
  let R := rowFrom (fun i=>fanoCode K P (F i))
  -- The code map is injective on the seven labels because P is a permutation.
  refine ⟨R,?_,?_⟩
  · apply B51Seven.memInjections.mpr
    refine ⟨fanoCode_memAlphabet hC hlen hP (hF 0).2.1,
      fanoCode_memAlphabet hC hlen hP (hF 1).2.1,fanoCode_memAlphabet hC hlen hP (hF 2).2.1,?_⟩
    simp only [R,rowFrom,B51Seven.diff,Bool.and_eq_true,bne_iff_ne]
    have hp (i j : Fin 3) (hn : i≠j) : fanoCode K P (F i)≠fanoCode K P (F j) := fun h =>
      hi i j hn (fanoCode_inj hC hpN hlen (hF i).2.1 (hF j).2.1 h)
    exact ⟨⟨hp 0 1 (by decide),hp 0 2 (by decide)⟩,hp 1 2 (by decide)⟩
  · intro i _
    exact ⟨F i,hF i,rowAt_from _ i⟩

theorem single_contact_row {K : Hypergraph} (hC : PhysicalFanoConfiguration K)
    {P : List Nat} (hlen : P.length=7) (hP : ∀ i∈P,i<7)
    {e : List Nat} (hex : ∃ w f,Contact K e w f) :
    ∃ R∈B51Seven.contacts,rowRealized K P e R := by
  classical
  obtain ⟨w,f,hC'⟩ := hex
  obtain ⟨j,hj⟩ := sevenOutsideAt_surj hC hC'.1
  let c := fanoCode K P f
  let F (i : Fin 3) := if i=j then c else 0
  have hc : c∈B51Seven.alphabet := fanoCode_memAlphabet hC hlen hP hC'.2.1
  refine ⟨rowFrom F,?_,?_⟩
  · apply B51Seven.memContacts.mpr
    refine ⟨c,hc,?_⟩
    rcases fin3_cases_b51 j with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro i hi
    rw [rowAt_from] at hi ⊢
    by_cases heq : i=j
    · exact ⟨f,heq.symm ▸ hj.symm ▸ hC',by simp [F,heq,c]⟩
    · exact False.elim (hi (ite_eq_right heq))
theorem realized_rows_separate {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {P : List Nat} (hpN : P.Nodup) (hlen : P.length=7) (hC : PhysicalFanoConfiguration (clear H Q))
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f)
    {R S : B51Seven.Row} (hr : R∈B51Seven.injections)
    (hR : rowRealized (clear H Q) P e R) (hS : rowRealized (clear H Q) P f S) :
    B51Seven.separate R S=true := by
  have hh (i : Fin 3) : rowAt R i≠rowAt S i := by
    intro eq
    obtain ⟨hx,hy,hz,_⟩ := B51Seven.memInjections.mp hr
    have hn : rowAt R i≠0 := by
      rcases fin3_cases_b51 i with rfl|rfl|rfl
      · exact Nat.ne_of_gt (B51Seven.memAlphabet.mp hx).1
      · exact Nat.ne_of_gt (B51Seven.memAlphabet.mp hy).1
      · exact Nat.ne_of_gt (B51Seven.memAlphabet.mp hz).1
    obtain ⟨x,hx,heq⟩ := hR i hn
    obtain ⟨y,hy,heq'⟩ := hS i (eq ▸ hn)
    have heqCode : fanoCode (clear H Q) P x=fanoCode (clear H Q) P y :=
      heq.symm.trans (eq.trans heq')
    have hxy := fanoCode_inj hC hpN hlen hx.2.1 hy.2.1 heqCode
    subst y
    exact contact_separated_across_anchor hH ha he hf hne hx hy
  exact B51Seven.row_separate.mpr ⟨hh 0,hh 1,hh 2⟩
theorem exterior_group_encoded {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {P : List Nat} (hpN : P.Nodup) (hlen : P.length=7) (hP : ∀ i∈P,i<7)
    (hC : PhysicalFanoConfiguration (clear H Q)) (G : ExteriorContactGroup H (clear H Q) a) :
    ∃ A B C D : B51Seven.Row,
      A∈B51Seven.injections ∧ B∈B51Seven.injections ∧ C∈B51Seven.injections ∧ D∈B51Seven.contacts ∧
      B51Seven.separate A B=true ∧ B51Seven.separate A C=true ∧ B51Seven.separate B C=true ∧
      B51Seven.separate A D=true ∧ B51Seven.separate B D=true ∧ B51Seven.separate C D=true ∧
      rowRealized (clear H Q) P G.first A ∧ rowRealized (clear H Q) P G.second B ∧
      rowRealized (clear H Q) P G.third C ∧ rowRealized (clear H Q) P G.fourth D := by
  let U := [G.first,G.second,G.third,G.fourth]
  have hU : U.Nodup := G.group.nodup_iff.mp (List.filter_sublist.nodup hH.2.1)
  have h1 : G.first∈H.star a := G.group.symm.subset (by simp)
  have h2 : G.second∈H.star a := G.group.symm.subset (by simp)
  have h3 : G.third∈H.star a := G.group.symm.subset (by simp)
  have h4 : G.fourth∈H.star a := G.group.symm.subset (by simp)
  have hn1 := (List.nodup_cons.mp hU).1
  have hn2 := (List.nodup_cons.mp (List.nodup_cons.mp hU).2).1
  have hn3 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hU).2).2).1
  have h12 : G.first ≠ G.second := fun en=>hn1 (by simp [en])
  have h13 : G.first ≠ G.third := fun en=>hn1 (by simp [en])
  have h14 : G.first ≠ G.fourth := fun en=>hn1 (by simp [en])
  have h23 : G.second ≠ G.third := fun en=>hn2 (by simp [en])
  have h24 : G.second ≠ G.fourth := fun en=>hn2 (by simp [en])
  have h34 : G.third ≠ G.fourth := fun en=>hn3 (by simp [en])
  let hk := clear_valid hH Q
  let hs := (clear_edges_sublist H Q).subset
  obtain ⟨A,hA,hA'⟩ := full_contact_row hH hk hs hC hlen hpN hP ((SV_star_anchor_outer) ha h1) G.firstCover
  obtain ⟨B,hB,hB'⟩ := full_contact_row hH hk hs hC hlen hpN hP ((SV_star_anchor_outer) ha h2) G.secondCover
  obtain ⟨C,hC',hC''⟩ := full_contact_row hH hk hs hC hlen hpN hP ((SV_star_anchor_outer) ha h3) G.thirdCover
  obtain ⟨D,hD,hD'⟩ := single_contact_row hC hlen hP G.fourthContact
  exact ⟨A,B,C,D,hA,hB,hC',hD,
    realized_rows_separate hH ha hpN hlen hC h1 h2 h12 hA hA' hB',
    realized_rows_separate hH ha hpN hlen hC h1 h3 h13 hA hA' hC'',
    realized_rows_separate hH ha hpN hlen hC h2 h3 h23 hB hB' hC'',
    realized_rows_separate hH ha hpN hlen hC h1 h4 h14 hA hA' hD',
    realized_rows_separate hH ha hpN hlen hC h2 h4 h24 hB hB' hD',
    realized_rows_separate hH ha hpN hlen hC h3 h4 h34 hC' hC'' hD',
    hA',hB',hC'',hD'⟩
#print axioms exterior_group_encoded

def exteriorAt {H K : Hypergraph} {a : Nat} (G : ExteriorContactGroup H K a) : Fin 4 → List Nat
  | 0 => G.first
  | 1 => G.second
  | 2 => G.third
  | 3 => G.fourth
theorem exterior_colors_realized {H K : Hypergraph} {a : Nat} (G : ExteriorContactGroup H K a)
    {P : List Nat} {A B C D : B51Seven.Row}
    (hA : rowRealized K P G.first A) (hB : rowRealized K P G.second B)
    (hC : rowRealized K P G.third C) (hD : rowRealized K P G.fourth D) (i : Fin 4) :
    rowRealized K P (exteriorAt G i) (B51Seven.at4 A B C D i) := by
  rcases B51Seven.fin4_cases i with rfl|rfl|rfl|rfl
  · exact hA
  · exact hB
  · exact hC
  · exact hD
theorem exterior_rainbow_actual_contacts {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} {a : Nat} (ha : a∈Q) {P : List Nat}
    (hpN : P.Nodup) (hlen : P.length=7) (hP : ∀ i∈P,i<7)
    (hC : PhysicalFanoConfiguration (clear H Q)) (G : ExteriorContactGroup H (clear H Q) a) :
    let K := clear H Q
    ∃ i j k : Fin 4, i≠j ∧ i≠k ∧ j≠k ∧ ∃ f g d : List Nat,
      Contact K (exteriorAt G i) (sevenOutsideAt K 0) f ∧
      Contact K (exteriorAt G j) (sevenOutsideAt K 1) g ∧
      Contact K (exteriorAt G k) (sevenOutsideAt K 2) d ∧
      B51Seven.good (fanoCode K P f) (fanoCode K P g) (fanoCode K P d)=true := by
  let K := clear H Q
  obtain ⟨A,B,C,D,hA,hB,hC',hD,hab,hac,hbc,had,hbd,hcd,h1,h2,h3,h4⟩ :=
    exterior_group_encoded hH ha hpN hlen hP hC G
  obtain ⟨i,j,k,hij,hik,hjk,hGood⟩ := B51Seven.arbitrary_contact hA hB hC' hD hab hac hbc had hbd hcd
  obtain ⟨ni,nj,nk,_,_,_,_⟩ := B51Seven.good_iff.mp hGood
  obtain ⟨f,hf,hEqf⟩ := exterior_colors_realized G h1 h2 h3 h4 i 0 ni
  obtain ⟨g,hg,hEqg⟩ := exterior_colors_realized G h1 h2 h3 h4 j 1 nj
  obtain ⟨d,hd,hEqd⟩ := exterior_colors_realized G h1 h2 h3 h4 k 2 nk
  exact ⟨i,j,k,hij,hik,hjk,f,g,d,hf,hg,hd,by
    simpa only [←hEqf,←hEqg,←hEqd,rowAt] using hGood⟩
#print axioms exterior_rainbow_actual_contacts

private theorem b51Foldl_bits
    (B : Nat → Bool) (R : Nat → Nat) (W : List Nat) (m k : Nat) :
    (W.foldl (fun acc i => if B i then acc ||| (2^(R i)) else acc) m).testBit k =
      (m.testBit k || W.any (fun i=> B i && decide (R i=k))) := by
  induction W generalizing m with
  | nil => simp
  | cons i W ih =>
    rw [List.foldl_cons,ih]
    cases h : B i <;> simp [h,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_assoc]
theorem exponentPerm_bit_at {P : List Nat} (hp : P.Nodup) (hlen : P.length=7) (x : Nat)
    {i : Nat} (hi : i<7) :
    (B51SevenFano.exponentPerm P x).testBit (P[i]?.getD 7) = x.testBit i := by
  let R (i : Nat) := P[i]?.getD 7
  have hiP : i<P.length := hlen.symm ▸ hi
  have hInj (j : Nat) (hj : j∈B51SevenFano.labels) (hh : R j=R i) : j=i := by
    have hjP : j<P.length := hlen.symm ▸ List.mem_range.mp hj
    exact hp.getElem_inj.mp (by simpa only [R,List.getElem?_eq_getElem hiP,List.getElem?_eq_getElem hjP,Option.getD_some] using hh)
  unfold B51SevenFano.exponentPerm
  change (B51SevenFano.labels.foldl (fun m j => if x.testBit j then m ||| 2^(R j) else m) 0).testBit (R i)=x.testBit i
  rw [b51Foldl_bits]
  simp only [Nat.zero_testBit,Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨j,hj,hJ⟩ := List.any_eq_true.mp h
    obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp hJ
    have hh := hInj j hj (decide_eq_true_eq.mp he)
    exact hh ▸ hb
  · intro hh
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [hh]⟩
theorem exponentPerm_inj {P : List Nat} (hp : P.Nodup) (hlen : P.length=7)
    {x y : Nat} (hx : x<128) (hy : y<128)
    (he : B51SevenFano.exponentPerm P x=B51SevenFano.exponentPerm P y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<7
  · rw [← exponentPerm_bit_at hp hlen x hi,← exponentPerm_bit_at hp hlen y hi,he]
  · have hh : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hh),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hh)]
theorem every_standard_line_is_physical {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {P : List Nat} (hpN : P.Nodup) (hlen : P.length=7)
    (hs : ∀ x∈triples7 K,B51SevenFano.exponentPerm P (sevenMask K x)∈B51SevenFano.standard)
    {line : Nat} (hl : line∈B51SevenFano.standard) :
    ∃ x∈triples7 K,B51SevenFano.exponentPerm P (sevenMask K x)=line := by
  let R (x : Nat) := B51SevenFano.exponentPerm P (sevenMask K x)
  let T := (triples7 K).map R
  have hTN : T.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (List.filter_sublist.nodup hK.1)).imp_of_mem
    intro x y hx hy hne heq
    have he := exponentPerm_inj hpN hlen (sevenMask_lt K x) (sevenMask_lt K y) heq
    exact (sevenMask_injective hK hC.sevenLabels hx hy hne (hMeet x hx y hy)) he
  have hT : T⊆B51SevenFano.standard := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact hs x hx
  have hSub : line∈T := by
    apply Classical.byContradiction
    intro hn
    have hND : (line::T).Nodup := List.nodup_cons.mpr ⟨hn,hTN⟩
    have hSS : line::T⊆B51SevenFano.standard := fun _ hm =>
      (List.mem_cons.mp hm).elim (fun he=>he ▸ hl) (fun h=>hT h)
    have hB := hND.length_le_of_subset hSS
    change T.length+1≤7 at hB
    have hL : T.length=7 := by rw [List.length_map,hC.sevenTriples]
    omega
  exact List.mem_map.mp hSub
theorem standard_skew_line : ∀ x y z : Fin 8,
    B51Seven.good x.val y.val z.val=true →
    B51SevenFano.standard.any (fun l=>!(l.testBit (x.val-1)||l.testBit (y.val-1)||l.testBit (z.val-1)))=true := by
  decide +kernel
theorem fanoCode_avoid_actual {K : Hypergraph} (hK : K.Valid) (hC : PhysicalFanoConfiguration K)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {P : List Nat} (hpN : P.Nodup) (hlen : P.length=7) (hp : ∀ i∈P,i<7)
    (hs : ∀ x∈triples7 K,B51SevenFano.exponentPerm P (sevenMask K x)∈B51SevenFano.standard)
    {f g d : List Nat} (hf : f∈fanoSupport K) (hg : g∈fanoSupport K) (hd : d∈fanoSupport K)
    (hGood : B51Seven.good (fanoCode K P f) (fanoCode K P g) (fanoCode K P d)=true) :
    ∃ x∈triples7 K,x∉f ∧ x∉g ∧ x∉d := by
  have hf₇ := (B51Seven.memAlphabet.mp (fanoCode_memAlphabet hC hlen hp hf)).2
  have hg₇ := (B51Seven.memAlphabet.mp (fanoCode_memAlphabet hC hlen hp hg)).2
  have hd₇ := (B51Seven.memAlphabet.mp (fanoCode_memAlphabet hC hlen hp hd)).2
  obtain ⟨L,hL,hQ⟩ := List.any_eq_true.mp (standard_skew_line ⟨_,hf₇⟩ ⟨_,hg₇⟩ ⟨_,hd₇⟩ hGood)
  obtain ⟨x,hx,hX⟩ := every_standard_line_is_physical hK hC hMeet hpN hlen hs hL
  have hR (e : List Nat) (he : e∈fanoSupport K) (h : L.testBit (fanoCode K P e-1)=false) :
      x∉e := by
    intro heX
    have hi : (fanoSupport K).idxOf e<7 := hC.sevenLabels ▸ List.idxOf_lt_length_iff.mpr he
    rw [←hX,fanoCode,Nat.add_sub_cancel,exponentPerm_bit_at hpN hlen _ hi,
      (sevenMask_membership hC.sevenLabels he).mpr heX] at h
    contradiction
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at hQ
  exact ⟨x,hx,hR f hf hQ.1.1,hR g hg hQ.1.2,hR d hd hQ.2⟩
#print axioms fanoCode_avoid_actual
theorem original_26_rainbow_three_and_missed_forbidden {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a)
    (hg : g∈H.star a) (hLines : ([e,f,g] : List (List Nat)).Nodup)
    {x y z w : Nat} (hx : x∈(SV_outerPairPts) (clear H Q) e) (hy : y∈(SV_outerPairPts) (clear H Q) f)
    (hz : z∈(SV_outerPairPts) (clear H Q) g) (hw : w∈triples7 (clear H Q))
    (hxy : Disjoint ((clear H Q).star x) ((clear H Q).star y))
    (hxz : Disjoint ((clear H Q).star x) ((clear H Q).star z))
    (hxw : Disjoint ((clear H Q).star x) ((clear H Q).star w))
    (hyz : Disjoint ((clear H Q).star y) ((clear H Q).star z))
    (hyw : Disjoint ((clear H Q).star y) ((clear H Q).star w))
    (hzw : Disjoint ((clear H Q).star z) ((clear H Q).star w)) : False := by
  let K := clear H Q
  let hK := clear_valid hH Q
  have hxE : x∈e := ((SV_outer_point_info).mp hx).1
  have hyE : y∈f := ((SV_outer_point_info).mp hy).1
  have hzE : z∈g := ((SV_outer_point_info).mp hz).1
  have hX2 : K.degree x=2 := ((SV_outer_point_info).mp hx).2
  have hY2 : K.degree y=2 := ((SV_outer_point_info).mp hy).2
  have hZ2 : K.degree z=2 := ((SV_outer_point_info).mp hz).2
  have hW3 : K.degree w=3 := (mem_triples7.mp hw).2
  let S := x::y::z::w::Q.erase a
  let W := (Q.erase a).flatMap H.star
  let U := [e,f,g] ++ W
  let R := ((K.star x++K.star y)++K.star z)++K.star w
  have hS : S ⊆ H.vertices := by
    intro v hv
    change v∈x::y::z::w::Q.erase a at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|rfl|hv
    · exact (hH.2.2.1 e ((SV_star_iff).mp he).1).2.2 hxE
    · exact (hH.2.2.1 f ((SV_star_iff).mp hf).1).2.2 hyE
    · exact (hH.2.2.1 g ((SV_star_iff).mp hg).1).2.2 hzE
    · exact clear_vertices_subset H Q (mem_triples7.mp hw).1
    · exact (hQ.1 v (List.mem_of_mem_erase hv)).1
  have hS7 : S.length=7 := by simp [S,List.length_erase_of_mem ha,hQ4]
  have hW12 : W.length=12 := by
    unfold W
    rw [List.length_flatMap]
    have hs : ∀ b∈Q.erase a,(H.star b).length=4 :=
      fun b hb=>((SV_star_len) H b).trans (hQ.1 b (List.mem_of_mem_erase hb)).2
    rw [List.map_congr_left hs,(SV_sum_map_const),List.length_erase_of_mem ha,hQ4]
  have hR9 : R.length=9 := by simp [R,List.length_append,(SV_star_len),hX2,hY2,hZ2,hW3]
  have hRSub : R ⊆ K.edges := by
    intro v hv
    simp only [R,List.mem_append] at hv
    rcases hv with ((h|h)|h)|h <;> exact ((SV_star_iff).mp h).1
  have hOut : ∀ v∈U,v∈H.edges ∧ v∉K.edges := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact (SV_outside_line_info).mp ((SV_star_anchor_outer) ha he)
      · exact (SV_outside_line_info).mp ((SV_star_anchor_outer) ha hf)
      · exact (SV_outside_line_info).mp ((SV_star_anchor_outer) ha hg)
    · obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp h
      exact (SV_outside_line_info).mp ((SV_star_anchor_outer) (List.mem_of_mem_erase hb) hv)
  have hWn : W.Nodup := (SV_quad_stars_nodup) hH ((SV_quad_erase_packing) hQ a)
  have hUn : U.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hLines,hWn,?_⟩
    intro v hv u hu hh
    subst u
    obtain ⟨b,hb,hvb⟩ := List.mem_flatMap.mp hu
    have hbn : b≠a := (((SV_quad_packing_nodup) hQ).mem_erase_iff.mp hb).1
    have hba := (SV_quad_packing_disjoint) hQ ha (List.mem_of_mem_erase hb) (Ne.symm hbn)
    have hvA : v∈H.star a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    exact hba v ((SV_star_iff).mp hvA).1 ((SV_star_iff).mp hvA).2 ((SV_star_iff).mp hvb).2
  have hRn : R.Nodup := by
    have hs (t : Nat) : (K.star t).Nodup := List.filter_sublist.nodup hK.2.1
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hs x,hs y,?_⟩,hs z,?_⟩,hs w,?_⟩
    · intro a ha b hb h
      exact hxy a ha (h ▸ hb)
    · intro a ha b hb h
      rcases List.mem_append.mp ha with hx|hy
      · exact hxz a hx (h ▸ hb)
      · exact hyz a hy (h ▸ hb)
    · intro a ha b hb h
      simp only [List.mem_append] at ha
      rcases ha with (hx|hy)|hz
      · exact hxw a hx (h ▸ hb)
      · exact hyw a hy (h ▸ hb)
      · exact hzw a hz (h ▸ hb)
  have hC : (U++R).Nodup := List.nodup_append.mpr
    ⟨hUn,hRn,fun e he f hf hh=>(hOut e he).2 (hh ▸ hRSub hf)⟩
  have hCH : U++R ⊆ H.edges := fun e he=> (List.mem_append.mp he).elim
    (fun h=>(hOut e h).1) (fun h=>clear_edges_sublist H Q |>.subset (hRSub h))
  have hHit : ∀ b∈U++R,∃ v∈S,v∈b := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · rcases List.mem_append.mp hb with hb|hb
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl|rfl|rfl
        · exact ⟨x,by simp [S],hxE⟩
        · exact ⟨y,by simp [S],hyE⟩
        · exact ⟨z,by simp [S],hzE⟩
      · obtain ⟨v,hv,hV⟩ := List.mem_flatMap.mp hb
        exact ⟨v,by simp [S,hv],((SV_star_iff).mp hV).2⟩
    · simp only [R,List.mem_append] at hb
      rcases hb with ((h|h)|h)|h
      · exact ⟨x,by simp [S],((SV_star_iff).mp h).2⟩
      · exact ⟨y,by simp [S],((SV_star_iff).mp h).2⟩
      · exact ⟨z,by simp [S],((SV_star_iff).mp h).2⟩
      · exact ⟨w,by simp [S],((SV_star_iff).mp h).2⟩
  have hB := (SV_picked_lines_cover_bound) hH ht S hS hC hCH hHit
  have hC24 : (U++R).length=24 := by simp [U,List.length_append,hW12,hR9]
  omega


theorem pair_trace_exact {K : Hypergraph} {x : Nat} (hx : K.degree x=2)
    {u v : List Nat} (hu : u∈K.star x) (hv : v∈K.star x) (hn : u≠v)
    {f : List Nat} (hf : f∈K.star x) : f=u ∨ f=v := by
  classical
  apply Classical.byContradiction
  intro h
  have nd : ([f,u,v] : List (List Nat)).Nodup := by
    have h₁ : f≠u := fun e=>h (Or.inl e)
    have h₂ : f≠v := fun e=>h (Or.inr e)
    simp [h₁,h₂,hn]
  have sub : [f,u,v] ⊆ K.star x := by
    intro s hs
    rcases (show s=f ∨ s=u ∨ s=v by simpa using hs) with rfl|rfl|rfl <;> assumption
  have hL := nd.length_le_of_subset sub
  change 3≤(K.star x).length at hL
  rw [(SV_star_len),hx] at hL
  omega
theorem cross_trace_stars_disjoint {K : Hypergraph} {x y : Nat} {u v f g : List Nat}
    (hux : u∈K.star x) (hvY : v∈K.star y) (hfx : f∈K.star x) (hgy : g∈K.star y)
    (hx : K.degree x=2) (hy : K.degree y=2)
    (hu : u∈fanoOutside K) (hv : v∈fanoOutside K) (hf : f∈fanoSupport K) (hg : g∈fanoSupport K)
    (hUV : u≠v) (hFG : f≠g) : Disjoint (K.star x) (K.star y) := by
  have huf : u≠f := fun e=>(mem_fano_outside.mp hu).2 (e ▸ hf)
  have hvg : v≠g := fun e=>(mem_fano_outside.mp hv).2 (e ▸ hg)
  intro t ht ht'
  rcases pair_trace_exact hx hux hfx huf ht with rfl|rfl
  · rcases pair_trace_exact hy hvY hgy hvg ht' with h|h
    · exact hUV h
    · exact (mem_fano_outside.mp hu).2 (h ▸ hg)
  · rcases pair_trace_exact hy hvY hgy hvg ht' with h|h
    · exact (mem_fano_outside.mp hv).2 (h ▸ hf)
    · exact hFG h
theorem cross_trace_missed_disjoint {K : Hypergraph} {x y : Nat} {u f : List Nat}
    (hux : u∈K.star x) (hfx : f∈K.star x) (hx : K.degree x=2)
    (hu : u∈fanoOutside K) (hf : f∈fanoSupport K)
    (hy : y∈triples7 K) (hm : y∉f) : Disjoint (K.star x) (K.star y) := by
  have huf : u≠f := fun e=>(mem_fano_outside.mp hu).2 (e ▸ hf)
  intro t ht ht'
  rcases pair_trace_exact hx hux hfx huf ht with rfl|rfl
  · exact (mem_fano_outside.mp hu).2 (star_subset_fano hy ht')
  · exact hm ((SV_star_iff).mp ht').2
private theorem exteriorAt_member {H K : Hypergraph} {a : Nat} (G : ExteriorContactGroup H K a)
    (i : Fin 4) : exteriorAt G i∈H.star a := by
  apply G.group.symm.subset
  rcases B51Seven.fin4_cases i with rfl|rfl|rfl|rfl <;> simp [exteriorAt]
private theorem exteriorAt_inj {H K : Hypergraph} (hH : H.Valid) {a : Nat} (G : ExteriorContactGroup H K a)
    {i j : Fin 4} (h : exteriorAt G i=exteriorAt G j) : i=j := by
  let U := [G.first,G.second,G.third,G.fourth]
  have hN : U.Nodup := G.group.nodup_iff.mp (List.filter_sublist.nodup hH.2.1)
  have H (k : Fin 4) : U[k.val]'(by simp [U])=exteriorAt G k := by
    rcases B51Seven.fin4_cases k with rfl|rfl|rfl|rfl <;> rfl
  exact Fin.ext (hN.getElem_inj.mp ((H i).trans (h.trans (H j).symm)))
theorem original_four_seven_replayed {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q)
    (hQ4 : Q.length=4) : degreeCountOn (clear H Q) (clear H Q).vertices 3≠7 := by
  intro h7
  let K := clear H Q
  obtain ⟨hC,⟨P,hP,hpN,hR,hLabels⟩,a,ha,⟨G⟩⟩ :=
    physical_t3_seven_exterior_group hH ht hm hd hQ hQ4 h7
  obtain ⟨i,j,k,hij,hik,hjk,f,g,d,hf,hg,hD,hGood⟩ :=
    exterior_rainbow_actual_contacts hH ha hpN hP hR hC G
  obtain ⟨w,hw,hwf,hwg,hwd⟩ := fanoCode_avoid_actual (clear_valid hH Q) hC
    (fun _ hx _ hy=>residual_10_triples_intersect hH ht hm hQ hQ4 hx hy)
    hpN hP hR hLabels hf.2.1 hg.2.1 hD.2.1 hGood
  obtain ⟨_,_,_,hfg,hfd,hgd,_⟩ := B51Seven.good_iff.mp hGood
  have hfg' : f≠g := fun h=>hfg (congrArg (fanoCode K P) h)
  have hfd' : f≠d := fun h=>hfd (congrArg (fanoCode K P) h)
  have hgd' : g≠d := fun h=>hgd (congrArg (fanoCode K P) h)
  let U := sevenOutsideAt K 0
  let V := sevenOutsideAt K 1
  let W := sevenOutsideAt K 2
  have hk := clear_valid hH Q
  have hUV : U≠V := fun e=> (by decide : (0 : Fin 3)≠1) (sevenOutsideAt_inj hk hC e)
  have hUW : U≠W := fun e=> (by decide : (0 : Fin 3)≠2) (sevenOutsideAt_inj hk hC e)
  have hVW : V≠W := fun e=> (by decide : (1 : Fin 3)≠2) (sevenOutsideAt_inj hk hC e)
  obtain ⟨hu,hfF,x,hxe,hx₂,hux,hfx⟩ := hf
  obtain ⟨hv,hgF,y,hye,hy₂,hvy,hgy⟩ := hg
  obtain ⟨hzW,hdF,z,hze,hz₂,hwz,hdz⟩ := hD
  have hxy := cross_trace_stars_disjoint hux hvy hfx hgy hx₂ hy₂ hu hv hfF hgF hUV hfg'
  have hxz := cross_trace_stars_disjoint hux hwz hfx hdz hx₂ hz₂ hu hzW hfF hdF hUW hfd'
  have hyz := cross_trace_stars_disjoint hvy hwz hgy hdz hy₂ hz₂ hv hzW hgF hdF hVW hgd'
  have hxw := cross_trace_missed_disjoint hux hfx hx₂ hu hfF hw hwf
  have hyw := cross_trace_missed_disjoint hvy hgy hy₂ hv hgF hw hwg
  have hzw := cross_trace_missed_disjoint hwz hdz hz₂ hzW hdF hw hwd
  have he12 : exteriorAt G i≠exteriorAt G j := fun h=>hij (exteriorAt_inj hH G h)
  have he13 : exteriorAt G i≠exteriorAt G k := fun h=>hik (exteriorAt_inj hH G h)
  have he23 : exteriorAt G j≠exteriorAt G k := fun h=>hjk (exteriorAt_inj hH G h)
  have hLines : ([exteriorAt G i,exteriorAt G j,exteriorAt G k] : List (List Nat)).Nodup := by
    simp [he12,he13,he23]
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha
    (exteriorAt_member G i) (exteriorAt_member G j) (exteriorAt_member G k) hLines
    ((SV_outer_point_info).mpr ⟨hxe,hx₂⟩) ((SV_outer_point_info).mpr ⟨hye,hy₂⟩) ((SV_outer_point_info).mpr ⟨hze,hz₂⟩) hw
    hxy hxz hxw hyz hyw hzw
#print axioms original_26_rainbow_three_and_missed_forbidden
#print axioms original_four_seven_replayed
end ShanRankNineArithmetic.B51Geometry
