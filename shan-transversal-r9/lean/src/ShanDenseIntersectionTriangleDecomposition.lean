import ShanDenseLooseTriangleBijection

namespace ShanDenseSemantics.ExactMoment.TriangleDecomposition

def distinctTripleB {α : Type} [DecidableEq α] (p : α × α × α) : Bool :=
  decide (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)

def orderedDistinctTriples {α : Type} [DecidableEq α] (L : List α) : List (α × α × α) :=
  (cartTriple L).filter distinctTripleB

theorem mem_orderedDistinctTriples {α : Type} [DecidableEq α]
    {L : List α} {a b c : α} :
    (a,b,c) ∈ orderedDistinctTriples L ↔
      a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [orderedDistinctTriples,mem_cartTriple,distinctTripleB,and_assoc]

theorem orderedDistinctTriples_nodup {α : Type} [DecidableEq α] {L : List α}
    (hN : L.Nodup) : (orderedDistinctTriples L).Nodup :=
  (cartTriple_nodup hN).filter _

private theorem erase_eq_filter_decide_ne {α : Type} [DecidableEq α]
    {L : List α} (hN : L.Nodup) (a : α) :
    L.erase a = L.filter (fun c => decide (c ≠ a)) := by
  rw [hN.erase_eq_filter]
  apply List.filter_congr
  intro c hc
  by_cases he : c = a <;> simp [he]

private theorem without_two_len {α : Type} [DecidableEq α] {L : List α} {a b : α}
    (hN : L.Nodup) (ha : a ∈ L) (hb : b ∈ L) (hn : a ≠ b) :
    (L.filter (fun c => decide (c ≠ a ∧ c ≠ b))).length = L.length - 2 := by
  have hN' : (L.erase a).Nodup := by
    rw [hN.erase_eq_filter]; exact hN.filter _
  have hb' : b ∈ L.erase a := hN.mem_erase_iff.mpr ⟨Ne.symm hn,hb⟩
  have he : (L.erase a).erase b = L.filter (fun c => decide (c ≠ a ∧ c ≠ b)) := by
    rw [erase_eq_filter_decide_ne hN' b,erase_eq_filter_decide_ne hN a,List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca,hcb]
  rw [← he,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
  omega

private theorem filter_distinct_third_len {α : Type} [DecidableEq α]
    {L : List α} {a b : α} (hN : L.Nodup) (ha : a ∈ L) (hb : b ∈ L) :
    (L.filter (fun c => distinctTripleB (a,b,c))).length =
      if decide (b ≠ a) then L.length - 2 else 0 := by
  by_cases h : a = b
  · subst b
    simp [distinctTripleB]
  · have h' : b ≠ a := Ne.symm h
    have he : L.filter (fun c => distinctTripleB (a,b,c)) =
        L.filter (fun c => decide (c ≠ a ∧ c ≠ b)) := by
      apply List.filter_congr
      intro c hc
      simp [distinctTripleB,h,ne_comm]
    rw [he,without_two_len hN ha hb h]
    simp [h']

theorem orderedDistinctTriples_length {α : Type} [DecidableEq α] (L : List α) (hN : L.Nodup) :
    (orderedDistinctTriples L).length = L.length * (L.length-1) * (L.length-2) := by
  unfold orderedDistinctTriples cartTriple
  simp only [List.filter_flatMap,List.filter_map,List.length_flatMap,List.length_map,
    Function.comp_def]
  have hm : L.map (fun a => (L.map (fun b =>
        (L.filter (fun c => distinctTripleB (a,b,c))).length)).sum) =
      L.map (fun _ => (L.length-2) * (L.length-1)) := by
    apply List.map_congr_left
    intro a ha
    have he : L.map (fun b => (L.filter (fun c => distinctTripleB (a,b,c))).length) =
        L.map (fun b => if decide (b≠a) then L.length - 2 else 0) :=
      List.map_congr_left (fun b hb => filter_distinct_third_len hN ha hb)
    rw [he,sum_weighted_bools,List.countP_eq_length_filter,← erase_eq_filter_decide_ne hN a,
      List.length_erase_of_mem ha]
  rw [hm]
  rw [sum_map_constant_nat (fun _ _ => rfl)]
  ac_rfl

def starEdges (F : List Mask) (p : Label) : List Mask :=
  F.filter (fun e => e.testBit p.val)

def starFibers (F : List Mask) : List (Label × EdgeTriple) :=
  (List.finRange 14).flatMap fun p =>
    (orderedDistinctTriples (starEdges F p)).map (fun t => (p,t))

def concurrentEdgeTriangles (F : List Mask) : List EdgeTriple :=
  (orderedEdgeTriangles F).filter concurrentB

private theorem mem_starFibers {F : List Mask} {p : Label} {t : EdgeTriple} :
    (p,t) ∈ starFibers F ↔ t ∈ orderedDistinctTriples (starEdges F p) := by
  unfold starFibers
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    rcases he with ⟨⟩
    exact hr
  · intro h
    exact List.mem_flatMap.mpr ⟨p,List.mem_finRange p,List.mem_map.mpr ⟨t,h,rfl⟩⟩

private theorem mem_star_fiber_iff {F : List Mask} {p : Label} {a b c : Mask} :
    (p,a,b,c) ∈ starFibers F ↔
      a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ commonPoint p (a,b,c) := by
  rw [mem_starFibers, mem_orderedDistinctTriples]
  simp only [starEdges,List.mem_filter, bit,commonPoint]
  constructor
  · rintro ⟨⟨ha,hap⟩,⟨hb,hbp⟩,⟨hc,hcp⟩,hab,hac,hbc⟩
    exact ⟨ha,hb,hc,hab,hac,hbc,hap,hbp,hcp⟩
  · rintro ⟨ha,hb,hc,hab,hac,hbc,hap,hbp,hcp⟩
    exact ⟨⟨ha,hap⟩,⟨hb,hbp⟩,⟨hc,hcp⟩,hab,hac,hbc⟩

private theorem starFibers_nodup {F : List Mask} (hN : F.Nodup) : (starFibers F).Nodup := by
  unfold starFibers
  apply finite_fibers_nodup (List.nodup_finRange 14)
  · intro p hp
    apply List.pairwise_map.mpr
    exact (orderedDistinctTriples_nodup (hN.filter _)).imp
      (fun hn he => hn (congrArg Prod.snd he))
  · intro p hp q hq x hx hy
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,hf⟩ := List.mem_map.mp hy
    exact congrArg Prod.fst (he.trans hf.symm)

private theorem mem_concurrentEdgeTriangles {F : List Mask} {t : EdgeTriple} :
    t ∈ concurrentEdgeTriangles F ↔ t ∈ orderedEdgeTriangles F ∧ ∃ p, commonPoint p t := by
  simp [concurrentEdgeTriangles,concurrentB_spec]

private theorem adjacent_of_common {a b : Mask} (ha : triple a) (hn : a ≠ b) {p : Label}
    (hap : bit a p) (hbp : bit b p) : intersectionEdgeB a b = true :=
  intersectionEdgeB_eq_true.mpr ⟨hn,fun g => no_common_of_disjoint ha.1 g hap hbp⟩

theorem concurrent_triangle_count_eq_starFibers {F : List Mask}
    (hN : F.Nodup) (htr : ∀ e ∈ F, triple e) (hl : Linear F) :
    (concurrentEdgeTriangles F).length = (starFibers F).length := by
  apply finite_relation_bijection (fun (t : EdgeTriple) (s : Label × EdgeTriple) => s.2=t)
  · exact ((cartTriple_nodup hN).filter _).filter _
  · exact starFibers_nodup hN
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨he,p,hp⟩ := mem_concurrentEdgeTriangles.mp ht
    obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := mem_orderedEdgeTriangles.mp he
    exact ⟨(p,a,b,c),mem_star_fiber_iff.mpr
      ⟨ha,hb,hc,(intersectionEdgeB_eq_true.mp hab).1,(intersectionEdgeB_eq_true.mp hac).1,
        (intersectionEdgeB_eq_true.mp hbc).1,hp⟩,rfl⟩
  · rintro ⟨p,a,b,c⟩ ht
    obtain ⟨ha,hb,hc,hab,hac,hbc,hp⟩ := mem_star_fiber_iff.mp ht
    exact ⟨(a,b,c),mem_concurrentEdgeTriangles.mpr ⟨mem_orderedEdgeTriangles.mpr
      ⟨ha,hb,hc,adjacent_of_common (htr a ha) hab hp.1 hp.2.1,
       adjacent_of_common (htr a ha) hac hp.1 hp.2.2,
       adjacent_of_common (htr b hb) hbc hp.2.1 hp.2.2⟩,p,hp⟩,rfl⟩
  · rintro ⟨a,b,c⟩ ht ⟨p,t⟩ hp ⟨q,u⟩ hq he hf
    change t = (a,b,c) at he
    change u = (a,b,c) at hf
    subst t
    subst u
    obtain ⟨ha,hb,_,hab,_,_,hp⟩ := mem_star_fiber_iff.mp hp
    obtain ⟨_,_,_,_,_,_,hq⟩ := mem_star_fiber_iff.mp hq
    have hx := hl a ha b hb hab p q hp.1 hp.2.1 hq.1 hq.2.1
    subst q
    rfl
  · intro s hs t ht u hu he hf
    exact he.symm.trans hf

theorem starFibers_length {F : List Mask} (hN : F.Nodup) :
    (starFibers F).length =
      ((List.finRange 14).map (fun p => labelDegree F p *
        (labelDegree F p - 1) * (labelDegree F p - 2))).sum := by
  unfold starFibers
  simp only [List.length_flatMap,List.length_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact orderedDistinctTriples_length _ (hN.filter _)

def originalBlockTriangles (F : List Mask) : List LabelTriple :=
  (orderedUsedTriangles F).filter (originalBlockB F)

def blockFibers (F : List Mask) : List (Mask × LabelTriple) :=
  F.flatMap fun e => (orderedDistinctTriples (support e)).map (fun p => (e,p))

private theorem mem_blockFibers {F : List Mask} {e : Mask} {p : LabelTriple} :
    (e,p) ∈ blockFibers F ↔ e ∈ F ∧ p ∈ orderedDistinctTriples (support e) := by
  unfold blockFibers
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    rcases he with ⟨⟩
    exact ⟨hq,hr⟩
  · rintro ⟨he,hp⟩
    exact List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

private theorem support_nodup (e : Mask) : (support e).Nodup :=
  (List.nodup_finRange 14).filter _

private theorem blockFibers_nodup {F : List Mask} (hN : F.Nodup) :
    (blockFibers F).Nodup := by
  unfold blockFibers
  apply finite_fibers_nodup hN
  · intro e he
    apply List.pairwise_map.mpr
    exact (orderedDistinctTriples_nodup (support_nodup e)).imp
      (fun hn he => hn (congrArg Prod.snd he))
  · intro e he f hf x hx hy
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,hfq⟩ := List.mem_map.mp hy
    exact congrArg Prod.fst (heq.trans hfq.symm)

private theorem mem_originalBlockTriangles {F : List Mask} {p : LabelTriple} :
    p ∈ originalBlockTriangles F ↔ p ∈ orderedUsedTriangles F ∧ ∃ e ∈ F, onOneBlock e p := by
  simp [originalBlockTriangles,originalBlockB_spec]

theorem originalBlockTriangles_count_eq_fibers {F : List Mask} (hN : F.Nodup)
    (hl : Linear F) : (originalBlockTriangles F).length = (blockFibers F).length := by
  apply finite_relation_bijection (fun (p : LabelTriple) (s : Mask × LabelTriple) => s.2=p)
  · exact ((cartTriple_nodup (List.nodup_finRange 14)).filter _).filter _
  · exact blockFibers_nodup hN
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨hu,e,he,heX,heY,heZ⟩ := mem_originalBlockTriangles.mp hp
    obtain ⟨hxy,hxz,hyz,_,_,_⟩ := mem_orderedUsedTriangles.mp hu
    exact ⟨(e,x,y,z),mem_blockFibers.mpr ⟨he,mem_orderedDistinctTriples.mpr
      ⟨mem_support.mpr heX,mem_support.mpr heY,mem_support.mpr heZ,hxy,hxz,hyz⟩⟩,rfl⟩
  · rintro ⟨e,x,y,z⟩ hp
    obtain ⟨he,hp⟩ := mem_blockFibers.mp hp
    obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := mem_orderedDistinctTriples.mp hp
    have heX := mem_support.mp hx
    have heY := mem_support.mp hy
    have heZ := mem_support.mp hz
    exact ⟨(x,y,z),mem_originalBlockTriangles.mpr ⟨mem_orderedUsedTriangles.mpr
      ⟨hxy,hxz,hyz,pairUsedB_eq_true.mpr ⟨e,he,heX,heY⟩,
        pairUsedB_eq_true.mpr ⟨e,he,heX,heZ⟩,
        pairUsedB_eq_true.mpr ⟨e,he,heY,heZ⟩⟩,e,he,heX,heY,heZ⟩,rfl⟩
  · rintro ⟨x,y,z⟩ hp ⟨e,t⟩ ht ⟨f,u⟩ hu he hf
    change t=(x,y,z) at he
    change u=(x,y,z) at hf
    subst t
    subst u
    obtain ⟨he,ht⟩ := mem_blockFibers.mp ht
    obtain ⟨hf,hu⟩ := mem_blockFibers.mp hu
    obtain ⟨heX,heY,_,hxy,_,_⟩ := mem_orderedDistinctTriples.mp ht
    obtain ⟨hfX,hfY,_,_,_,_⟩ := mem_orderedDistinctTriples.mp hu
    have heq := edge_unique_on_pair hl he hf hxy
      (mem_support.mp heX) (mem_support.mp hfX) (mem_support.mp heY) (mem_support.mp hfY)
    subst f
    rfl
  · intro s hs p hp q hq he hf
    exact he.symm.trans hf

theorem originalBlockTriangles_length {F : List Mask} (hN : F.Nodup)
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) :
    (originalBlockTriangles F).length = 6*F.length := by
  rw [originalBlockTriangles_count_eq_fibers hN hl]
  unfold blockFibers
  simp only [List.length_flatMap,List.length_map]
  apply sum_map_constant_nat
  intro e he
  rw [orderedDistinctTriples_length _ (support_nodup e),(htr e he).2]

private theorem filter_partition_length {α : Type} (L : List α) (f : α → Bool) :
    L.length = (L.filter f).length + (L.filter fun p => !f p).length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [h] <;> omega

private def interTriWeight (a b c : Mask) : Nat :=
  if threeIntersectionsB (a,b,c) then 1 else 0

private theorem interTriWeight_swap12 (a b c : Mask) :
    interTriWeight b a c = interTriWeight a b c := by
  simp only [interTriWeight,threeIntersectionsB,intersectionEdgeB_symm b a]
  simp only [Bool.and_assoc,Bool.and_comm (intersectionEdgeB b c) (intersectionEdgeB a c)]

private theorem interTriWeight_swap23 (a b c : Mask) :
    interTriWeight a c b = interTriWeight a b c := by
  simp only [interTriWeight,threeIntersectionsB,intersectionEdgeB_symm c b]
  simp only [Bool.and_comm (intersectionEdgeB a c) (intersectionEdgeB a b)] <;> rfl

theorem orderedEdgeTriangles_length (F : List Mask) :
    (orderedEdgeTriangles F).length = 6*(intersectionTriangles F).length := by
  open IncidenceMoment in
  have h := ordered_sum_eq_six_increasing F interTriWeight interTriWeight_swap12 interTriWeight_swap23
  open IncidenceMoment in
  have he : tripleSum F (orderedWeight interTriWeight) = (orderedEdgeTriangles F).length := by
    have hord : orderedWeight interTriWeight = interTriWeight := by
      funext a b c
      by_cases ht : threeIntersectionsB (a,b,c) = true
      · have hm : (intersectionEdgeB a b && intersectionEdgeB a c) = true ∧
            intersectionEdgeB b c = true := Bool.and_eq_true_iff.mp ht
        obtain ⟨hab,hac⟩ := Bool.and_eq_true_iff.mp hm.1
        have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
          ⟨(intersectionEdgeB_eq_true.mp hab).1,(intersectionEdgeB_eq_true.mp hac).1,
            (intersectionEdgeB_eq_true.mp hm.2).1⟩
        simp [orderedWeight,hne]
      · have hf : threeIntersectionsB (a,b,c) = false := Bool.eq_false_iff.mpr ht
        simp [orderedWeight,interTriWeight,hf]
    rw [hord]
    unfold tripleSum orderedEdgeTriangles cartTriple
    simp only [List.filter_flatMap,List.filter_map,List.length_flatMap,List.length_map,
      Function.comp_def,interTriWeight,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter]
  rw [he] at h
  simpa [interTriWeight,intersectionTriangles,sum_weighted_bools,List.countP_eq_length_filter] using h

/-- Exact ordered version of
    T_intersection = sum_p choose(d_p,3) + T_used - m.
    The original-block contribution is explicitly removed in all six orders. -/
theorem actual_intersection_triangles_star_used_decomposition {F : List Mask}
    (hN : F.Nodup) (htr : ∀ e ∈ F, triple e) (hl : Linear F) :
    6*(intersectionTriangles F).length + 6*F.length =
      ((List.finRange 14).map (fun p => labelDegree F p *
         (labelDegree F p - 1) * (labelDegree F p - 2))).sum +
      (orderedUsedTriangles F).length := by
  have he : (orderedEdgeTriangles F).length =
      (concurrentEdgeTriangles F).length + (looseEdgeTriangles F).length :=
    filter_partition_length _ _
  have hu : (orderedUsedTriangles F).length =
      (originalBlockTriangles F).length + (looseUsedTriangles F).length :=
    filter_partition_length _ _
  rw [orderedEdgeTriangles_length F,concurrent_triangle_count_eq_starFibers hN htr hl,
    starFibers_length hN,loose_triangle_count_eq hN htr hl] at he
  rw [originalBlockTriangles_length hN htr hl] at hu
  omega

#print axioms concurrent_triangle_count_eq_starFibers
#print axioms starFibers_length
#print axioms originalBlockTriangles_length
#print axioms actual_intersection_triangles_star_used_decomposition
end ShanDenseSemantics.ExactMoment.TriangleDecomposition

