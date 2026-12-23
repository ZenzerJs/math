import ShanDenseDisjointTriangleScore

namespace ShanDenseSemantics
namespace ExactMoment

/-- Edge-intersection adjacency on the finite vertex list of hyperedges. The
    distinctness guard makes this a simple graph before any triple hypotheses. -/
def intersectionEdgeB (a b : Mask) : Bool :=
  decide (a ≠ b) && !disjointB a b

theorem intersectionEdgeB_eq_true {a b : Mask} :
    intersectionEdgeB a b = true ↔ a ≠ b ∧ ¬disjoint a b := by
  simp [intersectionEdgeB,Bool.eq_false_iff,disjointB_eq_true]

theorem intersectionEdgeB_irrefl (a : Mask) : intersectionEdgeB a a = false := by
  simp [intersectionEdgeB]

theorem intersectionEdgeB_symm (a b : Mask) :
    intersectionEdgeB a b = intersectionEdgeB b a := by
  simp [intersectionEdgeB,ne_comm,disjointB,Nat.and_comm]

/-- The increasing orientation counts each set of three distinct vertices
    once when the ambient edge list has no repetitions. -/
def increasingEdgeTriples (F : List Mask) : List (Mask × Mask × Mask) :=
  F.flatMap fun a => F.flatMap fun b =>
    (F.filter (fun c => decide (a < b) && decide (b < c))).map (fun c => (a,b,c))

theorem mem_increasingEdgeTriples {F : List Mask} {a b c : Mask} :
    (a,b,c) ∈ increasingEdgeTriples F ↔ a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a < b ∧ b < c := by
  unfold increasingEdgeTriples
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    rcases he with ⟨⟩
    obtain ⟨hz,hp⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    exact ⟨hx,hy,hz,hp.1,hp.2⟩
  · rintro ⟨ha,hb,hc,hab,hbc⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,
      List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simp [hab,hbc]⟩,rfl⟩⟩⟩

def noIntersectionB (p : Mask × Mask × Mask) : Bool :=
  !intersectionEdgeB p.1 p.2.1 && !intersectionEdgeB p.1 p.2.2 &&
    !intersectionEdgeB p.2.1 p.2.2

def threeIntersectionsB (p : Mask × Mask × Mask) : Bool :=
  intersectionEdgeB p.1 p.2.1 && intersectionEdgeB p.1 p.2.2 &&
    intersectionEdgeB p.2.1 p.2.2

def intersectionTriangles (F : List Mask) : List (Mask × Mask × Mask) :=
  (increasingEdgeTriples F).filter threeIntersectionsB

private def indicator (b : Bool) : Nat := if b then 1 else 0

def edgesOnTriple (p : Mask × Mask × Mask) : Nat :=
  indicator (intersectionEdgeB p.1 p.2.1) +
    indicator (intersectionEdgeB p.1 p.2.2) +
    indicator (intersectionEdgeB p.2.1 p.2.2)

def wedgesOnTriple (p : Mask × Mask × Mask) : Nat :=
  let ab := intersectionEdgeB p.1 p.2.1
  let ac := intersectionEdgeB p.1 p.2.2
  let bc := intersectionEdgeB p.2.1 p.2.2
  indicator (ab && ac) + indicator (ab && bc) + indicator (ac && bc)

/-- Total multiplicity of graph edges across the oriented triples. -/
def intersectionTripleEdgeIncidences (F : List Mask) : Nat :=
  ((increasingEdgeTriples F).map edgesOnTriple).sum

/-- Total multiplicity of graph wedges across the oriented triples. -/
def intersectionTripleWedgeIncidences (F : List Mask) : Nat :=
  ((increasingEdgeTriples F).map wedgesOnTriple).sum

private theorem noIntersection_increasing (a b c : Nat) :
    (noIntersectionB (a,b,c) && (decide (a < b) && decide (b < c))) =
      increasingTripleB a b c := by
  by_cases hab : a < b
  · by_cases hbc : b < c
    · have hnab : a ≠ b := by omega
      have hnac : a ≠ c := by omega
      have hnbc : b ≠ c := by omega
      simp [noIntersectionB,intersectionEdgeB,increasingTripleB,pairwiseDisjointB,
         hab,hbc,hnab,hnac,hnbc]
    · simp [hbc,increasingTripleB]
  · simp [hab,increasingTripleB]

theorem complement_triangles_eq_disjoint_triples (F : List Mask) :
    (increasingEdgeTriples F).filter noIntersectionB = unorderedDisjointTriples F := by
  unfold increasingEdgeTriples unorderedDisjointTriples
  simp only [List.filter_flatMap,List.filter_map,List.filter_filter,Function.comp_apply]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  apply List.filter_congr
  intro c _
  exact noIntersection_increasing a b c

private theorem inclusion_exclusion_three_bits (p q r : Bool) :
    indicator (!p && !q && !r) + (indicator p + indicator q + indicator r) +
       indicator (p && q && r) =
     1 + (indicator (p && q) + indicator (p && r) + indicator (q && r)) := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem inclusion_exclusion_each_triple (x : Mask × Mask × Mask) :
    indicator (noIntersectionB x) + edgesOnTriple x + indicator (threeIntersectionsB x) =
      1 + wedgesOnTriple x :=
  inclusion_exclusion_three_bits (intersectionEdgeB x.1 x.2.1)
    (intersectionEdgeB x.1 x.2.2) (intersectionEdgeB x.2.1 x.2.2)

private theorem indicator_sum_filter {α : Type} (L : List α) (f : α → Bool) :
    (L.map (fun x => indicator (f x))).sum = (L.filter f).length := by
  simp only [indicator,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter]

private theorem sum_one_nat {α : Type} (L : List α) :
    (L.map (fun _ => (1 : Nat))).sum = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih,Nat.add_comm]

/-- Exact finite complement inclusion-exclusion. Both triangle counts and
    both incidence totals use the same explicit increasing orientation. -/
theorem actual_intersection_complement_triangle_identity (F : List Mask) :
    (unorderedDisjointTriples F).length + intersectionTripleEdgeIncidences F +
        (intersectionTriangles F).length =
      (increasingEdgeTriples F).length + intersectionTripleWedgeIncidences F := by
  let L := increasingEdgeTriples F
  have hL : (L.map (fun x => indicator (noIntersectionB x) + edgesOnTriple x +
        indicator (threeIntersectionsB x))).sum =
      (L.map (fun x => 1 + wedgesOnTriple x)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun x _ => inclusion_exclusion_each_triple x)
  have hOne : (L.map (fun _ => (1 : Nat))).sum = L.length := by
    exact sum_one_nat L
  change (unorderedDisjointTriples F).length + (L.map edgesOnTriple).sum +
          (L.filter threeIntersectionsB).length = L.length + (L.map wedgesOnTriple).sum
  rw [← complement_triangles_eq_disjoint_triples]
  change (L.filter noIntersectionB).length + (L.map edgesOnTriple).sum +
          (L.filter threeIntersectionsB).length = L.length + (L.map wedgesOnTriple).sum
  simpa only [sum_map_add_nat_moment,indicator_sum_filter,hOne] using hL

/-- Signed form; each count is cast separately before subtraction. -/
theorem actual_intersection_complement_triangle_signed (F : List Mask) :
    ((unorderedDisjointTriples F).length : Int) =
      (increasingEdgeTriples F).length - (intersectionTripleEdgeIncidences F : Int) +
        intersectionTripleWedgeIncidences F - (intersectionTriangles F).length := by
  have h := actual_intersection_complement_triangle_identity F
  omega

#print axioms mem_increasingEdgeTriples
#print axioms complement_triangles_eq_disjoint_triples
#print axioms actual_intersection_complement_triangle_identity
#print axioms actual_intersection_complement_triangle_signed
end ExactMoment
end ShanDenseSemantics

