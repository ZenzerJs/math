import B51ThreePhysicalHoleCap
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49

private theorem map_sum_zero {α : Type} {f : α → Nat} {l : List α}
    (h : (l.map f).sum = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · exact ih (by omega) x hm

private theorem map_sum_one {α : Type} {f : α → Nat} {l : List α}
    (h : (l.map f).sum = 1) :
    ∃ w∈l, f w = 1 ∧ ∀ z∈l, z≠w → f z=0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases ha : f a=0
    · obtain ⟨w,hw,h1,h0⟩ := ih (by omega)
      refine ⟨w,List.mem_cons_of_mem _ hw,h1,?_⟩
      intro z hz hn
      rcases List.mem_cons.mp hz with rfl|hm
      · exact ha
      · exact h0 _ hm hn
    · refine ⟨a,by simp,by omega,?_⟩
      intro z hz hn
      rcases List.mem_cons.mp hz with hh|hm
      · exact False.elim (hn hh)
      · exact map_sum_zero (by omega : (l.map f).sum=0) _ hm

/-- All eight misses on four length-four matching lines consume eight of
  nine available degree-three incidences. Exactly one residual edge has
  one unit of slack; the other nine are exactly saturated. No residual
  common/loose normalization or numeric hypothesis is required. -/
theorem actual_unique_defective_edge
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ w∈K.edges,
      degreeCountOn K w 3=(anchorHoleLines H K a w).length+1 ∧
      ∀ z∈K.edges,z≠w → degreeCountOn K z 3=(anchorHoleLines H K a z).length := by
  let K := clear H Q
  let Z := H.star a
  let d (w : List Nat) := degreeCountOn K w 3
  let holes (w : List Nat) := (anchorHoleLines H K a w).length
  let slack (w : List Nat) := d w - holes w
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hCap (w : List Nat) (hw : w∈K.edges) : holes w ≤ d w :=
    lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hw
  have hZ : Z.length=4 := ((b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len) H a).trans (hQ.1 a ha).2
  have hPoint (e : List Nat) (he : e∈Z) : (physicalHoleList K e).length=2 := by
    have hh := (physicalHole_label_count hH hK (clear_edges_sublist H Q).subset
      ((b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer) ha he)).trans hmK
    rw [h4 e he] at hh
    exact Nat.add_right_cancel (show (physicalHoleList K e).length+8=2+8 from hh)
  have hHoles : (K.edges.map holes).sum = 8 := by
    change (K.edges.map (fun w=>(anchorHoleLines H K a w).length)).sum = 8
    rw [←anchor_hole_count_transpose, List.map_congr_left hPoint,
      b51Priv% ShanRankNineArithmetic.sum_map_const,hZ]
  have ht3 : (pointsAtDegree K 3).length=3 := by
    simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using h3
  have hLoad : (K.edges.map d).sum=9 := by
    change (K.edges.map (fun w=>degreeCountOn K w 3)).sum=9
    rw [degree_count_sum_total hK 3 (by decide),ht3]
  have heq (w : List Nat) (hw : w∈K.edges) : d w = slack w + holes w := by
    exact (Nat.sub_add_cancel (hCap w hw)).symm
  have hh := congrArg List.sum (List.map_congr_left heq)
  rw [b51Priv% ShanRankNineArithmetic.sum_map_add,hLoad,hHoles] at hh
  obtain ⟨w,hw,h1,h0⟩ := map_sum_one (show (K.edges.map slack).sum=1 by omega)
  refine ⟨w,hw,?_,?_⟩
  · have hd := heq w hw
    change d w=holes w+1
    omega
  · intro z hz hne
    exact (heq _ hz).trans (by rw [h0 z hz hne,Nat.zero_add])

#print axioms actual_unique_defective_edge
end ShanRankNineArithmetic.B51Geometry.Four4444
