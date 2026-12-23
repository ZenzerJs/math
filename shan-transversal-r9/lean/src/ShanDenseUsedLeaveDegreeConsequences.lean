import ShanDenseUsedLeaveCanonicalComplement

namespace ShanDenseSemantics.ExactMoment.LabelComplement

private theorem cast_nat_map_sum {α : Type} (L : List α) (f : α → Nat) :
    ((L.map f).sum : Int) = (L.map (fun a => (f a : Int))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [Int.natCast_add,ih]

private theorem sum_affine_int {α : Type} (L : List α) (f g : α → Int)
    (u v w : Int) :
    (L.map (fun x => u - v*f x + w*g x)).sum =
      u * (L.length : Int) - v*(L.map f).sum + w*(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih,
      Int.mul_add,Int.mul_one]
    omega

theorem actual_label_degree_sum (F : List Mask) (htr : ∀ e ∈ F, triple e) :
    (labels.map (labelDegree F)).sum = 3*F.length := by
  unfold labels
  rw [incidence_transpose]
  apply sum_map_constant_nat
  exact fun e he => (htr e he).2

private theorem leaveDegree_cast_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup)
    (p : Label) : (leaveDegree F p : Int) = 13 - 2*(labelDegree F p : Int) := by
  have hd := ambient_degree_le_six htr hl hN p
  have hb : 2*labelDegree F p ≤ 13 := by omega
  rw [leaveDegree_eq htr hl hN p,Int.ofNat_sub hb,Int.natCast_mul]
  rfl

private theorem leave_degree_positive_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup)
    (p : Label) : 1 ≤ leaveDegree F p := by
  have hd := ambient_degree_le_six htr hl hN p
  rw [leaveDegree_eq htr hl hN p]
  omega

private theorem leave_wedge_poly (x : Int) :
    (13-2*x)*(12-2*x) = 156-50*x+4*x^2 := by
  have hA : 13*(2*x) = 26*x := by rw [← Int.mul_assoc]; rfl
  have hB : (2*x)*12 = 24*x := by
    calc
      _ = (2*12)*x := by ac_rfl
      _ = _ := rfl
  have hC : (2*x)*(2*x) = 4*x^2 := by
    rw [Int.pow_succ,Int.pow_one]
    calc
      _ = (2*2)*(x*x) := by ac_rfl
      _ = _ := rfl
  have hD : 50*x = 26*x+24*x := by rw [← Int.add_mul]; rfl
  simp only [Int.sub_mul,Int.mul_sub,hA,hB,hC,show (13:Int)*12=156 by decide]
  omega

private theorem leave_wedge_cast_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup)
    (p : Label) : ((leaveDegree F p * (leaveDegree F p - 1) : Nat) : Int) =
        156 - 50*(labelDegree F p : Int) + 4*(labelDegree F p : Int)^2 := by
  rw [Int.natCast_mul,Int.ofNat_sub (leave_degree_positive_actual htr hl hN p),
    leaveDegree_cast_actual htr hl hN p]
  have he : (13 - 2*(labelDegree F p : Int) - (1 : Int)) =
      12 - 2*(labelDegree F p : Int) := by omega
  change (13 - 2*(labelDegree F p : Int)) * (13 - 2*(labelDegree F p : Int) - 1) = _
  rw [he,leave_wedge_poly]

theorem orderedLeaveEdgeCount_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup) :
    (orderedLeaveEdgeCount F : Int) = 182 - 6*(F.length : Int) := by
  have hs : (labels.map (fun p => (labelDegree F p : Int))).sum = 3*(F.length : Int) := by
    rw [← cast_nat_map_sum,actual_label_degree_sum F htr,Int.natCast_mul]
    rfl
  unfold orderedLeaveEdgeCount
  rw [cast_nat_map_sum]
  have hF : labels.map (fun p => (leaveDegree F p : Int)) =
      labels.map (fun p => 13 - 2*(labelDegree F p : Int) + 0*(0 : Int)) := by
    apply List.map_congr_left
    intro p hp
    simpa only [Int.zero_mul,Int.add_zero] using leaveDegree_cast_actual htr hl hN p
  rw [hF,sum_affine_int,hs]
  change 13*14 - 2*(3*(F.length : Int)) + 0*(labels.map fun _ => (0 : Int)).sum = _
  omega

theorem orderedLeaveWedgeCount_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup) :
    (orderedLeaveWedgeCount F : Int) =
      2184 - 150*(F.length : Int) + 4*(degreeSquareSum F : Int) := by
  have hs : (labels.map (fun p => (labelDegree F p : Int))).sum = 3*(F.length : Int) := by
    rw [← cast_nat_map_sum,actual_label_degree_sum F htr,Int.natCast_mul]
    rfl
  have hs2 : (labels.map (fun p => (labelDegree F p : Int)^2)).sum = (degreeSquareSum F : Int) := by
    unfold degreeSquareSum
    rw [cast_nat_map_sum]
    simp only [Int.natCast_pow,labels]
  unfold orderedLeaveWedgeCount
  rw [cast_nat_map_sum]
  have hF : labels.map (fun p => ((leaveDegree F p * (leaveDegree F p - 1) : Nat) : Int)) =
      labels.map (fun p => 156 - 50*(labelDegree F p : Int) + 4*(labelDegree F p : Int)^2) :=
    List.map_congr_left (fun p hp => leave_wedge_cast_actual htr hl hN p)
  rw [hF,sum_affine_int,hs,hs2]
  change 156*14 - 50*(3*(F.length : Int)) + 4*(degreeSquareSum F : Int) = _
  omega

/-- Sized used/leave complement for the 14 actual labels. No weighted
    leave-pair product or final signed remainder formula is used. -/
theorem orderedUsedTriangles_actual {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup) :
    ((TriangleDecomposition.orderedUsedTriangles F).length : Int) =
      2184 - 234*(F.length : Int) + 12*(degreeSquareSum F : Int) -
        6*(leaveTriangles F : Int) := by
  rw [orderedUsedTriangles_eq_leaveCounts,orderedLeaveEdgeCount_actual htr hl hN,
    orderedLeaveWedgeCount_actual htr hl hN]
  omega

#print axioms actual_label_degree_sum
#print axioms orderedLeaveEdgeCount_actual
#print axioms orderedLeaveWedgeCount_actual
#print axioms orderedUsedTriangles_actual
end ShanDenseSemantics.ExactMoment.LabelComplement

