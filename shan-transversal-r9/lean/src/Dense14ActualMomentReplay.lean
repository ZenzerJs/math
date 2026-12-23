import ShanDenseActualMomentCounts
import ShanDenseExactMomentScalar
import ShanDenseWeightedIntersectionWedge
import ShanDenseTriangleCorrections

namespace ShanDenseSemantics.ExactMoment.PaschMomentReplay
set_option maxHeartbeats 1800000

abbrev PhysicalSignedMoment (F : List Mask) : Prop :=
  2*remainderScore F =
    scaledMomentBase F.length (degreeProfileCount F 4) (degreeProfileCount F 5)
      (degreeProfileCount F 6) + 3*(leaveEnergy F : Int)+6*(leaveTriangles F : Int)
open ActualAssembly IncidenceMoment LabelComplement TriangleDecomposition

private def labels14 : List Label := List.finRange 14

private def labelPairSum (f : Label → Label → Int) : Int :=
  (labels14.map (fun p => (labels14.map (f p)).sum)).sum

private theorem int_sum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    (A.map (fun a => (B.map (f a)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  have hs (L : List β) (g k : β → Int) :
      (L.map (fun t => g t+k t)).sum = (L.map g).sum+(L.map k).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction A with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction B with
    | nil => rfl
    | cons b bs ih => simpa using ih
  | cons a A ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,hs]

private theorem labelPairSum_add (f g : Label → Label → Int) :
    labelPairSum (fun p q => f p q + g p q) = labelPairSum f + labelPairSum g := by
  have hs (L : List Label) (r s : Label → Int) :
      (L.map (fun t => r t+s t)).sum = (L.map r).sum+(L.map s).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  simp only [labelPairSum,hs]

private def increasingLeaveProduct (F : List Mask) (p q : Label) : Int :=
  if p.val < q.val ∧ q ∈ leaveNeighbors F p then
    (labelDegree F p : Int)*(labelDegree F q : Int) else 0

/-- The increasing-label orientation of the ordered leave products, for
    matching the scalar interface's unordered W. -/
def leaveProductW (F : List Mask) : Int :=
  labelPairSum (increasingLeaveProduct F)

theorem orderedLeaveDegreeProducts_eq_twice_W (F : List Mask) :
    orderedLeaveDegreeProducts F = 2*leaveProductW F := by
  change labelPairSum (fun p q => if decide (q ∈ leaveNeighbors F p) then
    (labelDegree F p : Int)*(labelDegree F q : Int) else 0) = _
  have he : (fun p q => if decide (q ∈ leaveNeighbors F p) then
      (labelDegree F p : Int)*(labelDegree F q : Int) else 0) =
    (fun p q => increasingLeaveProduct F p q + increasingLeaveProduct F q p) := by
    funext p q
    rcases Nat.lt_trichotomy p.val q.val with hl | he | hr
    · have hnot : ¬ q.val < p.val := by omega
      simp [increasingLeaveProduct,hl,hnot]
    · have hpq : p=q := Fin.ext he
      subst q
      simp [increasingLeaveProduct,mem_leaveNeighbors]
    · have hnot : ¬ p.val < q.val := by omega
      simp [increasingLeaveProduct,hnot,hr,← leave_adj_symm (H:=F) (p:=p) (q:=q),
        Int.mul_comm]
  rw [he,labelPairSum_add]
  have hswap : labelPairSum (fun p q => increasingLeaveProduct F q p) =
      labelPairSum (increasingLeaveProduct F) :=
    int_sum_swap labels14 labels14 (fun p q => increasingLeaveProduct F q p)
  rw [hswap]
  unfold leaveProductW
  omega

private theorem nat_sum_cast {α : Type} (L : List α) (f : α → Nat) :
    ((L.map f).sum : Int) = (L.map (fun a => (f a : Int))).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [Int.natCast_add,ih]

private theorem degreeSquare_cast (F : List Mask) :
    ((labels14.map (fun p => (labelDegree F p : Int)^2)).sum) =
      (degreeSquareSum F : Int) := by
  unfold degreeSquareSum
  rw [nat_sum_cast]
  simp only [Int.natCast_pow,labels14]

private theorem profile_power_nat {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) (hmin : MinDegree F) (k : Nat) :
    (labels14.map (fun p => labelDegree F p ^ k)).sum =
      4^k*degreeProfileCount F 4 + 5^k*degreeProfileCount F 5 + 6^k*degreeProfileCount F 6 := by
  have hdec (p : Label) : labelDegree F p = 4 ∨ labelDegree F p = 5 ∨ labelDegree F p = 6 := by
    have hL : 4 ≤ labelDegree F p := hmin p
    have hU : labelDegree F p ≤ 6 := ambient_degree_le_six htr hl hN p
    omega
  have hm : labels14.map (fun p => labelDegree F p ^ k) =
      labels14.map (fun p => (if labelDegree F p == 4 then 4^k else 0) +
        (if labelDegree F p == 5 then 5^k else 0) +
        (if labelDegree F p == 6 then 6^k else 0)) := by
    apply List.map_congr_left
    intro p hp
    rcases hdec p with h|h|h <;> simp [h]
  rw [hm,sum_map_add_nat_moment,sum_map_add_nat_moment,
    sum_weighted_bools,sum_weighted_bools,sum_weighted_bools]
  rfl

private theorem scaled_profile_actual {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) (hmin : MinDegree F) :
    scaledMomentBase F.length (degreeProfileCount F 4) (degreeProfileCount F 5)
      (degreeProfileCount F 6) =
    (F.length : Int)^3 + 30*(F.length : Int)^2 + 248*(F.length : Int)
      - (3*(F.length : Int)+63)*(degreeSquareSum F : Int) + 8*degreeCubeSumInt F - 2184 := by
  have h2 := congrArg (fun n : Nat => (n : Int)) (profile_power_nat htr hl hN hmin 2)
  have h3 := congrArg (fun n : Nat => (n : Int)) (profile_power_nat htr hl hN hmin 3)
  have hS2 : (degreeSquareSum F : Int) =
      16*(degreeProfileCount F 4 : Int) + 25*(degreeProfileCount F 5 : Int) +
        36*(degreeProfileCount F 6 : Int) := by
    simpa only [Int.natCast_add,Int.natCast_mul,degreeSquareSum,labels14,
      show ((4^2 : Nat) : Int) = 16 by decide,
      show ((5^2 : Nat) : Int) = 25 by decide,
      show ((6^2 : Nat) : Int) = 36 by decide] using h2
  have hS3 : degreeCubeSumInt F =
      64*(degreeProfileCount F 4 : Int) + 125*(degreeProfileCount F 5 : Int) +
        216*(degreeProfileCount F 6 : Int) := by
    rw [nat_sum_cast] at h3
    simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,degreeCubeSumInt,labels14,
      show (((4 : Nat) : Int)^3) = 64 by decide,
      show (((5 : Nat) : Int)^3) = 125 by decide,
      show (((6 : Nat) : Int)^3) = 216 by decide] using h3
  have hprof := (ambient_degree_profile htr hl hN hmin).2
  have hd : 4*(degreeProfileCount F 4 : Int) + 5*(degreeProfileCount F 5 : Int) +
      6*(degreeProfileCount F 6 : Int) = 3*(F.length : Int) := by omega
  rw [hS2,hS3]
  unfold scaledMomentBase
  grind

/-- The precise weighted-wedge interface. This abbreviation supplies no
    certificate by itself; the checked wedge module proves its value. -/
abbrev ActualWeightedWedge (F : List Mask) : Prop :=
  ((F.map (fun a => intersectionDegree F a*(intersectionDegree F a-1))).sum : Int) =
    degreeCubeSumInt F + 9*(F.length : Int)^2 - 8*(degreeSquareSum F : Int) -
      orderedLeaveDegreeProducts F + 12*(F.length : Int)

theorem actual_signed_moment_of_weighted_wedge {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup) (hmin : MinDegree F)
    (hWedge : ActualWeightedWedge F) : PhysicalSignedMoment F := by
  let m : Int := F.length
  let S2 : Int := degreeSquareSum F
  let S3 : Int := degreeCubeSumInt F
  let W : Int := leaveProductW F
  let E : Int := leaveEnergy F
  let T : Int := leaveTriangles F
  let P : Int := (disjointPairs F).length
  let D : Int := (unorderedDisjointTriples F).length
  let A : Int := (increasingEdgeTriples F).length
  let I : Int := intersectionTripleEdgeIncidences F
  let J : Int := (intersectionTriangles F).length
  let K : Int := intersectionTripleWedgeIncidences F
  -- The checked ordered used count is six times this integer witness.
  let U : Int := 364 - 39*m + 2*S2 - T
  have hProf := ambient_degree_profile htr hl hN hmin
  have hm2 : 2 ≤ F.length := by omega
  have hscore : 2*remainderScore F = 6*(D-P) :=
    twice_remainderScore_eq_six_disjointTriangle_defect F htr
  have hpair : 2*P + S2 = m^2+2*m := by
    have hn := congrArg (fun z : Nat => (z : Int)) (actual_disjoint_pairs_moment htr hl hN)
    simp only [Int.natCast_add,Int.natCast_mul] at hn
    change 2*P+S2 = m*(m+2) at hn
    rw [hn]
    grind
  have hall : 6*A = m^3-3*m^2+2*m := all_triples_int hN hm2
  have hc : D+I+J = A+K := by
    have hh := actual_intersection_complement_triangle_identity F
    change ((unorderedDisjointTriples F).length : Int) + _ + _ = _ + _
    omega
  have hi : 2*I = (m-2)*(S2-3*m) := intersectionEdgeIncidences_twice_int hN htr hl hm2
  have huOrdered : ((orderedUsedTriangles F).length : Int) = 6*U := by
    rw [orderedUsedTriangles_actual htr hl hN]
    unfold U m S2 T
    omega
  have hj : 6*J = S3-3*S2+6*U := by
    have hj := intersection_triangle_int htr hl hN hmin
    rw [huOrdered] at hj
    exact hj
  have hu : 6*U = 2184-234*m+12*S2-6*T := by
    unfold U
    omega
  have hw : orderedLeaveDegreeProducts F = 2*W := orderedLeaveDegreeProducts_eq_twice_W F
  have he : 2*W = 13*S2-2*S3-E := by
    have hh := orderedLeaveDegreeProducts_eq F htr hl hN
    change orderedLeaveDegreeProducts F =
      13*(labels14.map (fun p => (labelDegree F p : Int)^2)).sum - 2*S3 - E at hh
    rw [degreeSquare_cast F,hw] at hh
    exact hh
  have hk : 2*K = S3+9*m^2-8*S2-2*W+12*m := by
    have hn := congrArg (fun z : Nat => (z : Int)) (intersectionTripleWedgeIncidences_double F hN)
    simp only [Int.natCast_mul] at hn
    change 2*K = _ at hn
    rw [hn,hWedge,hw]
  have hs := signed_moment_scalar m S2 S3 W E T (remainderScore F) P D A I J K U
    hscore hpair hall hc hi hk hj hu he
  unfold PhysicalSignedMoment
  rw [hs,scaled_profile_actual htr hl hN hmin]

/-- The actual signed moment under only the displayed triple-system
    hypotheses, using the independently checked weighted wedge theorem. -/
theorem actual_signed_moment {F : List Mask}
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hN : F.Nodup) (hmin : MinDegree F) :
    PhysicalSignedMoment F :=
  actual_signed_moment_of_weighted_wedge htr hl hN hmin
    (WeightedWedge.orderedIntersectionWedge_actual F htr hl hN)

#print axioms orderedLeaveDegreeProducts_eq_twice_W
#print axioms actual_signed_moment_of_weighted_wedge
#print axioms actual_signed_moment
end ShanDenseSemantics.ExactMoment.PaschMomentReplay

