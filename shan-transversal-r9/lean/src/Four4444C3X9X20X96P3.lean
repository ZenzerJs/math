import Four4444C3X9X20X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc3 : List Nat := [129,18,260,520]
def q3ac9 : List (List Nat) := [[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,272,576],[34,132,528,320],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288]]
theorem q3ac9_eq : (opts9.filter (looseApart sc3)) = q3ac9 := by decide +kernel
def q3ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[68,40,144,768],[68,40,272,640],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[132,40,80,768],[132,40,272,576],[132,40,528,320],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q3ac3_eq : (opts3.filter (looseApart sc3)) = q3ac3 := by decide +kernel
private theorem q3fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q3n0 : List Nat := [257,10,160,576]
def q3n0c9 : List (List Nat) := [[258,20,544,192],[258,516,48,192]]
theorem q3n0c9_eq : shortlistM 9 sc3 q3n0 = q3n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n0c3 : List (List Nat) := [[12,48,192,768],[20,40,192,768],[20,72,544,384],[20,264,544,192],[68,136,48,768],[132,72,48,768],[516,72,48,384],[516,264,48,192]]
theorem q3n0c3_eq : shortlistM 3 sc3 q3n0 = q3n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n0_ok : split4 9 3 sc3 q3n0=true := by
  unfold split4; rw [q3n0c3_eq,q3n0c9_eq]; decide +kernel
def q3n1 : List Nat := [257,10,544,192]
def q3n1c9 : List (List Nat) := [[258,20,160,576],[258,516,80,160]]
theorem q3n1c9_eq : shortlistM 9 sc3 q3n1 = q3n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n1c3 : List (List Nat) := [[12,80,160,768],[20,40,576,384],[20,72,160,768],[20,264,160,576],[36,136,80,768],[132,40,80,768],[516,40,80,384],[516,264,80,160]]
theorem q3n1c3_eq : shortlistM 3 sc3 q3n1 = q3n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n1_ok : split4 9 3 sc3 q3n1=true := by
  unfold split4; rw [q3n1c3_eq,q3n1c9_eq]; decide +kernel
def q3n2 : List Nat := [257,34,72,640]
def q3n2c9 : List (List Nat) := [[130,20,544,320],[130,36,80,768],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,516,48,320],[130,516,80,288],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,516,80,160],[514,20,160,320],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288]]
theorem q3n2c9_eq : shortlistM 9 sc3 q3n2 = q3n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n2c3 : List (List Nat) := [[20,136,544,320],[36,136,80,768],[36,136,528,320],[68,40,144,768],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[132,40,80,768],[132,40,528,320],[516,40,80,384],[516,40,144,320],[516,136,48,320],[516,136,80,288]]
theorem q3n2c3_eq : shortlistM 3 sc3 q3n2 = q3n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n2_ok : split4 9 3 sc3 q3n2=true := by
  unfold split4; rw [q3n2c3_eq,q3n2c9_eq]; decide +kernel
def q3n3 : List Nat := [257,34,136,576]
def q3n3c9 : List (List Nat) := [[66,20,544,384],[66,132,272,544],[258,68,144,544],[258,132,80,544]]
theorem q3n3c9_eq : shortlistM 9 sc3 q3n3 = q3n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n3c3 : List (List Nat) := [[12,80,544,384],[12,144,544,320],[20,72,544,384],[68,264,144,544],[132,72,272,544],[132,264,80,544]]
theorem q3n3c3_eq : shortlistM 3 sc3 q3n3 = q3n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n3_ok : split4 9 3 sc3 q3n3=true := by
  unfold split4; rw [q3n3c3_eq,q3n3c9_eq]; decide +kernel
def q3n4 : List Nat := [257,66,40,640]
def q3n4c9 : List (List Nat) := [[130,20,288,576],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,528,288],[130,516,48,320],[130,516,80,288],[258,36,144,576],[258,36,528,192],[258,132,48,576],[258,516,48,192],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,132,48,320],[514,132,80,288]]
theorem q3n4c9_eq : shortlistM 9 sc3 q3n4 = q3n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n4c3 : List (List Nat) := [[20,136,288,576],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[68,136,48,768],[68,136,528,288],[132,72,48,768],[132,72,528,288],[516,72,48,384],[516,72,144,288],[516,136,48,320],[516,136,80,288]]
theorem q3n4c3_eq : shortlistM 3 sc3 q3n4 = q3n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n4_ok : split4 9 3 sc3 q3n4=true := by
  unfold split4; rw [q3n4c3_eq,q3n4c9_eq]; decide +kernel
def q3n5 : List Nat := [257,66,136,544]
def q3n5c9 : List (List Nat) := [[34,20,576,384],[34,132,272,576],[258,36,144,576],[258,132,48,576]]
theorem q3n5c9_eq : shortlistM 9 sc3 q3n5 = q3n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n5c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[20,40,576,384],[36,264,144,576],[132,40,272,576],[132,264,48,576]]
theorem q3n5c3_eq : shortlistM 3 sc3 q3n5 = q3n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n5_ok : split4 9 3 sc3 q3n5=true := by
  unfold split4; rw [q3n5c3_eq,q3n5c9_eq]; decide +kernel
def q3n6 : List Nat := [257,130,40,576]
def q3n6c9 : List (List Nat) := [[66,36,144,768],[66,132,48,768],[66,516,48,384],[66,516,144,288],[258,36,80,640],[258,68,48,640],[258,516,48,192],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,132,48,320],[514,132,80,288]]
theorem q3n6c9_eq : shortlistM 9 sc3 q3n6 = q3n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n6c3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,288,640],[36,72,144,768],[36,136,80,768],[36,264,80,640],[68,136,48,768],[68,264,48,640],[132,72,48,768],[516,72,48,384],[516,72,144,288],[516,136,48,320],[516,136,80,288],[516,264,48,192]]
theorem q3n6c3_eq : shortlistM 3 sc3 q3n6 = q3n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n6_ok : split4 9 3 sc3 q3n6=true := by
  unfold split4; rw [q3n6c3_eq,q3n6c9_eq]; decide +kernel
def q3n7 : List Nat := [257,130,72,544]
def q3n7c9 : List (List Nat) := [[34,68,144,768],[34,132,80,768],[34,516,80,384],[34,516,144,320],[258,36,80,640],[258,68,48,640],[258,516,80,160],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,132,48,320],[514,132,80,288]]
theorem q3n7c9_eq : shortlistM 9 sc3 q3n7 = q3n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n7c3 : List (List Nat) := [[12,48,320,640],[12,80,160,768],[12,80,288,640],[36,136,80,768],[36,264,80,640],[68,40,144,768],[68,136,48,768],[68,264,48,640],[132,40,80,768],[516,40,80,384],[516,40,144,320],[516,136,48,320],[516,136,80,288],[516,264,80,160]]
theorem q3n7c3_eq : shortlistM 3 sc3 q3n7 = q3n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n7_ok : split4 9 3 sc3 q3n7=true := by
  unfold split4; rw [q3n7c3_eq,q3n7c9_eq]; decide +kernel
def q3n8 : List Nat := [257,514,40,192]
def q3n8c9 : List (List Nat) := [[66,36,528,384],[130,36,80,768],[130,36,528,320],[258,36,80,640]]
theorem q3n8c9_eq : shortlistM 9 sc3 q3n8 = q3n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n8c3 : List (List Nat) := [[36,72,528,384],[36,264,80,640]]
theorem q3n8c3_eq : shortlistM 3 sc3 q3n8 = q3n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n8_ok : split4 9 3 sc3 q3n8=true := by
  unfold split4; rw [q3n8c3_eq,q3n8c9_eq]; decide +kernel
def q3n9 : List Nat := [257,514,72,160]
def q3n9c9 : List (List Nat) := [[34,68,528,384],[130,68,48,768],[130,68,528,288],[258,68,48,640]]
theorem q3n9c9_eq : shortlistM 9 sc3 q3n9 = q3n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n9c3 : List (List Nat) := [[68,40,528,384],[68,264,48,640]]
theorem q3n9c3_eq : shortlistM 3 sc3 q3n9 = q3n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n9_ok : split4 9 3 sc3 q3n9=true := by
  unfold split4; rw [q3n9c3_eq,q3n9c9_eq]; decide +kernel
def q3n10 : List Nat := [513,10,160,320]
def q3n10c9 : List (List Nat) := [[34,20,192,768],[258,20,544,192]]
theorem q3n10c9_eq : shortlistM 9 sc3 q3n10 = q3n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n10c3 : List (List Nat) := [[20,40,192,768],[20,72,544,384],[20,264,544,192]]
theorem q3n10c3_eq : shortlistM 3 sc3 q3n10 = q3n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n10_ok : split4 9 3 sc3 q3n10=true := by
  unfold split4; rw [q3n10c3_eq,q3n10c9_eq]; decide +kernel
def q3n11 : List Nat := [513,10,288,192]
def q3n11c9 : List (List Nat) := [[66,20,160,768],[258,20,160,576]]
theorem q3n11c9_eq : shortlistM 9 sc3 q3n11 = q3n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n11c3 : List (List Nat) := [[20,40,576,384],[20,72,160,768],[20,264,160,576]]
theorem q3n11c3_eq : shortlistM 3 sc3 q3n11 = q3n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n11_ok : split4 9 3 sc3 q3n11=true := by
  unfold split4; rw [q3n11c3_eq,q3n11c9_eq]; decide +kernel
def q3n12 : List Nat := [513,34,72,384]
def q3n12c9 : List (List Nat) := [[66,36,144,768],[66,132,272,544],[66,132,528,288],[130,36,528,320],[130,68,272,544],[130,68,528,288],[258,68,144,544],[258,68,528,160],[514,36,144,320],[514,68,144,288],[514,68,272,160]]
theorem q3n12c9_eq : shortlistM 9 sc3 q3n12 = q3n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n12c3 : List (List Nat) := [[36,136,528,320],[68,40,144,768],[68,136,272,544],[68,136,528,288],[68,264,144,544],[68,264,528,160],[132,40,528,320]]
theorem q3n12c3_eq : shortlistM 3 sc3 q3n12 = q3n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n12_ok : split4 9 3 sc3 q3n12=true := by
  unfold split4; rw [q3n12c3_eq,q3n12c9_eq]; decide +kernel
def q3n13 : List Nat := [513,34,136,320]
def q3n13c9 : List (List Nat) := [[66,20,544,384],[66,132,272,544],[130,68,272,544],[258,132,80,544]]
theorem q3n13c9_eq : shortlistM 9 sc3 q3n13 = q3n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n13c3 : List (List Nat) := [[12,80,544,384],[20,72,544,384],[132,72,272,544],[132,264,80,544]]
theorem q3n13c3_eq : shortlistM 3 sc3 q3n13 = q3n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n13_ok : split4 9 3 sc3 q3n13=true := by
  unfold split4; rw [q3n13c3_eq,q3n13c9_eq]; decide +kernel
def q3n14 : List Nat := [513,34,264,192]
def q3n14c9 : List (List Nat) := [[66,20,160,768],[66,36,144,768],[66,36,528,384],[130,36,80,768],[130,36,528,320],[258,68,528,160]]
theorem q3n14c9_eq : shortlistM 9 sc3 q3n14 = q3n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n14c3 : List (List Nat) := [[12,80,160,768],[12,528,160,320],[20,72,160,768],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,528,320],[68,40,144,768],[68,40,528,384]]
theorem q3n14c3_eq : shortlistM 3 sc3 q3n14 = q3n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n14_ok : split4 9 3 sc3 q3n14=true := by
  unfold split4; rw [q3n14c3_eq,q3n14c9_eq]; decide +kernel
def q3n15 : List Nat := [513,66,40,384]
def q3n15c9 : List (List Nat) := [[34,68,144,768],[34,132,272,576],[34,132,528,320],[130,36,272,576],[130,36,528,320],[130,68,528,288],[258,36,144,576],[258,36,528,192],[514,36,144,320],[514,36,272,192],[514,68,144,288]]
theorem q3n15c9_eq : shortlistM 9 sc3 q3n15 = q3n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n15c3 : List (List Nat) := [[36,72,144,768],[36,136,272,576],[36,136,528,320],[36,264,144,576],[36,264,528,192],[68,136,528,288],[132,72,528,288]]
theorem q3n15c3_eq : shortlistM 3 sc3 q3n15 = q3n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n15_ok : split4 9 3 sc3 q3n15=true := by
  unfold split4; rw [q3n15c3_eq,q3n15c9_eq]; decide +kernel
def q3n16 : List Nat := [513,66,136,288]
def q3n16c9 : List (List Nat) := [[34,20,576,384],[34,132,272,576],[130,36,272,576],[258,132,48,576]]
theorem q3n16c9_eq : shortlistM 9 sc3 q3n16 = q3n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n16c3 : List (List Nat) := [[12,48,576,384],[20,40,576,384],[132,40,272,576],[132,264,48,576]]
theorem q3n16c3_eq : shortlistM 3 sc3 q3n16 = q3n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n16_ok : split4 9 3 sc3 q3n16=true := by
  unfold split4; rw [q3n16c3_eq,q3n16c9_eq]; decide +kernel
def q3n17 : List Nat := [513,66,264,160]
def q3n17c9 : List (List Nat) := [[34,20,192,768],[34,68,144,768],[34,68,528,384],[130,68,48,768],[130,68,528,288],[258,36,528,192]]
theorem q3n17c9_eq : shortlistM 9 sc3 q3n17 = q3n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n17c3 : List (List Nat) := [[12,48,192,768],[12,528,288,192],[20,40,192,768],[36,72,144,768],[36,72,528,384],[68,40,144,768],[68,40,528,384],[68,136,48,768],[68,136,528,288]]
theorem q3n17c3_eq : shortlistM 3 sc3 q3n17 = q3n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n17_ok : split4 9 3 sc3 q3n17=true := by
  unfold split4; rw [q3n17c3_eq,q3n17c9_eq]; decide +kernel
def q3n18 : List Nat := [513,130,40,320]
def q3n18c9 : List (List Nat) := [[34,132,80,768],[34,516,80,384],[258,36,80,640],[514,36,80,384],[514,132,80,288]]
theorem q3n18c9_eq : shortlistM 9 sc3 q3n18 = q3n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n18c3 : List (List Nat) := [[12,80,288,640],[36,136,80,768],[36,264,80,640],[516,136,80,288]]
theorem q3n18c3_eq : shortlistM 3 sc3 q3n18 = q3n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n18_ok : split4 9 3 sc3 q3n18=true := by
  unfold split4; rw [q3n18c3_eq,q3n18c9_eq]; decide +kernel
def q3n19 : List Nat := [513,130,72,288]
def q3n19c9 : List (List Nat) := [[66,132,48,768],[66,516,48,384],[258,68,48,640],[514,68,48,384],[514,132,48,320]]
theorem q3n19c9_eq : shortlistM 9 sc3 q3n19 = q3n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n19c3 : List (List Nat) := [[12,48,320,640],[68,136,48,768],[68,264,48,640],[516,136,48,320]]
theorem q3n19c3_eq : shortlistM 3 sc3 q3n19 = q3n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n19_ok : split4 9 3 sc3 q3n19=true := by
  unfold split4; rw [q3n19c3_eq,q3n19c9_eq]; decide +kernel
def q3n20 : List Nat := [513,258,40,192]
def q3n20c9 : List (List Nat) := [[66,36,528,384],[130,36,80,768],[130,36,528,320]]
theorem q3n20c9_eq : shortlistM 9 sc3 q3n20 = q3n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n20c3 : List (List Nat) := [[12,80,160,768],[12,528,160,320],[36,72,528,384],[36,136,80,768],[36,136,528,320],[36,264,80,640],[68,264,528,160],[516,264,80,160]]
theorem q3n20c3_eq : shortlistM 3 sc3 q3n20 = q3n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n20_ok : split4 9 3 sc3 q3n20=true := by
  unfold split4; rw [q3n20c3_eq,q3n20c9_eq]; decide +kernel
def q3n21 : List Nat := [513,258,72,160]
def q3n21c9 : List (List Nat) := [[34,68,528,384],[130,68,48,768],[130,68,528,288]]
theorem q3n21c9_eq : shortlistM 9 sc3 q3n21 = q3n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n21c3 : List (List Nat) := [[12,48,192,768],[12,528,288,192],[36,264,528,192],[68,40,528,384],[68,136,48,768],[68,136,528,288],[68,264,48,640],[516,264,48,192]]
theorem q3n21c3_eq : shortlistM 3 sc3 q3n21 = q3n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n21_ok : split4 9 3 sc3 q3n21=true := by
  unfold split4; rw [q3n21c3_eq,q3n21c9_eq]; decide +kernel
theorem q3neighbors : (okMatch 4 (domain 20)).filter (looseApart sc3) = [q3n0,q3n1,q3n2,q3n3,q3n4,q3n5,q3n6,q3n7,q3n8,q3n9,q3n10,q3n11,q3n12,q3n13,q3n14,q3n15,q3n16,q3n17,q3n18,q3n19,q3n20,q3n21] := by rw [opts20_eq]; decide +kernel
theorem q3ok : checkFirst4 9 20 3 sc3=true := by
  unfold checkFirst4; rw [q3neighbors]; simp only [List.all_cons,List.all_nil,q3n0_ok,q3n1_ok,q3n2_ok,q3n3_ok,q3n4_ok,q3n5_ok,q3n6_ok,q3n7_ok,q3n8_ok,q3n9_ok,q3n10_ok,q3n11_ok,q3n12_ok,q3n13_ok,q3n14_ok,q3n15_ok,q3n16_ok,q3n17_ok,q3n18_ok,q3n19_ok,q3n20_ok,q3n21_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
