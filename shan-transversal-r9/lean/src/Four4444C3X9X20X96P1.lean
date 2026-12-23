import Four4444C3X9X20X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc1 : List Nat := [129,10,260,528]
def q1ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,68,48,640],[258,68,144,544],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288]]
theorem q1ac9_eq : (opts9.filter (looseApart sc1)) = q1ac9 := by decide +kernel
def q1ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,72,48,768],[132,72,272,544],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q1ac3_eq : (opts3.filter (looseApart sc1)) = q1ac3 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [257,34,72,640]
def q1n0c9 : List (List Nat) := [[130,36,80,768],[130,68,48,768],[130,516,48,320],[258,68,144,544],[258,132,80,544],[514,36,144,320],[514,132,48,320]]
theorem q1n0c9_eq : shortlistM 9 sc1 q1n0 = q1n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n0c3 : List (List Nat) := [[12,144,544,320],[36,136,80,768],[36,520,144,320],[68,40,144,768],[68,136,48,768],[68,264,144,544],[132,40,80,768],[132,264,80,544],[132,520,48,320],[516,40,144,320],[516,136,48,320]]
theorem q1n0c3_eq : shortlistM 3 sc1 q1n0 = q1n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n0_ok : split4 9 3 sc1 q1n0=true := by
  unfold split4; rw [q1n0c3_eq,q1n0c9_eq]; decide +kernel
def q1n1 : List Nat := [257,34,136,576]
def q1n1c9 : List (List Nat) := [[66,20,544,384],[66,36,144,768],[66,132,48,768],[66,132,272,544],[66,516,48,384]]
theorem q1n1c9_eq : shortlistM 9 sc1 q1n1 = q1n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n1c3 : List (List Nat) := [[12,80,544,384],[20,72,544,384],[36,72,144,768],[36,520,80,384],[68,40,144,768],[68,264,144,544],[68,520,48,384],[132,40,80,768],[132,72,48,768],[132,72,272,544],[132,264,80,544],[516,40,80,384],[516,72,48,384]]
theorem q1n1c3_eq : shortlistM 3 sc1 q1n1 = q1n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n1_ok : split4 9 3 sc1 q1n1=true := by
  unfold split4; rw [q1n1c3_eq,q1n1c9_eq]; decide +kernel
def q1n2 : List Nat := [257,34,520,192]
def q1n2c9 : List (List Nat) := [[66,20,160,768],[66,132,48,768],[66,516,48,384],[66,516,272,160],[258,516,80,160]]
theorem q1n2c9_eq : shortlistM 9 sc1 q1n2 = q1n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n2c3 : List (List Nat) := [[12,80,160,768],[20,72,160,768],[36,136,80,768],[68,136,48,768],[132,72,48,768],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q1n2c3_eq : shortlistM 3 sc1 q1n2 = q1n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n2_ok : split4 9 3 sc1 q1n2=true := by
  unfold split4; rw [q1n2c3_eq,q1n2c9_eq]; decide +kernel
def q1n3 : List Nat := [257,66,40,640]
def q1n3c9 : List (List Nat) := [[130,36,80,768],[130,68,48,768],[130,516,80,288],[258,36,144,576],[258,132,48,576],[514,68,144,288],[514,132,80,288]]
theorem q1n3c9_eq : shortlistM 9 sc1 q1n3 = q1n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n3c3 : List (List Nat) := [[12,144,288,576],[36,72,144,768],[36,136,80,768],[36,264,144,576],[68,136,48,768],[68,520,144,288],[132,72,48,768],[132,264,48,576],[132,520,80,288],[516,72,144,288],[516,136,80,288]]
theorem q1n3c3_eq : shortlistM 3 sc1 q1n3 = q1n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n3_ok : split4 9 3 sc1 q1n3=true := by
  unfold split4; rw [q1n3c3_eq,q1n3c9_eq]; decide +kernel
def q1n4 : List Nat := [257,66,136,544]
def q1n4c9 : List (List Nat) := [[34,20,576,384],[34,68,144,768],[34,132,80,768],[34,132,272,576],[34,516,80,384]]
theorem q1n4c9_eq : shortlistM 9 sc1 q1n4 = q1n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n4c3 : List (List Nat) := [[12,48,576,384],[20,40,576,384],[36,72,144,768],[36,264,144,576],[36,520,80,384],[68,40,144,768],[68,520,48,384],[132,40,80,768],[132,40,272,576],[132,72,48,768],[132,264,48,576],[516,40,80,384],[516,72,48,384]]
theorem q1n4c3_eq : shortlistM 3 sc1 q1n4 = q1n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n4_ok : split4 9 3 sc1 q1n4=true := by
  unfold split4; rw [q1n4c3_eq,q1n4c9_eq]; decide +kernel
def q1n5 : List Nat := [257,66,520,160]
def q1n5c9 : List (List Nat) := [[34,20,192,768],[34,132,80,768],[34,516,80,384],[34,516,272,192],[258,516,48,192]]
theorem q1n5c9_eq : shortlistM 9 sc1 q1n5 = q1n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n5c3 : List (List Nat) := [[12,48,192,768],[20,40,192,768],[36,136,80,768],[68,136,48,768],[132,40,80,768],[516,40,80,384],[516,40,272,192],[516,136,80,288]]
theorem q1n5c3_eq : shortlistM 3 sc1 q1n5 = q1n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n5_ok : split4 9 3 sc1 q1n5=true := by
  unfold split4; rw [q1n5c3_eq,q1n5c9_eq]; decide +kernel
def q1n6 : List Nat := [257,130,40,576]
def q1n6c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,516,144,288],[258,36,80,640],[258,68,48,640],[514,68,144,288],[514,132,80,288]]
theorem q1n6c9_eq : shortlistM 9 sc1 q1n6 = q1n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n6c3 : List (List Nat) := [[20,72,288,640],[36,72,144,768],[36,72,272,640],[36,136,80,768],[68,136,48,768],[132,72,48,768],[516,72,144,288],[516,136,80,288]]
theorem q1n6c3_eq : shortlistM 3 sc1 q1n6 = q1n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n6_ok : split4 9 3 sc1 q1n6=true := by
  unfold split4; rw [q1n6c3_eq,q1n6c9_eq]; decide +kernel
def q1n7 : List Nat := [257,130,72,544]
def q1n7c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,516,144,320],[258,36,80,640],[258,68,48,640],[514,36,144,320],[514,132,48,320]]
theorem q1n7c9_eq : shortlistM 9 sc1 q1n7 = q1n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n7c3 : List (List Nat) := [[20,40,320,640],[36,136,80,768],[68,40,144,768],[68,40,272,640],[68,136,48,768],[132,40,80,768],[516,40,144,320],[516,136,48,320]]
theorem q1n7c3_eq : shortlistM 3 sc1 q1n7 = q1n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n7_ok : split4 9 3 sc1 q1n7=true := by
  unfold split4; rw [q1n7c3_eq,q1n7c9_eq]; decide +kernel
def q1n8 : List Nat := [257,514,40,192]
def q1n8c9 : List (List Nat) := [[66,36,272,640],[66,132,48,768],[130,36,80,768],[130,36,272,576],[130,68,48,768],[258,36,80,640],[258,68,48,640],[258,132,48,576]]
theorem q1n8c9_eq : shortlistM 9 sc1 q1n8 = q1n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n8c3 : List (List Nat) := [[36,72,272,640],[132,72,48,768]]
theorem q1n8c3_eq : shortlistM 3 sc1 q1n8 = q1n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n8_ok : split4 9 3 sc1 q1n8=true := by
  unfold split4; rw [q1n8c3_eq,q1n8c9_eq]; decide +kernel
def q1n9 : List Nat := [257,514,72,160]
def q1n9c9 : List (List Nat) := [[34,68,272,640],[34,132,80,768],[130,36,80,768],[130,68,48,768],[130,68,272,544],[258,36,80,640],[258,68,48,640],[258,132,80,544]]
theorem q1n9c9_eq : shortlistM 9 sc1 q1n9 = q1n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n9c3 : List (List Nat) := [[68,40,272,640],[132,40,80,768]]
theorem q1n9c3_eq : shortlistM 3 sc1 q1n9 = q1n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n9_ok : split4 9 3 sc1 q1n9=true := by
  unfold split4; rw [q1n9c3_eq,q1n9c9_eq]; decide +kernel
def q1n10 : List Nat := [513,34,72,384]
def q1n10c9 : List (List Nat) := [[18,132,544,320],[66,36,144,768],[66,132,48,768],[66,132,272,544],[130,36,80,768],[130,68,48,768],[130,68,272,544],[258,68,144,544],[258,132,80,544],[514,36,144,320],[514,132,48,320]]
theorem q1n10c9_eq : shortlistM 9 sc1 q1n10 = q1n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n10c3 : List (List Nat) := [[36,136,80,768],[36,520,144,320],[68,136,48,768],[68,136,272,544],[68,264,144,544],[132,264,80,544],[132,520,48,320]]
theorem q1n10c3_eq : shortlistM 3 sc1 q1n10 = q1n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n10_ok : split4 9 3 sc1 q1n10=true := by
  unfold split4; rw [q1n10c3_eq,q1n10c9_eq]; decide +kernel
def q1n11 : List Nat := [513,34,136,320]
def q1n11c9 : List (List Nat) := [[66,20,544,384],[66,36,144,768],[66,132,48,768],[66,132,272,544],[66,516,48,384],[130,36,80,768],[130,68,48,768],[130,68,272,544]]
theorem q1n11c9_eq : shortlistM 9 sc1 q1n11 = q1n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n11c3 : List (List Nat) := [[12,80,544,384],[20,72,544,384],[36,72,144,768],[36,520,80,384],[68,264,144,544],[68,520,48,384],[132,72,48,768],[132,72,272,544],[132,264,80,544],[516,72,48,384]]
theorem q1n11c3_eq : shortlistM 3 sc1 q1n11 = q1n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n11_ok : split4 9 3 sc1 q1n11=true := by
  unfold split4; rw [q1n11c3_eq,q1n11c9_eq]; decide +kernel
def q1n12 : List Nat := [513,34,264,192]
def q1n12c9 : List (List Nat) := [[66,36,144,768],[66,516,48,384]]
theorem q1n12c9_eq : shortlistM 9 sc1 q1n12 = q1n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n12c3 : List (List Nat) := [[36,72,144,768],[36,136,80,768],[36,520,80,384],[36,520,144,320],[68,136,48,768],[68,520,48,384],[516,72,48,384],[516,136,48,320]]
theorem q1n12c3_eq : shortlistM 3 sc1 q1n12 = q1n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n12_ok : split4 9 3 sc1 q1n12=true := by
  unfold split4; rw [q1n12c3_eq,q1n12c9_eq]; decide +kernel
def q1n13 : List Nat := [513,66,40,384]
def q1n13c9 : List (List Nat) := [[18,132,288,576],[34,68,144,768],[34,132,80,768],[34,132,272,576],[130,36,80,768],[130,36,272,576],[130,68,48,768],[258,36,144,576],[258,132,48,576],[514,68,144,288],[514,132,80,288]]
theorem q1n13c9_eq : shortlistM 9 sc1 q1n13 = q1n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n13c3 : List (List Nat) := [[36,136,80,768],[36,136,272,576],[36,264,144,576],[68,136,48,768],[68,520,144,288],[132,264,48,576],[132,520,80,288]]
theorem q1n13c3_eq : shortlistM 3 sc1 q1n13 = q1n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n13_ok : split4 9 3 sc1 q1n13=true := by
  unfold split4; rw [q1n13c3_eq,q1n13c9_eq]; decide +kernel
def q1n14 : List Nat := [513,66,136,288]
def q1n14c9 : List (List Nat) := [[34,20,576,384],[34,68,144,768],[34,132,80,768],[34,132,272,576],[34,516,80,384],[130,36,80,768],[130,36,272,576],[130,68,48,768]]
theorem q1n14c9_eq : shortlistM 9 sc1 q1n14 = q1n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n14c3 : List (List Nat) := [[12,48,576,384],[20,40,576,384],[36,264,144,576],[36,520,80,384],[68,40,144,768],[68,520,48,384],[132,40,80,768],[132,40,272,576],[132,264,48,576],[516,40,80,384]]
theorem q1n14c3_eq : shortlistM 3 sc1 q1n14 = q1n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n14_ok : split4 9 3 sc1 q1n14=true := by
  unfold split4; rw [q1n14c3_eq,q1n14c9_eq]; decide +kernel
def q1n15 : List Nat := [513,66,264,160]
def q1n15c9 : List (List Nat) := [[34,68,144,768],[34,516,80,384]]
theorem q1n15c9_eq : shortlistM 9 sc1 q1n15 = q1n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n15c3 : List (List Nat) := [[36,136,80,768],[36,520,80,384],[68,40,144,768],[68,136,48,768],[68,520,48,384],[68,520,144,288],[516,40,80,384],[516,136,80,288]]
theorem q1n15c3_eq : shortlistM 3 sc1 q1n15 = q1n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n15_ok : split4 9 3 sc1 q1n15=true := by
  unfold split4; rw [q1n15c3_eq,q1n15c9_eq]; decide +kernel
def q1n16 : List Nat := [513,130,40,320]
def q1n16c9 : List (List Nat) := [[18,68,288,640],[34,68,144,768],[34,68,272,640],[34,132,80,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,516,144,288],[258,36,80,640],[258,68,48,640],[514,68,144,288],[514,132,80,288]]
theorem q1n16c9_eq : shortlistM 9 sc1 q1n16 = q1n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n16c3 : List (List Nat) := [[20,72,288,640],[36,72,144,768],[36,72,272,640],[132,72,48,768],[516,72,144,288]]
theorem q1n16c3_eq : shortlistM 3 sc1 q1n16 = q1n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n16_ok : split4 9 3 sc1 q1n16=true := by
  unfold split4; rw [q1n16c3_eq,q1n16c9_eq]; decide +kernel
def q1n17 : List Nat := [513,130,72,288]
def q1n17c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,516,144,320],[66,36,144,768],[66,36,272,640],[66,132,48,768],[258,36,80,640],[258,68,48,640],[514,36,144,320],[514,132,48,320]]
theorem q1n17c9_eq : shortlistM 9 sc1 q1n17 = q1n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n17c3 : List (List Nat) := [[20,40,320,640],[68,40,144,768],[68,40,272,640],[132,40,80,768],[516,40,144,320]]
theorem q1n17c3_eq : shortlistM 3 sc1 q1n17 = q1n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n17_ok : split4 9 3 sc1 q1n17=true := by
  unfold split4; rw [q1n17c3_eq,q1n17c9_eq]; decide +kernel
def q1n18 : List Nat := [513,258,40,192]
def q1n18c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,36,144,768],[66,36,272,640],[66,516,272,160],[130,36,80,768],[130,36,272,576],[130,68,48,768]]
theorem q1n18c9_eq : shortlistM 9 sc1 q1n18 = q1n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n18c3 : List (List Nat) := [[20,72,160,768],[36,72,144,768],[36,72,272,640],[68,520,272,160],[516,72,272,160]]
theorem q1n18c3_eq : shortlistM 3 sc1 q1n18 = q1n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n18_ok : split4 9 3 sc1 q1n18=true := by
  unfold split4; rw [q1n18c3_eq,q1n18c9_eq]; decide +kernel
def q1n19 : List Nat := [513,258,72,160]
def q1n19c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[34,68,144,768],[34,68,272,640],[34,516,272,192],[130,36,80,768],[130,68,48,768],[130,68,272,544]]
theorem q1n19c9_eq : shortlistM 9 sc1 q1n19 = q1n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n19c3 : List (List Nat) := [[20,40,192,768],[36,520,272,192],[68,40,144,768],[68,40,272,640],[516,40,272,192]]
theorem q1n19c3_eq : shortlistM 3 sc1 q1n19 = q1n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n19_ok : split4 9 3 sc1 q1n19=true := by
  unfold split4; rw [q1n19c3_eq,q1n19c9_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 20)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17,q1n18,q1n19] := by rw [opts20_eq]; decide +kernel
theorem q1ok : checkFirst4 9 20 3 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,q1n18_ok,q1n19_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
