import Four4444C3X5X24X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc1 : List Nat := [129,34,260,576]
def q1ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,544,320],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,192,768],[20,40,320,640],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,544,320],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,528,320],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,528,320],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,520,48,320],[132,520,80,288],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q1ac3_eq : (opts3.filter (looseApart sc1)) = q1ac3 := by decide +kernel
def q1ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,272,544,192],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,272,544],[130,72,528,288],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q1ac5_eq : (opts5.filter (looseApart sc1)) = q1ac5 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [257,10,20,640]
def q1n0c3 : List (List Nat) := [[12,48,192,768],[12,80,160,768],[12,80,544,384],[12,272,544,192],[36,136,80,768],[36,520,80,384],[36,520,272,192],[132,40,80,768],[132,72,48,768],[132,72,272,544],[132,264,80,544],[132,520,80,288],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q1n0c3_eq : shortlistM 3 sc1 q1n0 = q1n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n0c5 : List (List Nat) := [[130,40,80,768],[130,72,48,768],[130,72,272,544],[130,264,80,544],[130,520,80,288],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q1n0c5_eq : shortlistM 5 sc1 q1n0 = q1n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n0_ok : split4 5 3 sc1 q1n0=true := by
  unfold split4; rw [q1n0c3_eq,q1n0c5_eq]; decide +kernel
def q1n1 : List Nat := [257,10,132,528]
def q1n1c3 : List (List Nat) := [[12,80,544,384],[12,272,544,192],[20,72,544,384],[20,264,544,192],[36,520,80,384],[36,520,272,192],[68,520,48,384],[68,520,272,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q1n1c3_eq : shortlistM 3 sc1 q1n1 = q1n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n1c5 : List (List Nat) := [[18,72,544,384],[18,264,544,192],[66,520,48,384],[66,520,272,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q1n1c5_eq : shortlistM 5 sc1 q1n1 = q1n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n1_ok : split4 5 3 sc1 q1n1=true := by
  unfold split4; rw [q1n1c3_eq,q1n1c5_eq]; decide +kernel
def q1n2 : List Nat := [257,10,516,144]
def q1n2c3 : List (List Nat) := [[12,80,160,768],[20,72,160,768],[36,136,80,768],[68,136,48,768],[68,136,272,544],[132,72,48,768],[132,72,272,544]]
theorem q1n2c3_eq : shortlistM 3 sc1 q1n2 = q1n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n2c5 : List (List Nat) := [[18,72,160,768],[66,136,48,768],[66,136,272,544],[130,72,48,768],[130,72,272,544],[258,136,80,544]]
theorem q1n2c5_eq : shortlistM 5 sc1 q1n2 = q1n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n2_ok : split4 5 3 sc1 q1n2=true := by
  unfold split4; rw [q1n2c3_eq,q1n2c5_eq]; decide +kernel
def q1n3 : List Nat := [257,18,12,640]
def q1n3c3 : List (List Nat) := [[20,40,192,768],[20,72,160,768],[20,72,544,384],[20,264,544,192],[36,72,144,768],[36,72,528,384],[36,264,528,192],[132,40,80,768],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,80,544],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q1n3c3_eq : shortlistM 3 sc1 q1n3 = q1n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n3c5 : List (List Nat) := [[130,40,80,768],[130,72,48,768],[130,72,272,544],[130,72,528,288],[130,264,80,544],[258,40,528,192],[258,72,144,544],[258,72,528,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q1n3c5_eq : shortlistM 5 sc1 q1n3 = q1n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n3_ok : split4 5 3 sc1 q1n3=true := by
  unfold split4; rw [q1n3c3_eq,q1n3c5_eq]; decide +kernel
def q1n4 : List Nat := [257,18,132,520]
def q1n4c3 : List (List Nat) := [[12,80,544,384],[12,272,544,192],[20,72,544,384],[20,264,544,192],[36,72,528,384],[36,264,528,192],[68,40,528,384],[68,264,528,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q1n4c3_eq : shortlistM 3 sc1 q1n4 = q1n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n4c5 : List (List Nat) := [[10,80,544,384],[10,272,544,192],[66,40,528,384],[66,264,528,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q1n4c5_eq : shortlistM 5 sc1 q1n4 = q1n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n4_ok : split4 5 3 sc1 q1n4=true := by
  unfold split4; rw [q1n4c3_eq,q1n4c5_eq]; decide +kernel
def q1n5 : List Nat := [257,18,516,136]
def q1n5c3 : List (List Nat) := [[12,80,160,768],[20,72,160,768],[36,72,144,768],[68,40,144,768],[68,264,144,544],[132,40,80,768],[132,264,80,544]]
theorem q1n5c3_eq : shortlistM 3 sc1 q1n5 = q1n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n5c5 : List (List Nat) := [[10,80,160,768],[66,40,144,768],[66,264,144,544],[130,40,80,768],[130,264,80,544],[258,72,144,544]]
theorem q1n5c5_eq : shortlistM 5 sc1 q1n5 = q1n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n5_ok : split4 5 3 sc1 q1n5=true := by
  unfold split4; rw [q1n5c3_eq,q1n5c5_eq]; decide +kernel
def q1n6 : List Nat := [257,130,12,528]
def q1n6c3 : List (List Nat) := [[20,40,192,768],[20,40,320,640],[20,72,160,768],[68,40,144,768],[68,40,272,640],[68,264,48,640],[132,40,80,768],[132,72,48,768],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q1n6c3_eq : shortlistM 3 sc1 q1n6 = q1n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n6c5 : List (List Nat) := [[18,40,192,768],[18,40,320,640],[18,72,160,768],[66,40,144,768],[66,40,272,640],[66,264,48,640],[258,40,80,640],[258,72,48,640],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q1n6c5_eq : shortlistM 5 sc1 q1n6 = q1n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n6_ok : split4 5 3 sc1 q1n6=true := by
  unfold split4; rw [q1n6c3_eq,q1n6c5_eq]; decide +kernel
def q1n7 : List Nat := [257,130,20,520]
def q1n7c3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[68,40,272,640],[68,136,48,768],[68,264,48,640],[132,40,80,768],[132,72,48,768],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q1n7c3_eq : shortlistM 3 sc1 q1n7 = q1n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n7c5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,80,160,768],[66,40,272,640],[66,136,48,768],[66,264,48,640],[258,40,80,640],[258,72,48,640],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q1n7c5_eq : shortlistM 5 sc1 q1n7 = q1n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n7_ok : split4 5 3 sc1 q1n7=true := by
  unfold split4; rw [q1n7c3_eq,q1n7c5_eq]; decide +kernel
def q1n8 : List Nat := [257,514,12,144]
def q1n8c3 : List (List Nat) := [[20,72,544,384],[36,72,272,640],[36,72,528,384],[132,72,48,768],[132,72,272,544],[516,72,48,384]]
theorem q1n8c3_eq : shortlistM 3 sc1 q1n8 = q1n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n8c5 : List (List Nat) := [[18,72,544,384],[130,72,48,768],[130,72,272,544],[258,72,48,640]]
theorem q1n8c5_eq : shortlistM 5 sc1 q1n8 = q1n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n8_ok : split4 5 3 sc1 q1n8=true := by
  unfold split4; rw [q1n8c3_eq,q1n8c5_eq]; decide +kernel
def q1n9 : List Nat := [257,514,20,136]
def q1n9c3 : List (List Nat) := [[12,80,544,384],[36,264,80,640],[36,520,80,384],[132,40,80,768],[132,264,80,544],[516,40,80,384]]
theorem q1n9c3_eq : shortlistM 3 sc1 q1n9 = q1n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n9c5 : List (List Nat) := [[10,80,544,384],[130,40,80,768],[130,264,80,544],[258,40,80,640]]
theorem q1n9c5_eq : shortlistM 5 sc1 q1n9 = q1n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n9_ok : split4 5 3 sc1 q1n9=true := by
  unfold split4; rw [q1n9c3_eq,q1n9c5_eq]; decide +kernel
def q1n10 : List Nat := [513,10,20,384]
def q1n10c3 : List (List Nat) := [[12,80,160,768],[12,272,544,192],[132,72,272,544],[132,264,80,544],[132,520,80,288]]
theorem q1n10c3_eq : shortlistM 3 sc1 q1n10 = q1n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n10c5 : List (List Nat) := [[18,72,160,768],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[66,136,272,544],[66,520,272,160],[130,72,272,544],[130,264,80,544],[130,520,80,288],[258,136,80,544],[258,520,80,160],[514,72,272,160],[514,136,80,288],[514,264,80,160]]
theorem q1n10c5_eq : shortlistM 5 sc1 q1n10 = q1n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n10_ok : split4 5 3 sc1 q1n10=true := by
  unfold split4; rw [q1n10c3_eq,q1n10c5_eq]; decide +kernel
def q1n11 : List Nat := [513,10,132,272]
def q1n11c3 : List (List Nat) := [[12,80,544,384],[20,72,544,384],[20,264,544,192],[36,520,80,384],[68,520,48,384],[516,72,48,384],[516,264,48,192]]
theorem q1n11c3_eq : shortlistM 3 sc1 q1n11 = q1n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n11c5 : List (List Nat) := [[18,72,544,384],[18,264,544,192],[66,520,48,384],[130,264,80,544],[514,72,48,384],[514,264,48,192]]
theorem q1n11c5_eq : shortlistM 5 sc1 q1n11 = q1n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n11_ok : split4 5 3 sc1 q1n11=true := by
  unfold split4; rw [q1n11c3_eq,q1n11c5_eq]; decide +kernel
def q1n12 : List Nat := [513,18,12,384]
def q1n12c3 : List (List Nat) := [[20,72,160,768],[20,264,544,192],[132,72,272,544],[132,72,528,288],[132,264,80,544]]
theorem q1n12c3_eq : shortlistM 3 sc1 q1n12 = q1n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n12c5 : List (List Nat) := [[10,80,160,768],[10,144,544,320],[10,272,544,192],[10,528,160,320],[10,528,288,192],[66,264,144,544],[66,264,528,160],[130,72,272,544],[130,72,528,288],[130,264,80,544],[258,72,144,544],[258,72,528,160],[514,72,144,288],[514,72,272,160],[514,264,80,160]]
theorem q1n12c5_eq : shortlistM 5 sc1 q1n12 = q1n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n12_ok : split4 5 3 sc1 q1n12=true := by
  unfold split4; rw [q1n12c3_eq,q1n12c5_eq]; decide +kernel
def q1n13 : List Nat := [513,18,132,264]
def q1n13c3 : List (List Nat) := [[12,80,544,384],[12,272,544,192],[20,72,544,384],[36,72,528,384],[68,40,528,384],[516,40,80,384],[516,40,272,192]]
theorem q1n13c3_eq : shortlistM 3 sc1 q1n13 = q1n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n13c5 : List (List Nat) := [[10,80,544,384],[10,272,544,192],[66,40,528,384],[130,72,272,544],[514,40,80,384],[514,40,272,192]]
theorem q1n13c5_eq : shortlistM 5 sc1 q1n13 = q1n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n13_ok : split4 5 3 sc1 q1n13=true := by
  unfold split4; rw [q1n13c3_eq,q1n13c5_eq]; decide +kernel
def q1n14 : List Nat := [513,130,12,272]
def q1n14c3 : List (List Nat) := [[68,264,48,640],[132,72,48,768],[516,72,48,384],[516,264,48,192]]
theorem q1n14c3_eq : shortlistM 3 sc1 q1n14 = q1n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n14c5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[66,264,48,640],[258,72,48,640],[514,72,48,384],[514,264,48,192]]
theorem q1n14c5_eq : shortlistM 5 sc1 q1n14 = q1n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n14_ok : split4 5 3 sc1 q1n14=true := by
  unfold split4; rw [q1n14c3_eq,q1n14c5_eq]; decide +kernel
def q1n15 : List Nat := [513,130,20,264]
def q1n15c3 : List (List Nat) := [[68,40,272,640],[132,40,80,768],[516,40,80,384],[516,40,272,192]]
theorem q1n15c3_eq : shortlistM 3 sc1 q1n15 = q1n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n15c5 : List (List Nat) := [[18,40,192,768],[18,40,320,640],[66,40,272,640],[258,40,80,640],[514,40,80,384],[514,40,272,192]]
theorem q1n15c5_eq : shortlistM 5 sc1 q1n15 = q1n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n15_ok : split4 5 3 sc1 q1n15=true := by
  unfold split4; rw [q1n15c3_eq,q1n15c5_eq]; decide +kernel
def q1n16 : List Nat := [513,258,12,144]
def q1n16c3 : List (List Nat) := [[20,72,544,384],[20,136,544,320],[68,136,48,768],[68,136,272,544],[516,72,48,384],[516,136,48,320]]
theorem q1n16c3_eq : shortlistM 3 sc1 q1n16 = q1n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n16c5 : List (List Nat) := [[18,72,544,384],[18,136,544,320],[66,136,48,768],[66,136,272,544],[130,72,48,768],[130,72,272,544]]
theorem q1n16c5_eq : shortlistM 5 sc1 q1n16 = q1n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n16_ok : split4 5 3 sc1 q1n16=true := by
  unfold split4; rw [q1n16c3_eq,q1n16c5_eq]; decide +kernel
def q1n17 : List Nat := [513,258,20,136]
def q1n17c3 : List (List Nat) := [[12,80,544,384],[12,144,544,320],[68,40,144,768],[68,264,144,544],[516,40,80,384],[516,40,144,320]]
theorem q1n17c3_eq : shortlistM 3 sc1 q1n17 = q1n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
def q1n17c5 : List (List Nat) := [[10,80,544,384],[10,144,544,320],[66,40,144,768],[66,264,144,544],[130,40,80,768],[130,264,80,544]]
theorem q1n17c5_eq : shortlistM 5 sc1 q1n17 = q1n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n17_ok : split4 5 3 sc1 q1n17=true := by
  unfold split4; rw [q1n17c3_eq,q1n17c5_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 96)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17] := by rw [opts96_eq]; decide +kernel
theorem q1ok : checkFirst4 5 96 3 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
