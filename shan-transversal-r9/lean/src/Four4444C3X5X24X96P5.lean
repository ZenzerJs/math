import Four4444C3X5X24X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc5 : List Nat := [129,258,68,544]
def q5ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,288,576],[12,272,160,576],[12,528,160,320],[12,528,288,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,136,288,576],[20,264,160,576],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[132,40,80,768],[132,40,272,576],[132,40,528,320],[132,72,48,768],[132,72,528,288],[132,264,48,576],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q5ac3_eq : (opts3.filter (looseApart sc5)) = q5ac3 := by decide +kernel
def q5ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,80,160,768],[10,80,288,640],[10,144,288,576],[10,272,160,576],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,72,160,768],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,72,528,384],[34,136,80,768],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,528,288],[66,264,48,640],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,272,576],[130,40,528,320],[130,72,48,768],[130,72,528,288],[130,264,48,576],[130,520,48,320],[130,520,80,288],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q5ac5_eq : (opts5.filter (looseApart sc5)) = q5ac5 := by decide +kernel
private theorem q5fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q5n0 : List Nat := [257,10,20,640]
def q5n0c3 : List (List Nat) := [[132,40,80,768],[132,40,272,576],[132,40,528,320],[132,72,48,768],[132,264,48,576],[260,40,144,576],[260,40,528,192],[260,72,528,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q5n0c3_eq : shortlistM 3 sc5 q5n0 = q5n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n0c5 : List (List Nat) := [[18,40,192,768],[18,40,576,384],[18,72,160,768],[18,264,160,576],[66,40,144,768],[66,40,528,384],[66,264,528,160],[130,40,80,768],[130,40,272,576],[130,40,528,320],[130,72,48,768],[130,264,48,576],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q5n0c5_eq : shortlistM 5 sc5 q5n0 = q5n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n0_ok : split4 5 3 sc5 q5n0=true := by
  unfold split4; rw [q5n0c3_eq,q5n0c5_eq]; decide +kernel
def q5n1 : List Nat := [257,10,132,528]
def q5n1c3 : List (List Nat) := [[20,40,192,768],[20,72,160,768],[20,72,288,640],[36,72,144,768],[36,72,272,640],[36,264,80,640],[260,40,80,640],[260,72,48,640],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q5n1c3_eq : shortlistM 3 sc5 q5n1 = q5n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n1c5 : List (List Nat) := [[18,40,192,768],[18,72,160,768],[18,72,288,640],[34,72,144,768],[34,72,272,640],[34,264,80,640],[130,40,80,768],[130,72,48,768],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q5n1c5_eq : shortlistM 5 sc5 q5n1 = q5n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n1_ok : split4 5 3 sc5 q5n1=true := by
  unfold split4; rw [q5n1c3_eq,q5n1c5_eq]; decide +kernel
def q5n2 : List Nat := [257,10,516,144]
def q5n2c3 : List (List Nat) := [[20,40,576,384],[132,40,80,768],[132,40,272,576],[260,40,80,640]]
theorem q5n2c3_eq : shortlistM 3 sc5 q5n2 = q5n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n2c5 : List (List Nat) := [[18,40,576,384],[66,40,272,640],[66,40,528,384],[130,40,80,768],[130,40,272,576],[514,40,80,384]]
theorem q5n2c5_eq : shortlistM 5 sc5 q5n2 = q5n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n2_ok : split4 5 3 sc5 q5n2=true := by
  unfold split4; rw [q5n2c3_eq,q5n2c5_eq]; decide +kernel
def q5n3 : List Nat := [257,18,12,640]
def q5n3c3 : List (List Nat) := [[132,40,80,768],[132,40,272,576],[132,72,48,768],[132,264,48,576],[132,520,48,320],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q5n3c3_eq : shortlistM 3 sc5 q5n3 = q5n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n3c5 : List (List Nat) := [[10,48,192,768],[10,48,576,384],[10,80,160,768],[10,272,160,576],[66,136,48,768],[66,520,48,384],[66,520,272,160],[130,40,80,768],[130,40,272,576],[130,72,48,768],[130,264,48,576],[130,520,48,320],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q5n3c5_eq : shortlistM 5 sc5 q5n3 = q5n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n3_ok : split4 5 3 sc5 q5n3=true := by
  unfold split4; rw [q5n3c3_eq,q5n3c5_eq]; decide +kernel
def q5n4 : List Nat := [257,18,132,520]
def q5n4c3 : List (List Nat) := [[12,48,192,768],[12,80,160,768],[12,80,288,640],[36,72,272,640],[36,136,80,768],[36,264,80,640],[260,40,80,640],[260,72,48,640],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q5n4c3_eq : shortlistM 3 sc5 q5n4 = q5n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n4c5 : List (List Nat) := [[10,48,192,768],[10,80,160,768],[10,80,288,640],[34,72,272,640],[34,136,80,768],[34,264,80,640],[130,40,80,768],[130,72,48,768],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q5n4c5_eq : shortlistM 5 sc5 q5n4 = q5n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n4_ok : split4 5 3 sc5 q5n4=true := by
  unfold split4; rw [q5n4c3_eq,q5n4c5_eq]; decide +kernel
def q5n5 : List Nat := [257,18,516,136]
def q5n5c3 : List (List Nat) := [[12,48,576,384],[132,72,48,768],[132,264,48,576],[260,72,48,640]]
theorem q5n5c3_eq : shortlistM 3 sc5 q5n5 = q5n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n5c5 : List (List Nat) := [[10,48,576,384],[66,264,48,640],[66,520,48,384],[130,72,48,768],[130,264,48,576],[514,72,48,384]]
theorem q5n5c5_eq : shortlistM 5 sc5 q5n5 = q5n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n5_ok : split4 5 3 sc5 q5n5=true := by
  unfold split4; rw [q5n5c3_eq,q5n5c5_eq]; decide +kernel
def q5n6 : List Nat := [257,130,12,528]
def q5n6c3 : List (List Nat) := [[20,40,576,384],[20,264,160,576],[36,520,80,384],[36,520,272,192],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q5n6c3_eq : shortlistM 3 sc5 q5n6 = q5n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n6c5 : List (List Nat) := [[10,48,576,384],[10,272,160,576],[18,40,576,384],[18,264,160,576],[34,520,80,384],[34,520,272,192],[66,520,48,384],[66,520,272,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q5n6c5_eq : shortlistM 5 sc5 q5n6 = q5n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n6_ok : split4 5 3 sc5 q5n6=true := by
  unfold split4; rw [q5n6c3_eq,q5n6c5_eq]; decide +kernel
def q5n7 : List Nat := [257,130,20,520]
def q5n7c3 : List (List Nat) := [[12,48,576,384],[12,272,160,576],[36,72,528,384],[36,264,528,192],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q5n7c3_eq : shortlistM 3 sc5 q5n7 = q5n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n7c5 : List (List Nat) := [[10,48,576,384],[10,272,160,576],[18,40,576,384],[18,264,160,576],[34,72,528,384],[34,264,528,192],[66,40,528,384],[66,264,528,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q5n7c5_eq : shortlistM 5 sc5 q5n7 = q5n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n7_ok : split4 5 3 sc5 q5n7=true := by
  unfold split4; rw [q5n7c3_eq,q5n7c5_eq]; decide +kernel
def q5n8 : List Nat := [257,514,12,144]
def q5n8c3 : List (List Nat) := [[20,40,192,768],[36,136,80,768],[36,136,272,576],[132,40,80,768],[132,40,272,576],[260,136,48,576]]
theorem q5n8c3_eq : shortlistM 3 sc5 q5n8 = q5n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n8c5 : List (List Nat) := [[10,48,192,768],[18,40,192,768],[34,136,80,768],[34,136,272,576],[66,136,48,768],[130,40,80,768],[130,40,272,576]]
theorem q5n8c5_eq : shortlistM 5 sc5 q5n8 = q5n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n8_ok : split4 5 3 sc5 q5n8=true := by
  unfold split4; rw [q5n8c3_eq,q5n8c5_eq]; decide +kernel
def q5n9 : List Nat := [257,514,20,136]
def q5n9c3 : List (List Nat) := [[12,48,192,768],[36,72,144,768],[36,264,144,576],[132,72,48,768],[132,264,48,576],[260,40,144,576]]
theorem q5n9c3_eq : shortlistM 3 sc5 q5n9 = q5n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n9c5 : List (List Nat) := [[10,48,192,768],[18,40,192,768],[34,72,144,768],[34,264,144,576],[66,40,144,768],[130,72,48,768],[130,264,48,576]]
theorem q5n9c5_eq : shortlistM 5 sc5 q5n9 = q5n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n9_ok : split4 5 3 sc5 q5n9=true := by
  unfold split4; rw [q5n9c3_eq,q5n9c5_eq]; decide +kernel
def q5n10 : List Nat := [513,10,20,384]
def q5n10c3 : List (List Nat) := [[12,48,192,768],[12,144,288,576],[12,272,160,576],[12,528,160,320],[12,528,288,192],[36,264,144,576],[36,264,528,192],[132,40,272,576],[132,40,528,320],[132,264,48,576],[260,40,144,576],[260,40,528,192],[516,40,144,320],[516,40,272,192],[516,264,48,192]]
theorem q5n10c3_eq : shortlistM 3 sc5 q5n10 = q5n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n10c5 : List (List Nat) := [[18,40,192,768],[18,264,160,576],[130,40,272,576],[130,40,528,320],[130,264,48,576]]
theorem q5n10c5_eq : shortlistM 5 sc5 q5n10 = q5n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n10_ok : split4 5 3 sc5 q5n10=true := by
  unfold split4; rw [q5n10c3_eq,q5n10c5_eq]; decide +kernel
def q5n11 : List Nat := [513,10,132,272]
def q5n11c3 : List (List Nat) := [[12,80,160,768],[12,80,288,640],[36,264,80,640],[260,40,80,640],[516,40,80,384],[516,264,80,160]]
theorem q5n11c3_eq : shortlistM 3 sc5 q5n11 = q5n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n11c5 : List (List Nat) := [[34,264,80,640],[130,40,80,768],[514,40,80,384],[514,264,80,160]]
theorem q5n11c5_eq : shortlistM 5 sc5 q5n11 = q5n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n11_ok : split4 5 3 sc5 q5n11=true := by
  unfold split4; rw [q5n11c3_eq,q5n11c5_eq]; decide +kernel
def q5n12 : List Nat := [513,10,260,144]
def q5n12c3 : List (List Nat) := [[20,40,576,384],[20,136,288,576],[36,136,80,768],[36,136,272,576],[132,40,80,768],[132,40,272,576]]
theorem q5n12c3_eq : shortlistM 3 sc5 q5n12 = q5n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n12c5 : List (List Nat) := [[18,40,576,384],[18,136,288,576],[34,136,80,768],[34,136,272,576],[514,40,80,384],[514,136,80,288]]
theorem q5n12c5_eq : shortlistM 5 sc5 q5n12 = q5n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n12_ok : split4 5 3 sc5 q5n12=true := by
  unfold split4; rw [q5n12c3_eq,q5n12c5_eq]; decide +kernel
def q5n13 : List Nat := [513,18,12,384]
def q5n13c3 : List (List Nat) := [[20,40,192,768],[20,136,288,576],[20,264,160,576],[20,520,160,320],[20,520,288,192],[36,136,272,576],[36,520,272,192],[132,40,272,576],[132,264,48,576],[132,520,48,320],[260,136,48,576],[260,520,48,192],[516,40,272,192],[516,136,48,320],[516,264,48,192]]
theorem q5n13c3_eq : shortlistM 3 sc5 q5n13 = q5n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n13c5 : List (List Nat) := [[10,48,192,768],[10,272,160,576],[130,40,272,576],[130,264,48,576],[130,520,48,320]]
theorem q5n13c5_eq : shortlistM 5 sc5 q5n13 = q5n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n13_ok : split4 5 3 sc5 q5n13=true := by
  unfold split4; rw [q5n13c3_eq,q5n13c5_eq]; decide +kernel
def q5n14 : List Nat := [513,18,132,264]
def q5n14c3 : List (List Nat) := [[20,72,160,768],[20,72,288,640],[36,72,272,640],[260,72,48,640],[516,72,48,384],[516,72,272,160]]
theorem q5n14c3_eq : shortlistM 3 sc5 q5n14 = q5n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n14c5 : List (List Nat) := [[34,72,272,640],[130,72,48,768],[514,72,48,384],[514,72,272,160]]
theorem q5n14c5_eq : shortlistM 5 sc5 q5n14 = q5n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n14_ok : split4 5 3 sc5 q5n14=true := by
  unfold split4; rw [q5n14c3_eq,q5n14c5_eq]; decide +kernel
def q5n15 : List Nat := [513,18,260,136]
def q5n15c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[36,72,144,768],[36,264,144,576],[132,72,48,768],[132,264,48,576]]
theorem q5n15c3_eq : shortlistM 3 sc5 q5n15 = q5n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n15c5 : List (List Nat) := [[10,48,576,384],[10,144,288,576],[34,72,144,768],[34,264,144,576],[514,72,48,384],[514,72,144,288]]
theorem q5n15c5_eq : shortlistM 5 sc5 q5n15 = q5n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n15_ok : split4 5 3 sc5 q5n15=true := by
  unfold split4; rw [q5n15c3_eq,q5n15c5_eq]; decide +kernel
def q5n16 : List Nat := [513,130,12,272]
def q5n16c3 : List (List Nat) := [[20,40,576,384],[20,264,160,576],[36,520,80,384],[132,264,48,576],[516,40,80,384],[516,264,80,160]]
theorem q5n16c3_eq : shortlistM 3 sc5 q5n16 = q5n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n16c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[18,264,160,576],[34,520,80,384],[66,520,48,384],[514,40,80,384],[514,264,80,160]]
theorem q5n16c5_eq : shortlistM 5 sc5 q5n16 = q5n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n16_ok : split4 5 3 sc5 q5n16=true := by
  unfold split4; rw [q5n16c3_eq,q5n16c5_eq]; decide +kernel
def q5n17 : List Nat := [513,130,20,264]
def q5n17c3 : List (List Nat) := [[12,48,576,384],[12,272,160,576],[36,72,528,384],[132,40,272,576],[516,72,48,384],[516,72,272,160]]
theorem q5n17c3_eq : shortlistM 3 sc5 q5n17 = q5n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
def q5n17c5 : List (List Nat) := [[10,48,576,384],[10,272,160,576],[18,40,576,384],[34,72,528,384],[66,40,528,384],[514,72,48,384],[514,72,272,160]]
theorem q5n17c5_eq : shortlistM 5 sc5 q5n17 = q5n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac5_eq]; decide +kernel
theorem q5n17_ok : split4 5 3 sc5 q5n17=true := by
  unfold split4; rw [q5n17c3_eq,q5n17c5_eq]; decide +kernel
theorem q5neighbors : (okMatch 4 (domain 96)).filter (looseApart sc5) = [q5n0,q5n1,q5n2,q5n3,q5n4,q5n5,q5n6,q5n7,q5n8,q5n9,q5n10,q5n11,q5n12,q5n13,q5n14,q5n15,q5n16,q5n17] := by rw [opts96_eq]; decide +kernel
theorem q5ok : checkFirst4 5 96 3 sc5=true := by
  unfold checkFirst4; rw [q5neighbors]; simp only [List.all_cons,List.all_nil,q5n0_ok,q5n1_ok,q5n2_ok,q5n3_ok,q5n4_ok,q5n5_ok,q5n6_ok,q5n7_ok,q5n8_ok,q5n9_ok,q5n10_ok,q5n11_ok,q5n12_ok,q5n13_ok,q5n14_ok,q5n15_ok,q5n16_ok,q5n17_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
