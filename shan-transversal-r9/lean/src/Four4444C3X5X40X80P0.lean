import Four4444C3X5X40X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc0 : List Nat := [129,18,68,768]
def q0ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,320,640],[20,40,576,384],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[132,40,272,576],[132,40,528,320],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q0ac3_eq : (opts3.filter (looseApart sc0)) = q0ac3 := by decide +kernel
def q0ac5 : List (List Nat) := [[10,48,320,640],[10,48,576,384],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[10,528,160,320],[10,528,288,192],[34,72,272,640],[34,72,528,384],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,272,640],[66,40,528,384],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q0ac5_eq : (opts5.filter (looseApart sc0)) = q0ac5 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [257,10,36,640]
def q0n0c3 : List (List Nat) := [[516,40,80,384],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q0n0c3_eq : shortlistM 3 sc0 q0n0 = q0n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n0c5 : List (List Nat) := [[514,40,80,384],[514,72,48,384],[514,72,272,160],[514,136,48,320]]
theorem q0n0c5_eq : shortlistM 5 sc0 q0n0 = q0n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n0_ok : split4 5 3 sc0 q0n0=true := by
  unfold split4; rw [q0n0c3_eq,q0n0c5_eq]; decide +kernel
def q0n1 : List Nat := [257,10,132,544]
def q0n1c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,272,160,576],[12,528,160,320],[12,528,288,192],[36,72,272,640],[36,136,272,576],[36,136,528,320],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,136,48,576],[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q0n1c3_eq : shortlistM 3 sc0 q0n1 = q0n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n1c5 : List (List Nat) := [[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q0n1c5_eq : shortlistM 5 sc0 q0n1 = q0n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n1_ok : split4 5 3 sc0 q0n1=true := by
  unfold split4; rw [q0n1c3_eq,q0n1c5_eq]; decide +kernel
def q0n2 : List Nat := [257,10,516,160]
def q0n2c3 : List (List Nat) := [[12,48,320,640],[12,272,544,192],[12,528,288,192],[36,520,272,192],[260,40,528,192],[260,520,48,192]]
theorem q0n2c3_eq : shortlistM 3 sc0 q0n2 = q0n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n2c5 : List (List Nat) := [[34,520,272,192],[130,40,272,576],[130,40,528,320],[130,520,48,320]]
theorem q0n2c5_eq : shortlistM 5 sc0 q0n2 = q0n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n2_ok : split4 5 3 sc0 q0n2=true := by
  unfold split4; rw [q0n2c3_eq,q0n2c5_eq]; decide +kernel
def q0n3 : List Nat := [257,34,12,640]
def q0n3c3 : List (List Nat) := [[20,136,544,320],[20,520,160,320],[36,136,272,576],[36,136,528,320],[516,72,272,160],[516,136,48,320]]
theorem q0n3c3_eq : shortlistM 3 sc0 q0n3 = q0n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n3c5 : List (List Nat) := [[10,272,160,576],[10,528,160,320],[66,136,272,544],[66,520,272,160],[514,72,272,160],[514,136,48,320]]
theorem q0n3c5_eq : shortlistM 5 sc0 q0n3 = q0n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n3_ok : split4 5 3 sc0 q0n3=true := by
  unfold split4; rw [q0n3c3_eq,q0n3c5_eq]; decide +kernel
def q0n4 : List Nat := [257,34,132,520]
def q0n4c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[516,40,144,320],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q0n4c3_eq : shortlistM 3 sc0 q0n4 = q0n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n4c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[258,40,144,576],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[514,40,144,320],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q0n4c5_eq : shortlistM 5 sc0 q0n4 = q0n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n4_ok : split4 5 3 sc0 q0n4=true := by
  unfold split4; rw [q0n4c3_eq,q0n4c5_eq]; decide +kernel
def q0n5 : List Nat := [257,34,516,136]
def q0n5c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[36,520,144,320]]
theorem q0n5c3_eq : shortlistM 3 sc0 q0n5 = q0n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n5c5 : List (List Nat) := [[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,528,160,320],[66,520,144,288],[66,520,272,160],[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[258,40,144,576],[258,72,144,544],[258,72,528,160],[514,40,144,320],[514,72,144,288],[514,72,272,160]]
theorem q0n5c5_eq : shortlistM 5 sc0 q0n5 = q0n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n5_ok : split4 5 3 sc0 q0n5=true := by
  unfold split4; rw [q0n5c3_eq,q0n5c5_eq]; decide +kernel
def q0n6 : List Nat := [257,130,12,544]
def q0n6c3 : List (List Nat) := [[132,40,272,576],[132,40,528,320],[132,264,48,576],[132,520,48,320],[260,40,528,192],[260,72,528,160],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q0n6c3_eq : shortlistM 3 sc0 q0n6 = q0n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n6c5 : List (List Nat) := [[10,272,160,576],[10,528,160,320],[34,136,272,576],[34,136,528,320],[34,264,528,192],[34,520,272,192],[66,264,528,160],[66,520,272,160],[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q0n6c5_eq : shortlistM 5 sc0 q0n6 = q0n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n6_ok : split4 5 3 sc0 q0n6=true := by
  unfold split4; rw [q0n6c3_eq,q0n6c5_eq]; decide +kernel
def q0n7 : List Nat := [257,130,36,520]
def q0n7c3 : List (List Nat) := [[516,40,144,320],[516,72,272,160],[516,136,48,320],[516,264,80,160]]
theorem q0n7c3_eq : shortlistM 3 sc0 q0n7 = q0n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n7c5 : List (List Nat) := [[10,48,320,640],[10,272,160,576],[10,528,160,320],[34,72,272,640],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,528,160],[258,136,48,576],[514,40,144,320],[514,72,272,160],[514,136,48,320],[514,264,80,160]]
theorem q0n7c5_eq : shortlistM 5 sc0 q0n7 = q0n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n7_ok : split4 5 3 sc0 q0n7=true := by
  unfold split4; rw [q0n7c3_eq,q0n7c5_eq]; decide +kernel
def q0n8 : List Nat := [257,130,516,40]
def q0n8c3 : List (List Nat) := [[132,520,48,320],[260,72,48,640],[260,72,528,160]]
theorem q0n8c3_eq : shortlistM 3 sc0 q0n8 = q0n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n8c5 : List (List Nat) := [[10,48,320,640],[10,272,160,576],[10,528,160,320],[34,72,272,640],[66,520,272,160],[258,72,48,640],[258,72,528,160],[514,72,272,160]]
theorem q0n8c5_eq : shortlistM 5 sc0 q0n8 = q0n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n8_ok : split4 5 3 sc0 q0n8=true := by
  unfold split4; rw [q0n8c3_eq,q0n8c5_eq]; decide +kernel
def q0n9 : List Nat := [257,514,12,160]
def q0n9c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192],[36,136,272,576],[36,136,528,320],[36,264,528,192],[36,520,272,192],[132,40,272,576],[132,40,528,320],[132,264,48,576],[132,520,48,320],[260,40,528,192],[260,136,48,576],[260,520,48,192],[516,40,272,192],[516,136,48,320],[516,264,48,192]]
theorem q0n9c3_eq : shortlistM 3 sc0 q0n9 = q0n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n9c5 : List (List Nat) := [[10,272,544,192],[34,136,272,576],[34,136,528,320],[34,264,528,192],[34,520,272,192]]
theorem q0n9c5_eq : shortlistM 5 sc0 q0n9 = q0n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n9_ok : split4 5 3 sc0 q0n9=true := by
  unfold split4; rw [q0n9c3_eq,q0n9c5_eq]; decide +kernel
def q0n10 : List Nat := [257,514,36,136]
def q0n10c3 : List (List Nat) := [[12,144,544,320],[132,40,272,576],[132,40,528,320],[132,72,272,544]]
theorem q0n10c3_eq : shortlistM 3 sc0 q0n10 = q0n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n10c5 : List (List Nat) := [[10,144,544,320],[34,72,272,640],[34,264,144,576],[34,520,144,320],[258,40,144,576],[258,72,144,544]]
theorem q0n10c5_eq : shortlistM 5 sc0 q0n10 = q0n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n10_ok : split4 5 3 sc0 q0n10=true := by
  unfold split4; rw [q0n10c3_eq,q0n10c5_eq]; decide +kernel
def q0n11 : List Nat := [257,514,132,40]
def q0n11c3 : List (List Nat) := [[12,48,320,640],[20,136,544,320],[36,72,272,640],[36,136,272,576],[36,136,528,320],[260,72,48,640],[260,136,48,576],[516,136,48,320]]
theorem q0n11c3_eq : shortlistM 3 sc0 q0n11 = q0n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n11c5 : List (List Nat) := [[130,72,272,544],[258,72,48,640],[258,136,48,576]]
theorem q0n11c5_eq : shortlistM 5 sc0 q0n11 = q0n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n11_ok : split4 5 3 sc0 q0n11=true := by
  unfold split4; rw [q0n11c3_eq,q0n11c5_eq]; decide +kernel
def q0n12 : List Nat := [513,10,36,384]
def q0n12c3 : List (List Nat) := [[260,40,80,640],[260,72,48,640],[260,72,528,160],[260,136,48,576]]
theorem q0n12c3_eq : shortlistM 3 sc0 q0n12 = q0n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n12c5 : List (List Nat) := [[258,40,80,640],[258,72,48,640],[258,72,528,160],[258,136,48,576]]
theorem q0n12c5_eq : shortlistM 5 sc0 q0n12 = q0n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n12_ok : split4 5 3 sc0 q0n12=true := by
  unfold split4; rw [q0n12c3_eq,q0n12c5_eq]; decide +kernel
def q0n13 : List Nat := [513,10,132,288]
def q0n13c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,272,160,576],[12,272,544,192],[12,528,160,320],[36,72,528,384],[36,136,272,576],[36,136,528,320],[260,40,528,192],[260,72,528,160],[260,136,48,576],[260,136,80,544],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q0n13c3_eq : shortlistM 3 sc0 q0n13 = q0n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n13c5 : List (List Nat) := [[258,40,528,192],[258,72,528,160],[258,136,48,576],[258,136,80,544]]
theorem q0n13c5_eq : shortlistM 5 sc0 q0n13 = q0n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n13_ok : split4 5 3 sc0 q0n13=true := by
  unfold split4; rw [q0n13c3_eq,q0n13c5_eq]; decide +kernel
def q0n14 : List Nat := [513,10,260,160]
def q0n14c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192],[12,528,288,192],[36,264,528,192],[516,40,272,192],[516,264,48,192]]
theorem q0n14c3_eq : shortlistM 3 sc0 q0n14 = q0n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n14c5 : List (List Nat) := [[34,264,528,192],[130,40,272,576],[130,40,528,320],[130,264,48,576]]
theorem q0n14c5_eq : shortlistM 5 sc0 q0n14 = q0n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n14_ok : split4 5 3 sc0 q0n14=true := by
  unfold split4; rw [q0n14c3_eq,q0n14c5_eq]; decide +kernel
def q0n15 : List Nat := [513,34,12,384]
def q0n15c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[36,136,272,576],[36,136,528,320],[260,72,528,160],[260,136,48,576]]
theorem q0n15c3_eq : shortlistM 3 sc0 q0n15 = q0n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n15c5 : List (List Nat) := [[10,272,160,576],[10,528,160,320],[66,136,528,288],[66,264,528,160],[258,72,528,160],[258,136,48,576]]
theorem q0n15c5_eq : shortlistM 5 sc0 q0n15 = q0n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n15_ok : split4 5 3 sc0 q0n15=true := by
  unfold split4; rw [q0n15c3_eq,q0n15c5_eq]; decide +kernel
def q0n16 : List Nat := [513,34,132,264]
def q0n16c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[260,40,144,576],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,136,80,544]]
theorem q0n16c3_eq : shortlistM 3 sc0 q0n16 = q0n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n16c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[258,40,144,576],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[514,40,144,320],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q0n16c5_eq : shortlistM 5 sc0 q0n16 = q0n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n16_ok : split4 5 3 sc0 q0n16=true := by
  unfold split4; rw [q0n16c3_eq,q0n16c5_eq]; decide +kernel
def q0n17 : List Nat := [513,34,260,136]
def q0n17c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[36,264,144,576]]
theorem q0n17c3_eq : shortlistM 3 sc0 q0n17 = q0n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n17c5 : List (List Nat) := [[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,528,160,320],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[258,40,144,576],[258,72,144,544],[258,72,528,160],[514,40,144,320],[514,72,144,288],[514,72,272,160]]
theorem q0n17c5_eq : shortlistM 5 sc0 q0n17 = q0n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n17_ok : split4 5 3 sc0 q0n17=true := by
  unfold split4; rw [q0n17c3_eq,q0n17c5_eq]; decide +kernel
def q0n18 : List Nat := [513,130,12,288]
def q0n18c3 : List (List Nat) := [[132,40,272,576],[132,40,528,320],[132,264,48,576],[132,520,48,320],[260,40,528,192],[260,72,528,160],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q0n18c3_eq : shortlistM 3 sc0 q0n18 = q0n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n18c5 : List (List Nat) := [[10,272,160,576],[10,528,160,320],[34,136,272,576],[34,136,528,320],[34,264,528,192],[34,520,272,192],[66,264,528,160],[66,520,272,160],[258,40,528,192],[258,72,528,160],[258,136,48,576],[258,520,48,192],[258,520,80,160]]
theorem q0n18c5_eq : shortlistM 5 sc0 q0n18 = q0n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n18_ok : split4 5 3 sc0 q0n18=true := by
  unfold split4; rw [q0n18c3_eq,q0n18c5_eq]; decide +kernel
def q0n19 : List Nat := [513,130,36,264]
def q0n19c3 : List (List Nat) := [[260,40,144,576],[260,72,528,160],[260,136,48,576],[260,520,80,160]]
theorem q0n19c3_eq : shortlistM 3 sc0 q0n19 = q0n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n19c5 : List (List Nat) := [[10,48,576,384],[10,272,160,576],[10,528,160,320],[34,72,528,384],[34,136,272,576],[34,136,528,320],[34,520,80,384],[34,520,144,320],[258,40,144,576],[258,72,528,160],[258,136,48,576],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,72,48,384],[514,72,272,160],[514,136,48,320]]
theorem q0n19c5_eq : shortlistM 5 sc0 q0n19 = q0n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n19_ok : split4 5 3 sc0 q0n19=true := by
  unfold split4; rw [q0n19c3_eq,q0n19c5_eq]; decide +kernel
def q0n20 : List Nat := [513,130,260,40]
def q0n20c3 : List (List Nat) := [[132,264,48,576],[516,72,48,384],[516,72,272,160]]
theorem q0n20c3_eq : shortlistM 3 sc0 q0n20 = q0n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n20c5 : List (List Nat) := [[10,48,576,384],[10,272,160,576],[10,528,160,320],[34,72,528,384],[66,264,528,160],[258,72,528,160],[514,72,48,384],[514,72,272,160]]
theorem q0n20c5_eq : shortlistM 5 sc0 q0n20 = q0n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n20_ok : split4 5 3 sc0 q0n20=true := by
  unfold split4; rw [q0n20c3_eq,q0n20c5_eq]; decide +kernel
def q0n21 : List Nat := [513,258,12,160]
def q0n21c3 : List (List Nat) := [[20,136,288,576],[20,520,288,192],[36,136,272,576],[36,136,528,320],[36,264,528,192],[36,520,272,192],[132,40,272,576],[132,40,528,320],[132,264,48,576],[132,520,48,320],[260,40,528,192],[260,136,48,576],[260,520,48,192],[516,40,272,192],[516,136,48,320],[516,264,48,192]]
theorem q0n21c3_eq : shortlistM 3 sc0 q0n21 = q0n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n21c5 : List (List Nat) := [[10,528,288,192],[34,136,272,576],[34,136,528,320],[34,264,528,192],[34,520,272,192]]
theorem q0n21c5_eq : shortlistM 5 sc0 q0n21 = q0n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n21_ok : split4 5 3 sc0 q0n21=true := by
  unfold split4; rw [q0n21c3_eq,q0n21c5_eq]; decide +kernel
def q0n22 : List Nat := [513,258,36,136]
def q0n22c3 : List (List Nat) := [[12,144,288,576],[132,40,272,576],[132,40,528,320],[132,72,528,288]]
theorem q0n22c3_eq : shortlistM 3 sc0 q0n22 = q0n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n22c5 : List (List Nat) := [[10,144,288,576],[34,72,528,384],[34,264,144,576],[34,520,144,320],[514,40,144,320],[514,72,144,288]]
theorem q0n22c5_eq : shortlistM 5 sc0 q0n22 = q0n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n22_ok : split4 5 3 sc0 q0n22=true := by
  unfold split4; rw [q0n22c3_eq,q0n22c5_eq]; decide +kernel
def q0n23 : List Nat := [513,258,132,40]
def q0n23c3 : List (List Nat) := [[12,48,576,384],[20,136,288,576],[36,72,528,384],[36,136,272,576],[36,136,528,320],[260,136,48,576],[516,72,48,384],[516,136,48,320]]
theorem q0n23c3_eq : shortlistM 3 sc0 q0n23 = q0n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
def q0n23c5 : List (List Nat) := [[130,72,528,288],[514,72,48,384],[514,136,48,320]]
theorem q0n23c5_eq : shortlistM 5 sc0 q0n23 = q0n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n23_ok : split4 5 3 sc0 q0n23=true := by
  unfold split4; rw [q0n23c3_eq,q0n23c5_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 80)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19,q0n20,q0n21,q0n22,q0n23] := by rw [opts80_eq]; decide +kernel
theorem q0ok : checkFirst4 5 80 3 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,q0n20_ok,q0n21_ok,q0n22_ok,q0n23_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
