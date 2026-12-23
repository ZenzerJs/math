import Four4444C3X9X20X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc0 : List Nat := [129,10,20,768]
def q0ac9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,36,272,640],[66,36,528,384],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q0ac9_eq : (opts9.filter (looseApart sc0)) = q0ac9 := by decide +kernel
def q0ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,272,640],[68,40,528,384],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q0ac3_eq : (opts3.filter (looseApart sc0)) = q0ac3 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [257,34,72,640]
def q0n0c9 : List (List Nat) := [[18,36,576,384],[66,36,528,384],[130,36,528,320],[130,516,80,288],[514,36,80,384]]
theorem q0n0c9_eq : shortlistM 9 sc0 q0n0 = q0n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n0c3 : List (List Nat) := [[12,80,544,384],[36,136,528,320],[36,520,80,384],[516,40,80,384],[516,136,80,288]]
theorem q0n0c3_eq : shortlistM 3 sc0 q0n0 = q0n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n0_ok : split4 9 3 sc0 q0n0=true := by
  unfold split4; rw [q0n0c3_eq,q0n0c9_eq]; decide +kernel
def q0n1 : List Nat := [257,34,136,576]
def q0n1c9 : List (List Nat) := [[66,36,272,640],[66,36,528,384],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[130,36,528,320]]
theorem q0n1c9_eq : shortlistM 9 sc0 q0n1 = q0n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n1c3 : List (List Nat) := [[12,144,544,320],[12,528,160,320],[36,72,272,640],[36,72,528,384],[36,520,144,320],[260,72,144,544],[260,72,528,160],[516,40,144,320],[516,72,144,288],[516,72,272,160]]
theorem q0n1c3_eq : shortlistM 3 sc0 q0n1 = q0n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n1_ok : split4 9 3 sc0 q0n1=true := by
  unfold split4; rw [q0n1c3_eq,q0n1c9_eq]; decide +kernel
def q0n2 : List Nat := [257,34,520,192]
def q0n2c9 : List (List Nat) := [[18,260,160,576],[18,516,160,320],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[514,260,80,160]]
theorem q0n2c9_eq : shortlistM 9 sc0 q0n2 = q0n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n2c3 : List (List Nat) := [[12,80,288,640],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[260,72,144,544],[260,72,528,160],[260,136,80,544],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,264,80,160]]
theorem q0n2c3_eq : shortlistM 3 sc0 q0n2 = q0n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n2_ok : split4 9 3 sc0 q0n2=true := by
  unfold split4; rw [q0n2c3_eq,q0n2c9_eq]; decide +kernel
def q0n3 : List Nat := [257,66,40,640]
def q0n3c9 : List (List Nat) := [[18,68,544,384],[34,68,528,384],[130,68,528,288],[130,516,48,320],[514,68,48,384]]
theorem q0n3c9_eq : shortlistM 9 sc0 q0n3 = q0n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n3c3 : List (List Nat) := [[12,48,576,384],[68,136,528,288],[68,520,48,384],[516,72,48,384],[516,136,48,320]]
theorem q0n3c3_eq : shortlistM 3 sc0 q0n3 = q0n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n3_ok : split4 9 3 sc0 q0n3=true := by
  unfold split4; rw [q0n3c3_eq,q0n3c9_eq]; decide +kernel
def q0n4 : List Nat := [257,66,136,544]
def q0n4c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,260,144,576],[34,260,528,192],[34,516,144,320],[34,516,272,192],[130,68,528,288]]
theorem q0n4c9_eq : shortlistM 9 sc0 q0n4 = q0n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n4c3 : List (List Nat) := [[12,144,288,576],[12,528,288,192],[68,40,272,640],[68,40,528,384],[68,520,144,288],[260,40,144,576],[260,40,528,192],[516,40,144,320],[516,40,272,192],[516,72,144,288]]
theorem q0n4c3_eq : shortlistM 3 sc0 q0n4 = q0n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n4_ok : split4 9 3 sc0 q0n4=true := by
  unfold split4; rw [q0n4c3_eq,q0n4c9_eq]; decide +kernel
def q0n5 : List Nat := [257,66,520,160]
def q0n5c9 : List (List Nat) := [[18,260,544,192],[18,516,288,192],[34,260,144,576],[34,260,528,192],[34,516,144,320],[34,516,272,192],[514,260,48,192]]
theorem q0n5c9_eq : shortlistM 9 sc0 q0n5 = q0n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n5c3 : List (List Nat) := [[12,48,320,640],[12,144,288,576],[12,144,544,320],[12,272,544,192],[12,528,288,192],[260,40,144,576],[260,40,528,192],[260,136,48,576],[516,40,144,320],[516,40,272,192],[516,136,48,320],[516,264,48,192]]
theorem q0n5c3_eq : shortlistM 3 sc0 q0n5 = q0n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n5_ok : split4 9 3 sc0 q0n5=true := by
  unfold split4; rw [q0n5c3_eq,q0n5c9_eq]; decide +kernel
def q0n6 : List Nat := [257,130,40,576]
def q0n6c9 : List (List Nat) := [[18,132,544,320],[18,516,160,320],[34,132,528,320],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,272,160],[514,132,48,320]]
theorem q0n6c9_eq : shortlistM 9 sc0 q0n6 = q0n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n6c3 : List (List Nat) := [[132,72,272,544],[132,72,528,288],[260,72,48,640],[260,72,528,160],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q0n6c3_eq : shortlistM 3 sc0 q0n6 = q0n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n6_ok : split4 9 3 sc0 q0n6=true := by
  unfold split4; rw [q0n6c3_eq,q0n6c9_eq]; decide +kernel
def q0n7 : List Nat := [257,130,72,544]
def q0n7c9 : List (List Nat) := [[18,132,288,576],[18,516,288,192],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,528,192],[34,516,80,384],[34,516,272,192],[66,132,528,288],[514,132,80,288]]
theorem q0n7c9_eq : shortlistM 9 sc0 q0n7 = q0n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n7c3 : List (List Nat) := [[132,40,272,576],[132,40,528,320],[260,40,80,640],[260,40,528,192],[516,40,80,384],[516,40,272,192],[516,136,80,288]]
theorem q0n7c3_eq : shortlistM 3 sc0 q0n7 = q0n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n7_ok : split4 9 3 sc0 q0n7=true := by
  unfold split4; rw [q0n7c3_eq,q0n7c9_eq]; decide +kernel
def q0n8 : List Nat := [257,514,40,192]
def q0n8c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,516,160,320],[66,132,272,544],[66,132,528,288],[66,260,528,160],[66,516,272,160],[130,68,272,544],[130,68,528,288],[258,68,528,160]]
theorem q0n8c9_eq : shortlistM 9 sc0 q0n8 = q0n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n8c3 : List (List Nat) := [[12,272,160,576],[12,528,160,320],[68,520,272,160],[132,72,272,544],[132,72,528,288],[260,72,528,160],[516,72,272,160]]
theorem q0n8c3_eq : shortlistM 3 sc0 q0n8 = q0n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n8_ok : split4 9 3 sc0 q0n8=true := by
  unfold split4; rw [q0n8c3_eq,q0n8c9_eq]; decide +kernel
def q0n9 : List Nat := [257,514,72,160]
def q0n9c9 : List (List Nat) := [[18,36,320,640],[18,132,288,576],[18,132,544,320],[18,260,544,192],[18,516,288,192],[34,132,272,576],[34,132,528,320],[34,260,528,192],[34,516,272,192],[130,36,272,576],[130,36,528,320],[258,36,528,192]]
theorem q0n9c9_eq : shortlistM 9 sc0 q0n9 = q0n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n9c3 : List (List Nat) := [[12,272,544,192],[12,528,288,192],[36,520,272,192],[132,40,272,576],[132,40,528,320],[260,40,528,192],[516,40,272,192]]
theorem q0n9c3_eq : shortlistM 3 sc0 q0n9 = q0n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n9_ok : split4 9 3 sc0 q0n9=true := by
  unfold split4; rw [q0n9c3_eq,q0n9c9_eq]; decide +kernel
def q0n10 : List Nat := [513,34,72,384]
def q0n10c9 : List (List Nat) := [[18,36,320,640],[66,36,272,640],[130,36,272,576],[130,260,80,544],[258,36,80,640]]
theorem q0n10c9_eq : shortlistM 9 sc0 q0n10 = q0n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n10c3 : List (List Nat) := [[12,80,288,640],[36,136,272,576],[36,264,80,640],[260,40,80,640],[260,136,80,544]]
theorem q0n10c3_eq : shortlistM 3 sc0 q0n10 = q0n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n10_ok : split4 9 3 sc0 q0n10=true := by
  unfold split4; rw [q0n10c3_eq,q0n10c9_eq]; decide +kernel
def q0n11 : List Nat := [513,34,136,320]
def q0n11c9 : List (List Nat) := [[66,36,272,640],[66,36,528,384],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[130,36,272,576]]
theorem q0n11c9_eq : shortlistM 9 sc0 q0n11 = q0n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n11c3 : List (List Nat) := [[12,144,288,576],[12,272,160,576],[36,72,272,640],[36,72,528,384],[36,264,144,576],[260,40,144,576],[260,72,144,544],[260,72,528,160],[516,72,144,288],[516,72,272,160]]
theorem q0n11c3_eq : shortlistM 3 sc0 q0n11 = q0n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n11_ok : split4 9 3 sc0 q0n11=true := by
  unfold split4; rw [q0n11c3_eq,q0n11c9_eq]; decide +kernel
def q0n12 : List Nat := [513,34,264,192]
def q0n12c9 : List (List Nat) := [[18,260,160,576],[18,516,160,320],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[258,516,80,160]]
theorem q0n12c9_eq : shortlistM 9 sc0 q0n12 = q0n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n12c3 : List (List Nat) := [[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,520,80,160],[516,72,144,288],[516,72,272,160],[516,136,80,288]]
theorem q0n12c3_eq : shortlistM 3 sc0 q0n12 = q0n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n12_ok : split4 9 3 sc0 q0n12=true := by
  unfold split4; rw [q0n12c3_eq,q0n12c9_eq]; decide +kernel
def q0n13 : List Nat := [513,66,40,384]
def q0n13c9 : List (List Nat) := [[18,68,288,640],[34,68,272,640],[130,68,272,544],[130,260,48,576],[258,68,48,640]]
theorem q0n13c9_eq : shortlistM 9 sc0 q0n13 = q0n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n13c3 : List (List Nat) := [[12,48,320,640],[68,136,272,544],[68,264,48,640],[260,72,48,640],[260,136,48,576]]
theorem q0n13c3_eq : shortlistM 3 sc0 q0n13 = q0n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n13_ok : split4 9 3 sc0 q0n13=true := by
  unfold split4; rw [q0n13c3_eq,q0n13c9_eq]; decide +kernel
def q0n14 : List Nat := [513,66,136,288]
def q0n14c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,260,144,576],[34,260,528,192],[34,516,144,320],[34,516,272,192],[130,68,272,544]]
theorem q0n14c9_eq : shortlistM 9 sc0 q0n14 = q0n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n14c3 : List (List Nat) := [[12,144,544,320],[12,272,544,192],[68,40,272,640],[68,40,528,384],[68,264,144,544],[260,40,144,576],[260,40,528,192],[260,72,144,544],[516,40,144,320],[516,40,272,192]]
theorem q0n14c3_eq : shortlistM 3 sc0 q0n14 = q0n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n14_ok : split4 9 3 sc0 q0n14=true := by
  unfold split4; rw [q0n14c3_eq,q0n14c9_eq]; decide +kernel
def q0n15 : List Nat := [513,66,264,160]
def q0n15c9 : List (List Nat) := [[18,260,544,192],[18,516,288,192],[34,260,144,576],[34,260,528,192],[34,516,144,320],[34,516,272,192],[258,516,48,192]]
theorem q0n15c9_eq : shortlistM 9 sc0 q0n15 = q0n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n15c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[12,144,544,320],[12,272,544,192],[12,528,288,192],[260,40,144,576],[260,40,528,192],[260,136,48,576],[260,520,48,192],[516,40,144,320],[516,40,272,192],[516,136,48,320]]
theorem q0n15c3_eq : shortlistM 3 sc0 q0n15 = q0n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n15_ok : split4 9 3 sc0 q0n15=true := by
  unfold split4; rw [q0n15c3_eq,q0n15c9_eq]; decide +kernel
def q0n16 : List Nat := [513,130,40,320]
def q0n16c9 : List (List Nat) := [[18,132,288,576],[18,260,160,576],[34,132,272,576],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,272,160],[258,132,48,576]]
theorem q0n16c9_eq : shortlistM 9 sc0 q0n16 = q0n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n16c3 : List (List Nat) := [[132,72,272,544],[132,72,528,288],[260,72,48,640],[260,72,528,160],[260,136,48,576],[516,72,48,384],[516,72,272,160]]
theorem q0n16c3_eq : shortlistM 3 sc0 q0n16 = q0n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n16_ok : split4 9 3 sc0 q0n16=true := by
  unfold split4; rw [q0n16c3_eq,q0n16c9_eq]; decide +kernel
def q0n17 : List Nat := [513,130,72,288]
def q0n17c9 : List (List Nat) := [[18,132,544,320],[18,260,544,192],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,528,192],[34,516,80,384],[34,516,272,192],[66,132,272,544],[258,132,80,544]]
theorem q0n17c9_eq : shortlistM 9 sc0 q0n17 = q0n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n17c3 : List (List Nat) := [[132,40,272,576],[132,40,528,320],[260,40,80,640],[260,40,528,192],[260,136,80,544],[516,40,80,384],[516,40,272,192]]
theorem q0n17c3_eq : shortlistM 3 sc0 q0n17 = q0n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n17_ok : split4 9 3 sc0 q0n17=true := by
  unfold split4; rw [q0n17c3_eq,q0n17c9_eq]; decide +kernel
def q0n18 : List Nat := [513,258,40,192]
def q0n18c9 : List (List Nat) := [[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,516,160,320],[66,132,272,544],[66,132,528,288],[66,260,528,160],[66,516,272,160],[130,68,272,544],[130,68,528,288],[514,68,272,160]]
theorem q0n18c9_eq : shortlistM 9 sc0 q0n18 = q0n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n18c3 : List (List Nat) := [[12,272,160,576],[12,528,160,320],[68,264,528,160],[132,72,272,544],[132,72,528,288],[260,72,528,160],[516,72,272,160]]
theorem q0n18c3_eq : shortlistM 3 sc0 q0n18 = q0n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n18_ok : split4 9 3 sc0 q0n18=true := by
  unfold split4; rw [q0n18c3_eq,q0n18c9_eq]; decide +kernel
def q0n19 : List Nat := [513,258,72,160]
def q0n19c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[18,132,544,320],[18,260,544,192],[18,516,288,192],[34,132,272,576],[34,132,528,320],[34,260,528,192],[34,516,272,192],[130,36,272,576],[130,36,528,320],[514,36,272,192]]
theorem q0n19c9_eq : shortlistM 9 sc0 q0n19 = q0n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n19c3 : List (List Nat) := [[12,272,544,192],[12,528,288,192],[36,264,528,192],[132,40,272,576],[132,40,528,320],[260,40,528,192],[516,40,272,192]]
theorem q0n19c3_eq : shortlistM 3 sc0 q0n19 = q0n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n19_ok : split4 9 3 sc0 q0n19=true := by
  unfold split4; rw [q0n19c3_eq,q0n19c9_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 20)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19] := by rw [opts20_eq]; decide +kernel
theorem q0ok : checkFirst4 9 20 3 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
