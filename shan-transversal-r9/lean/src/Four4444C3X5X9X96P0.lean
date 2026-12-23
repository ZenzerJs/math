import Four4444C3X5X9X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc0 : List Nat := [129,10,20,768]
def q0ac9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,36,272,640],[66,36,528,384],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q0ac9_eq : (opts9.filter (looseApart sc0)) = q0ac9 := by decide +kernel
def q0ac5 : List (List Nat) := [[18,40,320,640],[18,40,576,384],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,272,640],[34,72,528,384],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,272,640],[66,40,528,384],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q0ac5_eq : (opts5.filter (looseApart sc0)) = q0ac5 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [12,48,320,640]
def q0n0c9 : List (List Nat) := [[34,68,528,384],[34,516,80,384],[66,36,528,384],[66,132,528,288],[514,36,80,384],[514,132,80,288]]
theorem q0n0c9_eq : shortlistM 9 sc0 q0n0 = q0n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n0c5 : List (List Nat) := [[34,520,80,384],[66,40,528,384],[514,40,80,384]]
theorem q0n0c5_eq : shortlistM 5 sc0 q0n0 = q0n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n0_ok : split4 9 5 sc0 q0n0=true := by
  unfold split4; rw [q0n0c5_eq,q0n0c9_eq]; decide +kernel
def q0n1 : List Nat := [12,48,576,384]
def q0n1c9 : List (List Nat) := [[34,68,272,640],[34,260,80,640],[66,36,272,640],[66,132,272,544],[258,36,80,640],[258,132,80,544]]
theorem q0n1c9_eq : shortlistM 9 sc0 q0n1 = q0n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n1c5 : List (List Nat) := [[34,264,80,640],[66,40,272,640],[258,40,80,640]]
theorem q0n1c5_eq : shortlistM 5 sc0 q0n1 = q0n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n1_ok : split4 9 5 sc0 q0n1=true := by
  unfold split4; rw [q0n1c5_eq,q0n1c9_eq]; decide +kernel
def q0n2 : List Nat := [12,80,288,640]
def q0n2c9 : List (List Nat) := [[34,68,528,384],[34,132,528,320],[66,36,528,384],[66,516,48,384],[514,68,48,384],[514,132,48,320]]
theorem q0n2c9_eq : shortlistM 9 sc0 q0n2 = q0n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n2c5 : List (List Nat) := [[34,72,528,384],[66,520,48,384],[514,72,48,384]]
theorem q0n2c5_eq : shortlistM 5 sc0 q0n2 = q0n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n2_ok : split4 9 5 sc0 q0n2=true := by
  unfold split4; rw [q0n2c5_eq,q0n2c9_eq]; decide +kernel
def q0n3 : List Nat := [12,80,544,384]
def q0n3c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576],[66,36,272,640],[66,260,48,640],[258,68,48,640],[258,132,48,576]]
theorem q0n3c9_eq : shortlistM 9 sc0 q0n3 = q0n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n3c5 : List (List Nat) := [[34,72,272,640],[66,264,48,640],[258,72,48,640]]
theorem q0n3c5_eq : shortlistM 5 sc0 q0n3 = q0n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n3_ok : split4 9 5 sc0 q0n3=true := by
  unfold split4; rw [q0n3c5_eq,q0n3c9_eq]; decide +kernel
def q0n4 : List Nat := [12,144,288,576]
def q0n4c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,132,528,320],[66,36,272,640],[66,36,528,384],[66,132,272,544],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,80,544],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,132,48,320]]
theorem q0n4c9_eq : shortlistM 9 sc0 q0n4 = q0n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n4c5 : List (List Nat) := [[34,136,528,320],[34,264,80,640],[34,264,528,192],[34,520,80,384],[34,520,272,192],[66,136,272,544],[66,264,48,640],[66,264,528,160],[66,520,48,384],[66,520,272,160],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q0n4c5_eq : shortlistM 5 sc0 q0n4 = q0n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n4_ok : split4 9 5 sc0 q0n4=true := by
  unfold split4; rw [q0n4c5_eq,q0n4c9_eq]; decide +kernel
def q0n5 : List Nat := [12,144,544,320]
def q0n5c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,132,272,576],[66,36,272,640],[66,36,528,384],[66,132,528,288],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,48,576],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,132,80,288]]
theorem q0n5c9_eq : shortlistM 9 sc0 q0n5 = q0n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n5c5 : List (List Nat) := [[34,136,272,576],[34,264,80,640],[34,264,528,192],[34,520,80,384],[34,520,272,192],[66,136,528,288],[66,264,48,640],[66,264,528,160],[66,520,48,384],[66,520,272,160],[258,136,48,576],[258,520,48,192],[258,520,80,160],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q0n5c5_eq : shortlistM 5 sc0 q0n5 = q0n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n5_ok : split4 9 5 sc0 q0n5=true := by
  unfold split4; rw [q0n5c5_eq,q0n5c9_eq]; decide +kernel
def q0n6 : List Nat := [12,272,160,576]
def q0n6c9 : List (List Nat) := [[34,260,528,192],[258,36,528,192],[514,260,48,192]]
theorem q0n6c9_eq : shortlistM 9 sc0 q0n6 = q0n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n6c5 : List (List Nat) := [[34,136,528,320],[34,264,528,192],[258,40,528,192],[258,520,48,192],[514,136,48,320],[514,264,48,192]]
theorem q0n6c5_eq : shortlistM 5 sc0 q0n6 = q0n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n6_ok : split4 9 5 sc0 q0n6=true := by
  unfold split4; rw [q0n6c5_eq,q0n6c9_eq]; decide +kernel
def q0n7 : List Nat := [12,272,544,192]
def q0n7c9 : List (List Nat) := [[66,260,528,160],[258,68,528,160],[514,260,80,160]]
theorem q0n7c9_eq : shortlistM 9 sc0 q0n7 = q0n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n7c5 : List (List Nat) := [[66,136,528,288],[66,264,528,160],[258,72,528,160],[258,520,80,160],[514,136,80,288],[514,264,80,160]]
theorem q0n7c5_eq : shortlistM 5 sc0 q0n7 = q0n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n7_ok : split4 9 5 sc0 q0n7=true := by
  unfold split4; rw [q0n7c5_eq,q0n7c9_eq]; decide +kernel
def q0n8 : List Nat := [12,528,160,320]
def q0n8c9 : List (List Nat) := [[34,516,272,192],[258,516,48,192],[514,36,272,192]]
theorem q0n8c9_eq : shortlistM 9 sc0 q0n8 = q0n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n8c5 : List (List Nat) := [[34,136,272,576],[34,520,272,192],[258,136,48,576],[258,520,48,192],[514,40,272,192],[514,264,48,192]]
theorem q0n8c5_eq : shortlistM 5 sc0 q0n8 = q0n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n8_ok : split4 9 5 sc0 q0n8=true := by
  unfold split4; rw [q0n8c5_eq,q0n8c9_eq]; decide +kernel
def q0n9 : List Nat := [12,528,288,192]
def q0n9c9 : List (List Nat) := [[66,516,272,160],[258,516,80,160],[514,68,272,160]]
theorem q0n9c9_eq : shortlistM 9 sc0 q0n9 = q0n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n9c5 : List (List Nat) := [[66,136,272,544],[66,520,272,160],[258,136,80,544],[258,520,80,160],[514,72,272,160],[514,264,80,160]]
theorem q0n9c5_eq : shortlistM 5 sc0 q0n9 = q0n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n9_ok : split4 9 5 sc0 q0n9=true := by
  unfold split4; rw [q0n9c5_eq,q0n9c9_eq]; decide +kernel
def q0n10 : List Nat := [36,72,272,640]
def q0n10c9 : List (List Nat) := [[18,68,544,384],[34,68,528,384]]
theorem q0n10c9_eq : shortlistM 9 sc0 q0n10 = q0n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n10c5 : List (List Nat) := [[18,40,576,384],[18,136,288,576],[18,136,544,320],[34,136,528,320],[34,520,80,384],[514,40,80,384],[514,136,80,288]]
theorem q0n10c5_eq : shortlistM 5 sc0 q0n10 = q0n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n10_ok : split4 9 5 sc0 q0n10=true := by
  unfold split4; rw [q0n10c5_eq,q0n10c9_eq]; decide +kernel
def q0n11 : List Nat := [36,72,528,384]
def q0n11c9 : List (List Nat) := [[18,68,288,640],[34,68,272,640]]
theorem q0n11c9_eq : shortlistM 9 sc0 q0n11 = q0n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n11c5 : List (List Nat) := [[18,40,320,640],[18,136,288,576],[18,136,544,320],[34,136,272,576],[34,264,80,640],[258,40,80,640],[258,136,80,544]]
theorem q0n11c5_eq : shortlistM 5 sc0 q0n11 = q0n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n11_ok : split4 9 5 sc0 q0n11=true := by
  unfold split4; rw [q0n11c5_eq,q0n11c9_eq]; decide +kernel
def q0n12 : List Nat := [36,136,272,576]
def q0n12c9 : List (List Nat) := [[34,68,528,384]]
theorem q0n12c9_eq : shortlistM 9 sc0 q0n12 = q0n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n12c5 : List (List Nat) := [[34,72,528,384],[34,520,144,320]]
theorem q0n12c5_eq : shortlistM 5 sc0 q0n12 = q0n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n12_ok : split4 9 5 sc0 q0n12=true := by
  unfold split4; rw [q0n12c5_eq,q0n12c9_eq]; decide +kernel
def q0n13 : List Nat := [36,136,528,320]
def q0n13c9 : List (List Nat) := [[34,68,272,640]]
theorem q0n13c9_eq : shortlistM 9 sc0 q0n13 = q0n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n13c5 : List (List Nat) := [[34,72,272,640],[34,264,144,576]]
theorem q0n13c5_eq : shortlistM 5 sc0 q0n13 = q0n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n13_ok : split4 9 5 sc0 q0n13=true := by
  unfold split4; rw [q0n13c5_eq,q0n13c9_eq]; decide +kernel
def q0n14 : List Nat := [36,264,80,640]
def q0n14c9 : List (List Nat) := [[18,68,544,384],[18,132,288,576],[18,132,544,320],[34,68,528,384],[34,132,528,320],[34,516,144,320]]
theorem q0n14c9_eq : shortlistM 9 sc0 q0n14 = q0n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n14c5 : List (List Nat) := [[18,72,544,384],[34,72,528,384],[34,520,144,320]]
theorem q0n14c5_eq : shortlistM 5 sc0 q0n14 = q0n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n14_ok : split4 9 5 sc0 q0n14=true := by
  unfold split4; rw [q0n14c5_eq,q0n14c9_eq]; decide +kernel
def q0n15 : List Nat := [36,264,144,576]
def q0n15c9 : List (List Nat) := [[18,68,544,384],[18,132,544,320],[34,68,528,384],[34,132,528,320],[258,68,528,160],[258,132,80,544]]
theorem q0n15c9_eq : shortlistM 9 sc0 q0n15 = q0n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n15c5 : List (List Nat) := [[18,136,544,320],[18,520,160,320],[34,136,528,320],[34,520,80,384],[258,136,80,544],[258,520,80,160]]
theorem q0n15c5_eq : shortlistM 5 sc0 q0n15 = q0n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n15_ok : split4 9 5 sc0 q0n15=true := by
  unfold split4; rw [q0n15c5_eq,q0n15c9_eq]; decide +kernel
def q0n16 : List Nat := [36,264,528,192]
def q0n16c9 : List (List Nat) := [[18,516,160,320],[258,68,144,544],[258,516,80,160]]
theorem q0n16c9_eq : shortlistM 9 sc0 q0n16 = q0n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n16c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,520,160,320],[258,72,144,544],[258,136,80,544],[258,520,80,160]]
theorem q0n16c5_eq : shortlistM 5 sc0 q0n16 = q0n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n16_ok : split4 9 5 sc0 q0n16=true := by
  unfold split4; rw [q0n16c5_eq,q0n16c9_eq]; decide +kernel
def q0n17 : List Nat := [36,520,80,384]
def q0n17c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[18,132,544,320],[34,68,272,640],[34,132,272,576],[34,260,144,576]]
theorem q0n17c9_eq : shortlistM 9 sc0 q0n17 = q0n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n17c5 : List (List Nat) := [[18,72,288,640],[34,72,272,640],[34,264,144,576]]
theorem q0n17c5_eq : shortlistM 5 sc0 q0n17 = q0n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n17_ok : split4 9 5 sc0 q0n17=true := by
  unfold split4; rw [q0n17c5_eq,q0n17c9_eq]; decide +kernel
def q0n18 : List Nat := [36,520,144,320]
def q0n18c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[34,68,272,640],[34,132,272,576],[514,68,272,160],[514,132,80,288]]
theorem q0n18c9_eq : shortlistM 9 sc0 q0n18 = q0n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n18c5 : List (List Nat) := [[18,136,288,576],[18,264,160,576],[34,136,272,576],[34,264,80,640],[514,136,80,288],[514,264,80,160]]
theorem q0n18c5_eq : shortlistM 5 sc0 q0n18 = q0n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n18_ok : split4 9 5 sc0 q0n18=true := by
  unfold split4; rw [q0n18c5_eq,q0n18c9_eq]; decide +kernel
def q0n19 : List Nat := [36,520,272,192]
def q0n19c9 : List (List Nat) := [[18,260,160,576],[514,68,144,288],[514,260,80,160]]
theorem q0n19c9_eq : shortlistM 9 sc0 q0n19 = q0n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n19c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,160,576],[514,72,144,288],[514,136,80,288],[514,264,80,160]]
theorem q0n19c5_eq : shortlistM 5 sc0 q0n19 = q0n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n19_ok : split4 9 5 sc0 q0n19=true := by
  unfold split4; rw [q0n19c5_eq,q0n19c9_eq]; decide +kernel
def q0n20 : List Nat := [68,40,272,640]
def q0n20c9 : List (List Nat) := [[18,36,576,384],[66,36,528,384]]
theorem q0n20c9_eq : shortlistM 9 sc0 q0n20 = q0n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n20c5 : List (List Nat) := [[18,72,544,384],[18,136,288,576],[18,136,544,320],[66,136,528,288],[66,520,48,384],[514,72,48,384],[514,136,48,320]]
theorem q0n20c5_eq : shortlistM 5 sc0 q0n20 = q0n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n20_ok : split4 9 5 sc0 q0n20=true := by
  unfold split4; rw [q0n20c5_eq,q0n20c9_eq]; decide +kernel
def q0n21 : List Nat := [68,40,528,384]
def q0n21c9 : List (List Nat) := [[18,36,320,640],[66,36,272,640]]
theorem q0n21c9_eq : shortlistM 9 sc0 q0n21 = q0n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n21c5 : List (List Nat) := [[18,72,288,640],[18,136,288,576],[18,136,544,320],[66,136,272,544],[66,264,48,640],[258,72,48,640],[258,136,48,576]]
theorem q0n21c5_eq : shortlistM 5 sc0 q0n21 = q0n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n21_ok : split4 9 5 sc0 q0n21=true := by
  unfold split4; rw [q0n21c5_eq,q0n21c9_eq]; decide +kernel
def q0n22 : List Nat := [68,136,272,544]
def q0n22c9 : List (List Nat) := [[66,36,528,384]]
theorem q0n22c9_eq : shortlistM 9 sc0 q0n22 = q0n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n22c5 : List (List Nat) := [[66,40,528,384],[66,520,144,288]]
theorem q0n22c5_eq : shortlistM 5 sc0 q0n22 = q0n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n22_ok : split4 9 5 sc0 q0n22=true := by
  unfold split4; rw [q0n22c5_eq,q0n22c9_eq]; decide +kernel
def q0n23 : List Nat := [68,136,528,288]
def q0n23c9 : List (List Nat) := [[66,36,272,640]]
theorem q0n23c9_eq : shortlistM 9 sc0 q0n23 = q0n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n23c5 : List (List Nat) := [[66,40,272,640],[66,264,144,544]]
theorem q0n23c5_eq : shortlistM 5 sc0 q0n23 = q0n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n23_ok : split4 9 5 sc0 q0n23=true := by
  unfold split4; rw [q0n23c5_eq,q0n23c9_eq]; decide +kernel
def q0n24 : List Nat := [68,264,48,640]
def q0n24c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[18,132,544,320],[66,36,528,384],[66,132,528,288],[66,516,144,288]]
theorem q0n24c9_eq : shortlistM 9 sc0 q0n24 = q0n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n24c5 : List (List Nat) := [[18,40,576,384],[66,40,528,384],[66,520,144,288]]
theorem q0n24c5_eq : shortlistM 5 sc0 q0n24 = q0n24c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n24_ok : split4 9 5 sc0 q0n24=true := by
  unfold split4; rw [q0n24c5_eq,q0n24c9_eq]; decide +kernel
def q0n25 : List Nat := [68,264,144,544]
def q0n25c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[66,36,528,384],[66,132,528,288],[258,36,528,192],[258,132,48,576]]
theorem q0n25c9_eq : shortlistM 9 sc0 q0n25 = q0n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n25c5 : List (List Nat) := [[18,136,288,576],[18,520,288,192],[66,136,528,288],[66,520,48,384],[258,136,48,576],[258,520,48,192]]
theorem q0n25c5_eq : shortlistM 5 sc0 q0n25 = q0n25c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n25_ok : split4 9 5 sc0 q0n25=true := by
  unfold split4; rw [q0n25c5_eq,q0n25c9_eq]; decide +kernel
def q0n26 : List Nat := [68,264,528,160]
def q0n26c9 : List (List Nat) := [[18,516,288,192],[258,36,144,576],[258,516,48,192]]
theorem q0n26c9_eq : shortlistM 9 sc0 q0n26 = q0n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n26c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,520,288,192],[258,40,144,576],[258,136,48,576],[258,520,48,192]]
theorem q0n26c5_eq : shortlistM 5 sc0 q0n26 = q0n26c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n26_ok : split4 9 5 sc0 q0n26=true := by
  unfold split4; rw [q0n26c5_eq,q0n26c9_eq]; decide +kernel
def q0n27 : List Nat := [68,520,48,384]
def q0n27c9 : List (List Nat) := [[18,36,320,640],[18,132,288,576],[18,132,544,320],[66,36,272,640],[66,132,272,544],[66,260,144,544]]
theorem q0n27c9_eq : shortlistM 9 sc0 q0n27 = q0n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n27c5 : List (List Nat) := [[18,40,320,640],[66,40,272,640],[66,264,144,544]]
theorem q0n27c5_eq : shortlistM 5 sc0 q0n27 = q0n27c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n27_ok : split4 9 5 sc0 q0n27=true := by
  unfold split4; rw [q0n27c5_eq,q0n27c9_eq]; decide +kernel
def q0n28 : List Nat := [68,520,144,288]
def q0n28c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[66,36,272,640],[66,132,272,544],[514,36,272,192],[514,132,48,320]]
theorem q0n28c9_eq : shortlistM 9 sc0 q0n28 = q0n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n28c5 : List (List Nat) := [[18,136,544,320],[18,264,544,192],[66,136,272,544],[66,264,48,640],[514,136,48,320],[514,264,48,192]]
theorem q0n28c5_eq : shortlistM 5 sc0 q0n28 = q0n28c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n28_ok : split4 9 5 sc0 q0n28=true := by
  unfold split4; rw [q0n28c5_eq,q0n28c9_eq]; decide +kernel
def q0n29 : List Nat := [68,520,272,160]
def q0n29c9 : List (List Nat) := [[18,260,544,192],[514,36,144,320],[514,260,48,192]]
theorem q0n29c9_eq : shortlistM 9 sc0 q0n29 = q0n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n29c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,544,192],[514,40,144,320],[514,136,48,320],[514,264,48,192]]
theorem q0n29c5_eq : shortlistM 5 sc0 q0n29 = q0n29c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n29_ok : split4 9 5 sc0 q0n29=true := by
  unfold split4; rw [q0n29c5_eq,q0n29c9_eq]; decide +kernel
def q0n30 : List Nat := [132,40,272,576]
def q0n30c9 : List (List Nat) := [[514,68,48,384]]
theorem q0n30c9_eq : shortlistM 9 sc0 q0n30 = q0n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n30c5 : List (List Nat) := [[130,520,48,320],[514,72,48,384],[514,136,48,320]]
theorem q0n30c5_eq : shortlistM 5 sc0 q0n30 = q0n30c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n30_ok : split4 9 5 sc0 q0n30=true := by
  unfold split4; rw [q0n30c5_eq,q0n30c9_eq]; decide +kernel
def q0n31 : List Nat := [132,40,528,320]
def q0n31c9 : List (List Nat) := [[258,68,48,640]]
theorem q0n31c9_eq : shortlistM 9 sc0 q0n31 = q0n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n31c5 : List (List Nat) := [[130,264,48,576],[258,72,48,640],[258,136,48,576]]
theorem q0n31c5_eq : shortlistM 5 sc0 q0n31 = q0n31c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n31_ok : split4 9 5 sc0 q0n31=true := by
  unfold split4; rw [q0n31c5_eq,q0n31c9_eq]; decide +kernel
def q0n32 : List Nat := [132,72,272,544]
def q0n32c9 : List (List Nat) := [[514,36,80,384]]
theorem q0n32c9_eq : shortlistM 9 sc0 q0n32 = q0n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n32c5 : List (List Nat) := [[130,520,80,288],[514,40,80,384],[514,136,80,288]]
theorem q0n32c5_eq : shortlistM 5 sc0 q0n32 = q0n32c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n32_ok : split4 9 5 sc0 q0n32=true := by
  unfold split4; rw [q0n32c5_eq,q0n32c9_eq]; decide +kernel
def q0n33 : List Nat := [132,72,528,288]
def q0n33c9 : List (List Nat) := [[258,36,80,640]]
theorem q0n33c9_eq : shortlistM 9 sc0 q0n33 = q0n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n33c5 : List (List Nat) := [[130,264,80,544],[258,40,80,640],[258,136,80,544]]
theorem q0n33c5_eq : shortlistM 5 sc0 q0n33 = q0n33c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n33_ok : split4 9 5 sc0 q0n33=true := by
  unfold split4; rw [q0n33c5_eq,q0n33c9_eq]; decide +kernel
def q0n34 : List Nat := [132,264,48,576]
def q0n34c9 : List (List Nat) := [[258,68,144,544],[258,516,80,160]]
theorem q0n34c9_eq : shortlistM 9 sc0 q0n34 = q0n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n34c5 : List (List Nat) := [[258,520,80,160]]
theorem q0n34c5_eq : shortlistM 5 sc0 q0n34 = q0n34c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n34_ok : split4 9 5 sc0 q0n34=true := by
  unfold split4; rw [q0n34c5_eq,q0n34c9_eq]; decide +kernel
def q0n35 : List Nat := [132,264,80,544]
def q0n35c9 : List (List Nat) := [[258,36,144,576],[258,516,48,192]]
theorem q0n35c9_eq : shortlistM 9 sc0 q0n35 = q0n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n35c5 : List (List Nat) := [[258,520,48,192]]
theorem q0n35c5_eq : shortlistM 5 sc0 q0n35 = q0n35c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n35_ok : split4 9 5 sc0 q0n35=true := by
  unfold split4; rw [q0n35c5_eq,q0n35c9_eq]; decide +kernel
def q0n36 : List Nat := [132,520,48,320]
def q0n36c9 : List (List Nat) := [[514,68,144,288],[514,260,80,160]]
theorem q0n36c9_eq : shortlistM 9 sc0 q0n36 = q0n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n36c5 : List (List Nat) := [[514,264,80,160]]
theorem q0n36c5_eq : shortlistM 5 sc0 q0n36 = q0n36c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n36_ok : split4 9 5 sc0 q0n36=true := by
  unfold split4; rw [q0n36c5_eq,q0n36c9_eq]; decide +kernel
def q0n37 : List Nat := [132,520,80,288]
def q0n37c9 : List (List Nat) := [[514,36,144,320],[514,260,48,192]]
theorem q0n37c9_eq : shortlistM 9 sc0 q0n37 = q0n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n37c5 : List (List Nat) := [[514,264,48,192]]
theorem q0n37c5_eq : shortlistM 5 sc0 q0n37 = q0n37c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n37_ok : split4 9 5 sc0 q0n37=true := by
  unfold split4; rw [q0n37c5_eq,q0n37c9_eq]; decide +kernel
def q0n38 : List Nat := [260,40,80,640]
def q0n38c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[18,132,288,576],[18,132,544,320],[66,516,48,384],[130,516,48,320],[514,68,48,384],[514,132,48,320]]
theorem q0n38c9_eq : shortlistM 9 sc0 q0n38 = q0n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n38c5 : List (List Nat) := [[18,72,544,384],[66,520,48,384],[130,520,48,320],[514,72,48,384]]
theorem q0n38c5_eq : shortlistM 5 sc0 q0n38 = q0n38c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n38_ok : split4 9 5 sc0 q0n38=true := by
  unfold split4; rw [q0n38c5_eq,q0n38c9_eq]; decide +kernel
def q0n39 : List Nat := [260,40,144,576]
def q0n39c9 : List (List Nat) := [[18,68,544,384],[18,132,544,320],[66,132,272,544],[130,68,272,544],[514,68,48,384],[514,68,272,160],[514,132,48,320]]
theorem q0n39c9_eq : shortlistM 9 sc0 q0n39 = q0n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n39c5 : List (List Nat) := [[18,136,544,320],[18,520,160,320],[66,136,272,544],[66,520,48,384],[66,520,272,160],[130,520,48,320],[514,136,48,320]]
theorem q0n39c5_eq : shortlistM 5 sc0 q0n39 = q0n39c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n39_ok : split4 9 5 sc0 q0n39=true := by
  unfold split4; rw [q0n39c5_eq,q0n39c9_eq]; decide +kernel
def q0n40 : List Nat := [260,40,528,192]
def q0n40c9 : List (List Nat) := [[18,516,160,320],[66,516,272,160],[130,68,272,544],[514,68,272,160]]
theorem q0n40c9_eq : shortlistM 9 sc0 q0n40 = q0n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n40c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,520,160,320],[66,136,272,544],[66,520,272,160],[130,72,272,544],[514,72,272,160]]
theorem q0n40c5_eq : shortlistM 5 sc0 q0n40 = q0n40c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n40_ok : split4 9 5 sc0 q0n40=true := by
  unfold split4; rw [q0n40c5_eq,q0n40c9_eq]; decide +kernel
def q0n41 : List Nat := [260,72,48,640]
def q0n41c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[18,132,288,576],[18,132,544,320],[34,516,80,384],[130,516,80,288],[514,36,80,384],[514,132,80,288]]
theorem q0n41c9_eq : shortlistM 9 sc0 q0n41 = q0n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n41c5 : List (List Nat) := [[18,40,576,384],[34,520,80,384],[130,520,80,288],[514,40,80,384]]
theorem q0n41c5_eq : shortlistM 5 sc0 q0n41 = q0n41c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n41_ok : split4 9 5 sc0 q0n41=true := by
  unfold split4; rw [q0n41c5_eq,q0n41c9_eq]; decide +kernel
def q0n42 : List Nat := [260,72,144,544]
def q0n42c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[34,132,272,576],[130,36,272,576],[514,36,80,384],[514,36,272,192],[514,132,80,288]]
theorem q0n42c9_eq : shortlistM 9 sc0 q0n42 = q0n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n42c5 : List (List Nat) := [[18,136,288,576],[18,520,288,192],[34,136,272,576],[34,520,80,384],[34,520,272,192],[130,520,80,288],[514,136,80,288]]
theorem q0n42c5_eq : shortlistM 5 sc0 q0n42 = q0n42c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n42_ok : split4 9 5 sc0 q0n42=true := by
  unfold split4; rw [q0n42c5_eq,q0n42c9_eq]; decide +kernel
def q0n43 : List Nat := [260,72,528,160]
def q0n43c9 : List (List Nat) := [[18,516,288,192],[34,516,272,192],[130,36,272,576],[514,36,272,192]]
theorem q0n43c9_eq : shortlistM 9 sc0 q0n43 = q0n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n43c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,544,192],[18,520,288,192],[34,136,272,576],[34,520,272,192],[130,40,272,576],[514,40,272,192]]
theorem q0n43c5_eq : shortlistM 5 sc0 q0n43 = q0n43c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n43_ok : split4 9 5 sc0 q0n43=true := by
  unfold split4; rw [q0n43c5_eq,q0n43c9_eq]; decide +kernel
def q0n44 : List Nat := [260,136,48,576]
def q0n44c9 : List (List Nat) := [[66,132,272,544],[66,516,272,160],[130,68,272,544]]
theorem q0n44c9_eq : shortlistM 9 sc0 q0n44 = q0n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n44c5 : List (List Nat) := [[66,520,272,160]]
theorem q0n44c5_eq : shortlistM 5 sc0 q0n44 = q0n44c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n44_ok : split4 9 5 sc0 q0n44=true := by
  unfold split4; rw [q0n44c5_eq,q0n44c9_eq]; decide +kernel
def q0n45 : List Nat := [260,136,80,544]
def q0n45c9 : List (List Nat) := [[34,132,272,576],[34,516,272,192],[130,36,272,576]]
theorem q0n45c9_eq : shortlistM 9 sc0 q0n45 = q0n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n45c5 : List (List Nat) := [[34,520,272,192]]
theorem q0n45c5_eq : shortlistM 5 sc0 q0n45 = q0n45c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n45_ok : split4 9 5 sc0 q0n45=true := by
  unfold split4; rw [q0n45c5_eq,q0n45c9_eq]; decide +kernel
def q0n46 : List Nat := [260,520,48,192]
def q0n46c9 : List (List Nat) := [[18,132,288,576],[18,132,544,320],[18,516,160,320],[66,132,272,544],[66,516,272,160],[514,68,272,160],[514,132,80,288]]
theorem q0n46c9_eq : shortlistM 9 sc0 q0n46 = q0n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n46c5 : List (List Nat) := [[18,264,160,576],[514,264,80,160]]
theorem q0n46c5_eq : shortlistM 5 sc0 q0n46 = q0n46c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n46_ok : split4 9 5 sc0 q0n46=true := by
  unfold split4; rw [q0n46c5_eq,q0n46c9_eq]; decide +kernel
def q0n47 : List Nat := [260,520,80,160]
def q0n47c9 : List (List Nat) := [[18,132,288,576],[18,132,544,320],[18,516,288,192],[34,132,272,576],[34,516,272,192],[514,36,272,192],[514,132,48,320]]
theorem q0n47c9_eq : shortlistM 9 sc0 q0n47 = q0n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n47c5 : List (List Nat) := [[18,264,544,192],[514,264,48,192]]
theorem q0n47c5_eq : shortlistM 5 sc0 q0n47 = q0n47c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n47_ok : split4 9 5 sc0 q0n47=true := by
  unfold split4; rw [q0n47c5_eq,q0n47c9_eq]; decide +kernel
def q0n48 : List Nat := [516,40,80,384]
def q0n48c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[18,132,288,576],[18,132,544,320],[66,260,48,640],[130,260,48,576],[258,68,48,640],[258,132,48,576]]
theorem q0n48c9_eq : shortlistM 9 sc0 q0n48 = q0n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n48c5 : List (List Nat) := [[18,72,288,640],[66,264,48,640],[130,264,48,576],[258,72,48,640]]
theorem q0n48c5_eq : shortlistM 5 sc0 q0n48 = q0n48c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n48_ok : split4 9 5 sc0 q0n48=true := by
  unfold split4; rw [q0n48c5_eq,q0n48c9_eq]; decide +kernel
def q0n49 : List Nat := [516,40,144,320]
def q0n49c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[66,132,528,288],[130,68,528,288],[258,68,48,640],[258,68,528,160],[258,132,48,576]]
theorem q0n49c9_eq : shortlistM 9 sc0 q0n49 = q0n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n49c5 : List (List Nat) := [[18,136,288,576],[18,264,160,576],[66,136,528,288],[66,264,48,640],[66,264,528,160],[130,264,48,576],[258,136,48,576]]
theorem q0n49c5_eq : shortlistM 5 sc0 q0n49 = q0n49c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n49_ok : split4 9 5 sc0 q0n49=true := by
  unfold split4; rw [q0n49c5_eq,q0n49c9_eq]; decide +kernel
def q0n50 : List Nat := [516,40,272,192]
def q0n50c9 : List (List Nat) := [[18,260,160,576],[66,260,528,160],[130,68,528,288],[258,68,528,160]]
theorem q0n50c9_eq : shortlistM 9 sc0 q0n50 = q0n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n50c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,520,160,320],[66,136,528,288],[66,264,528,160],[130,72,528,288],[258,72,528,160]]
theorem q0n50c5_eq : shortlistM 5 sc0 q0n50 = q0n50c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n50_ok : split4 9 5 sc0 q0n50=true := by
  unfold split4; rw [q0n50c5_eq,q0n50c9_eq]; decide +kernel
def q0n51 : List Nat := [516,72,48,384]
def q0n51c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[18,132,288,576],[18,132,544,320],[34,260,80,640],[130,260,80,544],[258,36,80,640],[258,132,80,544]]
theorem q0n51c9_eq : shortlistM 9 sc0 q0n51 = q0n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n51c5 : List (List Nat) := [[18,40,320,640],[34,264,80,640],[130,264,80,544],[258,40,80,640]]
theorem q0n51c5_eq : shortlistM 5 sc0 q0n51 = q0n51c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n51_ok : split4 9 5 sc0 q0n51=true := by
  unfold split4; rw [q0n51c5_eq,q0n51c9_eq]; decide +kernel
def q0n52 : List Nat := [516,72,144,288]
def q0n52c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,132,528,320],[130,36,528,320],[258,36,80,640],[258,36,528,192],[258,132,80,544]]
theorem q0n52c9_eq : shortlistM 9 sc0 q0n52 = q0n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n52c5 : List (List Nat) := [[18,136,544,320],[18,264,544,192],[34,136,528,320],[34,264,80,640],[34,264,528,192],[130,264,80,544],[258,136,80,544]]
theorem q0n52c5_eq : shortlistM 5 sc0 q0n52 = q0n52c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n52_ok : split4 9 5 sc0 q0n52=true := by
  unfold split4; rw [q0n52c5_eq,q0n52c9_eq]; decide +kernel
def q0n53 : List Nat := [516,72,272,160]
def q0n53c9 : List (List Nat) := [[18,260,544,192],[34,260,528,192],[130,36,528,320],[258,36,528,192]]
theorem q0n53c9_eq : shortlistM 9 sc0 q0n53 = q0n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n53c5 : List (List Nat) := [[18,136,288,576],[18,136,544,320],[18,264,544,192],[18,520,288,192],[34,136,528,320],[34,264,528,192],[130,40,528,320],[258,40,528,192]]
theorem q0n53c5_eq : shortlistM 5 sc0 q0n53 = q0n53c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n53_ok : split4 9 5 sc0 q0n53=true := by
  unfold split4; rw [q0n53c5_eq,q0n53c9_eq]; decide +kernel
def q0n54 : List Nat := [516,136,48,320]
def q0n54c9 : List (List Nat) := [[66,132,528,288],[66,260,528,160],[130,68,528,288]]
theorem q0n54c9_eq : shortlistM 9 sc0 q0n54 = q0n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n54c5 : List (List Nat) := [[66,264,528,160]]
theorem q0n54c5_eq : shortlistM 5 sc0 q0n54 = q0n54c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n54_ok : split4 9 5 sc0 q0n54=true := by
  unfold split4; rw [q0n54c5_eq,q0n54c9_eq]; decide +kernel
def q0n55 : List Nat := [516,136,80,288]
def q0n55c9 : List (List Nat) := [[34,132,528,320],[34,260,528,192],[130,36,528,320]]
theorem q0n55c9_eq : shortlistM 9 sc0 q0n55 = q0n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n55c5 : List (List Nat) := [[34,264,528,192]]
theorem q0n55c5_eq : shortlistM 5 sc0 q0n55 = q0n55c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n55_ok : split4 9 5 sc0 q0n55=true := by
  unfold split4; rw [q0n55c5_eq,q0n55c9_eq]; decide +kernel
def q0n56 : List Nat := [516,264,48,192]
def q0n56c9 : List (List Nat) := [[18,132,288,576],[18,132,544,320],[18,260,160,576],[66,132,528,288],[66,260,528,160],[258,68,528,160],[258,132,80,544]]
theorem q0n56c9_eq : shortlistM 9 sc0 q0n56 = q0n56c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n56c5 : List (List Nat) := [[18,520,160,320],[258,520,80,160]]
theorem q0n56c5_eq : shortlistM 5 sc0 q0n56 = q0n56c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n56_ok : split4 9 5 sc0 q0n56=true := by
  unfold split4; rw [q0n56c5_eq,q0n56c9_eq]; decide +kernel
def q0n57 : List Nat := [516,264,80,160]
def q0n57c9 : List (List Nat) := [[18,132,288,576],[18,132,544,320],[18,260,544,192],[34,132,528,320],[34,260,528,192],[258,36,528,192],[258,132,48,576]]
theorem q0n57c9_eq : shortlistM 9 sc0 q0n57 = q0n57c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n57c5 : List (List Nat) := [[18,520,288,192],[258,520,48,192]]
theorem q0n57c5_eq : shortlistM 5 sc0 q0n57 = q0n57c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac5_eq]; decide +kernel
theorem q0n57_ok : split4 9 5 sc0 q0n57=true := by
  unfold split4; rw [q0n57c5_eq,q0n57c9_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 3)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19,q0n20,q0n21,q0n22,q0n23,q0n24,q0n25,q0n26,q0n27,q0n28,q0n29,q0n30,q0n31,q0n32,q0n33,q0n34,q0n35,q0n36,q0n37,q0n38,q0n39,q0n40,q0n41,q0n42,q0n43,q0n44,q0n45,q0n46,q0n47,q0n48,q0n49,q0n50,q0n51,q0n52,q0n53,q0n54,q0n55,q0n56,q0n57] := by rw [opts3_eq]; decide +kernel
theorem q0ok : checkFirst4 9 3 5 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,q0n20_ok,q0n21_ok,q0n22_ok,q0n23_ok,q0n24_ok,q0n25_ok,q0n26_ok,q0n27_ok,q0n28_ok,q0n29_ok,q0n30_ok,q0n31_ok,q0n32_ok,q0n33_ok,q0n34_ok,q0n35_ok,q0n36_ok,q0n37_ok,q0n38_ok,q0n39_ok,q0n40_ok,q0n41_ok,q0n42_ok,q0n43_ok,q0n44_ok,q0n45_ok,q0n46_ok,q0n47_ok,q0n48_ok,q0n49_ok,q0n50_ok,q0n51_ok,q0n52_ok,q0n53_ok,q0n54_ok,q0n55_ok,q0n56_ok,q0n57_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
