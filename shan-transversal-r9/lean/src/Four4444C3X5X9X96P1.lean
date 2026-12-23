import Four4444C3X5X9X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc1 : List Nat := [129,10,260,528]
def q1ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,68,48,640],[258,68,144,544],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288]]
theorem q1ac9_eq : (opts9.filter (looseApart sc1)) = q1ac9 := by decide +kernel
def q1ac5 : List (List Nat) := [[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,136,80,768],[34,136,272,576],[34,264,80,640],[34,264,144,576],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,136,48,768],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,272,576],[130,72,48,768],[130,72,272,544],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q1ac5_eq : (opts5.filter (looseApart sc1)) = q1ac5 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [12,48,192,768]
def q1n0c9 : List (List Nat) := [[18,36,320,640],[18,516,160,320],[66,36,272,640],[66,516,272,160]]
theorem q1n0c9_eq : shortlistM 9 sc1 q1n0 = q1n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n0c5 : List (List Nat) := [[18,520,160,320],[66,520,272,160]]
theorem q1n0c5_eq : shortlistM 5 sc1 q1n0 = q1n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n0_ok : split4 9 5 sc1 q1n0=true := by
  unfold split4; rw [q1n0c5_eq,q1n0c9_eq]; decide +kernel
def q1n1 : List Nat := [12,48,320,640]
def q1n1c9 : List (List Nat) := [[514,68,144,288],[514,132,80,288]]
theorem q1n1c9_eq : shortlistM 9 sc1 q1n1 = q1n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n1c5 : List (List Nat) := [[514,72,144,288]]
theorem q1n1c5_eq : shortlistM 5 sc1 q1n1 = q1n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n1_ok : split4 9 5 sc1 q1n1=true := by
  unfold split4; rw [q1n1c5_eq,q1n1c9_eq]; decide +kernel
def q1n2 : List Nat := [12,48,576,384]
def q1n2c9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,68,288,640],[18,132,544,320],[66,36,144,768],[66,36,272,640],[66,132,272,544],[514,36,144,320],[514,36,272,192],[514,68,144,288],[514,132,80,288]]
theorem q1n2c9_eq : shortlistM 9 sc1 q1n2 = q1n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n2c5 : List (List Nat) := [[18,136,544,320],[18,264,544,192],[18,520,288,192],[66,136,272,544],[66,264,144,544],[66,520,144,288],[514,136,80,288]]
theorem q1n2c5_eq : shortlistM 5 sc1 q1n2 = q1n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n2_ok : split4 9 5 sc1 q1n2=true := by
  unfold split4; rw [q1n2c5_eq,q1n2c9_eq]; decide +kernel
def q1n3 : List Nat := [12,80,160,768]
def q1n3c9 : List (List Nat) := [[18,68,288,640],[18,516,288,192],[34,68,272,640],[34,516,272,192]]
theorem q1n3c9_eq : shortlistM 9 sc1 q1n3 = q1n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n3c5 : List (List Nat) := [[18,520,288,192],[34,520,272,192]]
theorem q1n3c5_eq : shortlistM 5 sc1 q1n3 = q1n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n3_ok : split4 9 5 sc1 q1n3=true := by
  unfold split4; rw [q1n3c5_eq,q1n3c9_eq]; decide +kernel
def q1n4 : List Nat := [12,80,288,640]
def q1n4c9 : List (List Nat) := [[514,36,144,320],[514,132,48,320]]
theorem q1n4c9_eq : shortlistM 9 sc1 q1n4 = q1n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n4c5 : List (List Nat) := [[514,40,144,320]]
theorem q1n4c5_eq : shortlistM 5 sc1 q1n4 = q1n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n4_ok : split4 9 5 sc1 q1n4=true := by
  unfold split4; rw [q1n4c5_eq,q1n4c9_eq]; decide +kernel
def q1n5 : List Nat := [12,80,544,384]
def q1n5c9 : List (List Nat) := [[18,36,320,640],[18,68,160,768],[18,68,288,640],[18,132,288,576],[34,68,144,768],[34,68,272,640],[34,132,272,576],[514,36,144,320],[514,68,144,288],[514,68,272,160],[514,132,48,320]]
theorem q1n5c9_eq : shortlistM 9 sc1 q1n5 = q1n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n5c5 : List (List Nat) := [[18,136,288,576],[18,264,160,576],[18,520,160,320],[34,136,272,576],[34,264,144,576],[34,520,144,320],[514,136,48,320]]
theorem q1n5c5_eq : shortlistM 5 sc1 q1n5 = q1n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n5_ok : split4 9 5 sc1 q1n5=true := by
  unfold split4; rw [q1n5c5_eq,q1n5c9_eq]; decide +kernel
def q1n6 : List Nat := [12,144,288,576]
def q1n6c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[66,36,272,640],[66,132,272,544]]
theorem q1n6c9_eq : shortlistM 9 sc1 q1n6 = q1n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n6c5 : List (List Nat) := [[18,40,320,640],[66,40,272,640],[66,264,48,640]]
theorem q1n6c5_eq : shortlistM 5 sc1 q1n6 = q1n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n6_ok : split4 9 5 sc1 q1n6=true := by
  unfold split4; rw [q1n6c5_eq,q1n6c9_eq]; decide +kernel
def q1n7 : List Nat := [12,144,544,320]
def q1n7c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[34,68,272,640],[34,132,272,576]]
theorem q1n7c9_eq : shortlistM 9 sc1 q1n7 = q1n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n7c5 : List (List Nat) := [[18,72,288,640],[34,72,272,640],[34,264,80,640]]
theorem q1n7c5_eq : shortlistM 5 sc1 q1n7 = q1n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n7_ok : split4 9 5 sc1 q1n7=true := by
  unfold split4; rw [q1n7c5_eq,q1n7c9_eq]; decide +kernel
def q1n8 : List Nat := [12,272,160,576]
def q1n8c9 : List (List Nat) := [[18,36,192,768]]
theorem q1n8c9_eq : shortlistM 9 sc1 q1n8 = q1n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n8c5 : List (List Nat) := [[18,40,192,768],[18,520,288,192]]
theorem q1n8c5_eq : shortlistM 5 sc1 q1n8 = q1n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n8_ok : split4 9 5 sc1 q1n8=true := by
  unfold split4; rw [q1n8c5_eq,q1n8c9_eq]; decide +kernel
def q1n9 : List Nat := [12,272,544,192]
def q1n9c9 : List (List Nat) := [[18,68,160,768]]
theorem q1n9c9_eq : shortlistM 9 sc1 q1n9 = q1n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n9c5 : List (List Nat) := [[18,72,160,768],[18,520,160,320]]
theorem q1n9c5_eq : shortlistM 5 sc1 q1n9 = q1n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n9_ok : split4 9 5 sc1 q1n9=true := by
  unfold split4; rw [q1n9c5_eq,q1n9c9_eq]; decide +kernel
def q1n10 : List Nat := [20,40,192,768]
def q1n10c9 : List (List Nat) := [[66,516,272,160],[130,36,272,576],[258,516,80,160]]
theorem q1n10c9_eq : shortlistM 9 sc1 q1n10 = q1n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n10c5 : List (List Nat) := [[66,520,272,160],[258,136,48,576],[258,520,80,160]]
theorem q1n10c5_eq : shortlistM 5 sc1 q1n10 = q1n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n10_ok : split4 9 5 sc1 q1n10=true := by
  unfold split4; rw [q1n10c5_eq,q1n10c9_eq]; decide +kernel
def q1n11 : List Nat := [20,40,320,640]
def q1n11c9 : List (List Nat) := [[130,516,80,288],[258,36,144,576],[258,68,144,544],[258,132,48,576],[258,132,80,544],[514,68,144,288],[514,132,80,288]]
theorem q1n11c9_eq : shortlistM 9 sc1 q1n11 = q1n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n11c5 : List (List Nat) := [[130,264,48,576],[130,264,80,544],[130,520,80,288],[258,72,144,544],[514,72,144,288]]
theorem q1n11c5_eq : shortlistM 5 sc1 q1n11 = q1n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n11_ok : split4 9 5 sc1 q1n11=true := by
  unfold split4; rw [q1n11c5_eq,q1n11c9_eq]; decide +kernel
def q1n12 : List Nat := [20,40,576,384]
def q1n12c9 : List (List Nat) := [[66,132,272,544],[258,68,144,544],[258,132,80,544],[514,68,144,288],[514,132,80,288]]
theorem q1n12c9_eq : shortlistM 9 sc1 q1n12 = q1n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n12c5 : List (List Nat) := [[66,136,272,544],[66,264,144,544],[66,520,144,288],[258,136,80,544],[514,136,80,288]]
theorem q1n12c5_eq : shortlistM 5 sc1 q1n12 = q1n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n12_ok : split4 9 5 sc1 q1n12=true := by
  unfold split4; rw [q1n12c5_eq,q1n12c9_eq]; decide +kernel
def q1n13 : List Nat := [20,72,160,768]
def q1n13c9 : List (List Nat) := [[34,516,272,192],[130,68,272,544],[258,516,48,192]]
theorem q1n13c9_eq : shortlistM 9 sc1 q1n13 = q1n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n13c5 : List (List Nat) := [[34,520,272,192],[258,136,80,544],[258,520,48,192]]
theorem q1n13c5_eq : shortlistM 5 sc1 q1n13 = q1n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n13_ok : split4 9 5 sc1 q1n13=true := by
  unfold split4; rw [q1n13c5_eq,q1n13c9_eq]; decide +kernel
def q1n14 : List Nat := [20,72,288,640]
def q1n14c9 : List (List Nat) := [[130,516,48,320],[258,36,144,576],[258,68,144,544],[258,132,48,576],[258,132,80,544],[514,36,144,320],[514,132,48,320]]
theorem q1n14c9_eq : shortlistM 9 sc1 q1n14 = q1n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n14c5 : List (List Nat) := [[130,264,48,576],[130,264,80,544],[130,520,48,320],[258,40,144,576],[514,40,144,320]]
theorem q1n14c5_eq : shortlistM 5 sc1 q1n14 = q1n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n14_ok : split4 9 5 sc1 q1n14=true := by
  unfold split4; rw [q1n14c5_eq,q1n14c9_eq]; decide +kernel
def q1n15 : List Nat := [20,72,544,384]
def q1n15c9 : List (List Nat) := [[34,132,272,576],[258,36,144,576],[258,132,48,576],[514,36,144,320],[514,132,48,320]]
theorem q1n15c9_eq : shortlistM 9 sc1 q1n15 = q1n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n15c5 : List (List Nat) := [[34,136,272,576],[34,264,144,576],[34,520,144,320],[258,136,48,576],[514,136,48,320]]
theorem q1n15c5_eq : shortlistM 5 sc1 q1n15 = q1n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n15_ok : split4 9 5 sc1 q1n15=true := by
  unfold split4; rw [q1n15c5_eq,q1n15c9_eq]; decide +kernel
def q1n16 : List Nat := [20,136,288,576]
def q1n16c9 : List (List Nat) := [[66,132,272,544]]
theorem q1n16c9_eq : shortlistM 9 sc1 q1n16 = q1n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n16c5 : List (List Nat) := [[66,264,144,544]]
theorem q1n16c5_eq : shortlistM 5 sc1 q1n16 = q1n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n16_ok : split4 9 5 sc1 q1n16=true := by
  unfold split4; rw [q1n16c5_eq,q1n16c9_eq]; decide +kernel
def q1n17 : List Nat := [20,136,544,320]
def q1n17c9 : List (List Nat) := [[34,132,272,576]]
theorem q1n17c9_eq : shortlistM 9 sc1 q1n17 = q1n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n17c5 : List (List Nat) := [[34,264,144,576]]
theorem q1n17c5_eq : shortlistM 5 sc1 q1n17 = q1n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n17_ok : split4 9 5 sc1 q1n17=true := by
  unfold split4; rw [q1n17c5_eq,q1n17c9_eq]; decide +kernel
def q1n18 : List Nat := [20,264,160,576]
def q1n18c9 : List (List Nat) := [[258,68,144,544]]
theorem q1n18c9_eq : shortlistM 9 sc1 q1n18 = q1n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n18c5 : List (List Nat) := [[258,136,80,544]]
theorem q1n18c5_eq : shortlistM 5 sc1 q1n18 = q1n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n18_ok : split4 9 5 sc1 q1n18=true := by
  unfold split4; rw [q1n18c5_eq,q1n18c9_eq]; decide +kernel
def q1n19 : List Nat := [20,264,544,192]
def q1n19c9 : List (List Nat) := [[258,36,144,576]]
theorem q1n19c9_eq : shortlistM 9 sc1 q1n19 = q1n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n19c5 : List (List Nat) := [[258,136,48,576]]
theorem q1n19c5_eq : shortlistM 5 sc1 q1n19 = q1n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n19_ok : split4 9 5 sc1 q1n19=true := by
  unfold split4; rw [q1n19c5_eq,q1n19c9_eq]; decide +kernel
def q1n20 : List Nat := [20,520,160,320]
def q1n20c9 : List (List Nat) := [[34,516,272,192],[258,132,80,544],[258,516,48,192]]
theorem q1n20c9_eq : shortlistM 9 sc1 q1n20 = q1n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n20c5 : List (List Nat) := []
theorem q1n20c5_eq : shortlistM 5 sc1 q1n20 = q1n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n20_ok : split4 9 5 sc1 q1n20=true := by
  unfold split4; rw [q1n20c5_eq,q1n20c9_eq]; decide +kernel
def q1n21 : List Nat := [20,520,288,192]
def q1n21c9 : List (List Nat) := [[66,516,272,160],[258,132,48,576],[258,516,80,160]]
theorem q1n21c9_eq : shortlistM 9 sc1 q1n21 = q1n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n21c5 : List (List Nat) := []
theorem q1n21c5_eq : shortlistM 5 sc1 q1n21 = q1n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n21_ok : split4 9 5 sc1 q1n21=true := by
  unfold split4; rw [q1n21c5_eq,q1n21c9_eq]; decide +kernel
def q1n22 : List Nat := [36,72,144,768]
def q1n22c9 : List (List Nat) := [[34,68,272,640],[130,68,272,544],[258,68,48,640]]
theorem q1n22c9_eq : shortlistM 9 sc1 q1n22 = q1n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n22c5 : List (List Nat) := [[18,40,320,640],[18,136,544,320],[18,264,544,192],[34,136,272,576],[34,264,80,640],[66,40,272,640],[66,136,272,544],[66,264,48,640],[130,40,272,576],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,136,48,576],[258,136,80,544]]
theorem q1n22c5_eq : shortlistM 5 sc1 q1n22 = q1n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n22_ok : split4 9 5 sc1 q1n22=true := by
  unfold split4; rw [q1n22c5_eq,q1n22c9_eq]; decide +kernel
def q1n23 : List Nat := [36,72,272,640]
def q1n23c9 : List (List Nat) := [[130,68,48,768],[258,68,144,544]]
theorem q1n23c9_eq : shortlistM 9 sc1 q1n23 = q1n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n23c5 : List (List Nat) := [[130,40,80,768],[130,264,48,576],[130,264,80,544],[130,520,48,320],[258,40,144,576],[258,136,48,576],[258,136,80,544],[258,520,48,192],[514,40,144,320],[514,136,48,320],[514,264,48,192]]
theorem q1n23c5_eq : shortlistM 5 sc1 q1n23 = q1n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n23_ok : split4 9 5 sc1 q1n23=true := by
  unfold split4; rw [q1n23c5_eq,q1n23c9_eq]; decide +kernel
def q1n24 : List Nat := [36,136,80,768]
def q1n24c9 : List (List Nat) := [[34,68,272,640],[34,516,272,192],[66,516,48,384],[66,516,272,160],[130,68,272,544]]
theorem q1n24c9_eq : shortlistM 9 sc1 q1n24 = q1n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n24c5 : List (List Nat) := [[34,72,272,640],[34,520,272,192],[66,40,272,640],[66,264,48,640],[66,520,48,384],[66,520,272,160],[130,40,272,576],[130,72,272,544],[130,264,48,576]]
theorem q1n24c5_eq : shortlistM 5 sc1 q1n24 = q1n24c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n24_ok : split4 9 5 sc1 q1n24=true := by
  unfold split4; rw [q1n24c5_eq,q1n24c9_eq]; decide +kernel
def q1n25 : List Nat := [36,136,272,576]
def q1n25c9 : List (List Nat) := [[66,20,544,384]]
theorem q1n25c9_eq : shortlistM 9 sc1 q1n25 = q1n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n25c5 : List (List Nat) := [[66,40,144,768],[66,264,144,544],[66,520,48,384]]
theorem q1n25c5_eq : shortlistM 5 sc1 q1n25 = q1n25c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n25_ok : split4 9 5 sc1 q1n25=true := by
  unfold split4; rw [q1n25c5_eq,q1n25c9_eq]; decide +kernel
def q1n26 : List Nat := [36,264,80,640]
def q1n26c9 : List (List Nat) := [[258,68,144,544],[514,68,48,384],[514,68,144,288]]
theorem q1n26c9_eq : shortlistM 9 sc1 q1n26 = q1n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n26c5 : List (List Nat) := [[258,40,144,576],[258,72,144,544],[258,136,48,576],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320]]
theorem q1n26c5_eq : shortlistM 5 sc1 q1n26 = q1n26c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n26_ok : split4 9 5 sc1 q1n26=true := by
  unfold split4; rw [q1n26c5_eq,q1n26c9_eq]; decide +kernel
def q1n27 : List Nat := [36,264,144,576]
def q1n27c9 : List (List Nat) := [[18,68,288,640],[18,68,544,384],[66,20,288,640],[66,20,544,384],[258,68,48,640]]
theorem q1n27c9_eq : shortlistM 9 sc1 q1n27 = q1n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n27c5 : List (List Nat) := [[18,40,320,640],[18,72,288,640],[18,72,544,384],[18,136,544,320],[66,40,272,640],[66,136,272,544],[258,40,80,640],[258,72,48,640],[258,136,80,544]]
theorem q1n27c5_eq : shortlistM 5 sc1 q1n27 = q1n27c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n27_ok : split4 9 5 sc1 q1n27=true := by
  unfold split4; rw [q1n27c5_eq,q1n27c9_eq]; decide +kernel
def q1n28 : List Nat := [36,520,80,384]
def q1n28c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576],[66,132,48,768],[66,132,272,544],[258,68,48,640],[258,132,48,576],[514,68,272,160],[514,132,48,320]]
theorem q1n28c9_eq : shortlistM 9 sc1 q1n28 = q1n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n28c5 : List (List Nat) := [[34,136,272,576],[66,136,48,768],[66,136,272,544],[66,264,48,640],[258,136,48,576],[514,136,48,320],[514,264,48,192]]
theorem q1n28c5_eq : shortlistM 5 sc1 q1n28 = q1n28c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n28_ok : split4 9 5 sc1 q1n28=true := by
  unfold split4; rw [q1n28c5_eq,q1n28c9_eq]; decide +kernel
def q1n29 : List Nat := [36,520,144,320]
def q1n29c9 : List (List Nat) := [[34,20,576,384],[34,68,272,640],[34,132,272,576],[66,20,288,640],[66,20,544,384],[66,132,272,544],[258,20,544,192],[258,68,48,640],[258,132,48,576],[258,132,80,544]]
theorem q1n29c9_eq : shortlistM 9 sc1 q1n29 = q1n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n29c5 : List (List Nat) := [[34,72,272,640],[34,264,80,640],[66,264,48,640],[258,72,48,640]]
theorem q1n29c5_eq : shortlistM 5 sc1 q1n29 = q1n29c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n29_ok : split4 9 5 sc1 q1n29=true := by
  unfold split4; rw [q1n29c5_eq,q1n29c9_eq]; decide +kernel
def q1n30 : List Nat := [36,520,272,192]
def q1n30c9 : List (List Nat) := [[66,20,160,768],[258,20,160,576]]
theorem q1n30c9_eq : shortlistM 9 sc1 q1n30 = q1n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n30c5 : List (List Nat) := [[66,136,48,768],[258,136,48,576]]
theorem q1n30c5_eq : shortlistM 5 sc1 q1n30 = q1n30c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n30_ok : split4 9 5 sc1 q1n30=true := by
  unfold split4; rw [q1n30c5_eq,q1n30c9_eq]; decide +kernel
def q1n31 : List Nat := [68,40,144,768]
def q1n31c9 : List (List Nat) := [[66,36,272,640],[130,36,272,576],[258,36,80,640]]
theorem q1n31c9_eq : shortlistM 9 sc1 q1n31 = q1n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n31c5 : List (List Nat) := [[18,72,288,640],[18,136,288,576],[18,264,160,576],[34,72,272,640],[34,136,272,576],[34,264,80,640],[66,136,272,544],[66,264,48,640],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,72,48,640],[258,136,48,576],[258,136,80,544]]
theorem q1n31c5_eq : shortlistM 5 sc1 q1n31 = q1n31c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n31_ok : split4 9 5 sc1 q1n31=true := by
  unfold split4; rw [q1n31c5_eq,q1n31c9_eq]; decide +kernel
def q1n32 : List Nat := [68,40,272,640]
def q1n32c9 : List (List Nat) := [[130,36,80,768],[258,36,144,576]]
theorem q1n32c9_eq : shortlistM 9 sc1 q1n32 = q1n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n32c5 : List (List Nat) := [[130,72,48,768],[130,264,48,576],[130,264,80,544],[130,520,80,288],[258,72,144,544],[258,136,48,576],[258,136,80,544],[258,520,80,160],[514,72,144,288],[514,136,80,288],[514,264,80,160]]
theorem q1n32c5_eq : shortlistM 5 sc1 q1n32 = q1n32c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n32_ok : split4 9 5 sc1 q1n32=true := by
  unfold split4; rw [q1n32c5_eq,q1n32c9_eq]; decide +kernel
def q1n33 : List Nat := [68,136,48,768]
def q1n33c9 : List (List Nat) := [[34,516,80,384],[34,516,272,192],[66,36,272,640],[66,516,272,160],[130,36,272,576]]
theorem q1n33c9_eq : shortlistM 9 sc1 q1n33 = q1n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n33c5 : List (List Nat) := [[34,72,272,640],[34,264,80,640],[34,520,80,384],[34,520,272,192],[66,40,272,640],[66,520,272,160],[130,40,272,576],[130,72,272,544],[130,264,80,544]]
theorem q1n33c5_eq : shortlistM 5 sc1 q1n33 = q1n33c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n33_ok : split4 9 5 sc1 q1n33=true := by
  unfold split4; rw [q1n33c5_eq,q1n33c9_eq]; decide +kernel
def q1n34 : List Nat := [68,136,272,544]
def q1n34c9 : List (List Nat) := [[34,20,576,384]]
theorem q1n34c9_eq : shortlistM 9 sc1 q1n34 = q1n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n34c5 : List (List Nat) := [[34,72,144,768],[34,264,144,576],[34,520,80,384]]
theorem q1n34c5_eq : shortlistM 5 sc1 q1n34 = q1n34c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n34_ok : split4 9 5 sc1 q1n34=true := by
  unfold split4; rw [q1n34c5_eq,q1n34c9_eq]; decide +kernel
def q1n35 : List Nat := [68,264,48,640]
def q1n35c9 : List (List Nat) := [[258,36,144,576],[514,36,80,384],[514,36,144,320]]
theorem q1n35c9_eq : shortlistM 9 sc1 q1n35 = q1n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n35c5 : List (List Nat) := [[258,40,144,576],[258,72,144,544],[258,136,80,544],[514,40,80,384],[514,40,144,320],[514,72,144,288],[514,136,80,288]]
theorem q1n35c5_eq : shortlistM 5 sc1 q1n35 = q1n35c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n35_ok : split4 9 5 sc1 q1n35=true := by
  unfold split4; rw [q1n35c5_eq,q1n35c9_eq]; decide +kernel
def q1n36 : List Nat := [68,264,144,544]
def q1n36c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[34,20,320,640],[34,20,576,384],[258,36,80,640]]
theorem q1n36c9_eq : shortlistM 9 sc1 q1n36 = q1n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n36c5 : List (List Nat) := [[18,40,320,640],[18,40,576,384],[18,72,288,640],[18,136,288,576],[34,72,272,640],[34,136,272,576],[258,40,80,640],[258,72,48,640],[258,136,48,576]]
theorem q1n36c5_eq : shortlistM 5 sc1 q1n36 = q1n36c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n36_ok : split4 9 5 sc1 q1n36=true := by
  unfold split4; rw [q1n36c5_eq,q1n36c9_eq]; decide +kernel
def q1n37 : List Nat := [68,520,48,384]
def q1n37c9 : List (List Nat) := [[34,132,80,768],[34,132,272,576],[66,36,272,640],[66,132,272,544],[258,36,80,640],[258,132,80,544],[514,36,272,192],[514,132,80,288]]
theorem q1n37c9_eq : shortlistM 9 sc1 q1n37 = q1n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n37c5 : List (List Nat) := [[34,136,80,768],[34,136,272,576],[34,264,80,640],[66,136,272,544],[258,136,80,544],[514,136,80,288],[514,264,80,160]]
theorem q1n37c5_eq : shortlistM 5 sc1 q1n37 = q1n37c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n37_ok : split4 9 5 sc1 q1n37=true := by
  unfold split4; rw [q1n37c5_eq,q1n37c9_eq]; decide +kernel
def q1n38 : List Nat := [68,520,144,288]
def q1n38c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[34,132,272,576],[66,20,544,384],[66,36,272,640],[66,132,272,544],[258,20,160,576],[258,36,80,640],[258,132,48,576],[258,132,80,544]]
theorem q1n38c9_eq : shortlistM 9 sc1 q1n38 = q1n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n38c5 : List (List Nat) := [[34,264,80,640],[66,40,272,640],[66,264,48,640],[258,40,80,640]]
theorem q1n38c5_eq : shortlistM 5 sc1 q1n38 = q1n38c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n38_ok : split4 9 5 sc1 q1n38=true := by
  unfold split4; rw [q1n38c5_eq,q1n38c9_eq]; decide +kernel
def q1n39 : List Nat := [68,520,272,160]
def q1n39c9 : List (List Nat) := [[34,20,192,768],[258,20,544,192]]
theorem q1n39c9_eq : shortlistM 9 sc1 q1n39 = q1n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n39c5 : List (List Nat) := [[34,136,80,768],[258,136,80,544]]
theorem q1n39c5_eq : shortlistM 5 sc1 q1n39 = q1n39c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n39_ok : split4 9 5 sc1 q1n39=true := by
  unfold split4; rw [q1n39c5_eq,q1n39c9_eq]; decide +kernel
def q1n40 : List Nat := [132,40,80,768]
def q1n40c9 : List (List Nat) := [[18,68,288,640]]
theorem q1n40c9_eq : shortlistM 9 sc1 q1n40 = q1n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n40c5 : List (List Nat) := [[18,72,288,640],[18,136,288,576]]
theorem q1n40c5_eq : shortlistM 5 sc1 q1n40 = q1n40c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n40_ok : split4 9 5 sc1 q1n40=true := by
  unfold split4; rw [q1n40c5_eq,q1n40c9_eq]; decide +kernel
def q1n41 : List Nat := [132,40,272,576]
def q1n41c9 : List (List Nat) := [[514,68,144,288]]
theorem q1n41c9_eq : shortlistM 9 sc1 q1n41 = q1n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n41c5 : List (List Nat) := [[66,520,144,288],[514,72,144,288],[514,136,80,288]]
theorem q1n41c5_eq : shortlistM 5 sc1 q1n41 = q1n41c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n41_ok : split4 9 5 sc1 q1n41=true := by
  unfold split4; rw [q1n41c5_eq,q1n41c9_eq]; decide +kernel
def q1n42 : List Nat := [132,72,48,768]
def q1n42c9 : List (List Nat) := [[18,36,320,640]]
theorem q1n42c9_eq : shortlistM 9 sc1 q1n42 = q1n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n42c5 : List (List Nat) := [[18,40,320,640],[18,136,544,320]]
theorem q1n42c5_eq : shortlistM 5 sc1 q1n42 = q1n42c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n42_ok : split4 9 5 sc1 q1n42=true := by
  unfold split4; rw [q1n42c5_eq,q1n42c9_eq]; decide +kernel
def q1n43 : List Nat := [132,72,272,544]
def q1n43c9 : List (List Nat) := [[514,36,144,320]]
theorem q1n43c9_eq : shortlistM 9 sc1 q1n43 = q1n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n43c5 : List (List Nat) := [[34,520,144,320],[514,40,144,320],[514,136,48,320]]
theorem q1n43c5_eq : shortlistM 5 sc1 q1n43 = q1n43c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n43_ok : split4 9 5 sc1 q1n43=true := by
  unfold split4; rw [q1n43c5_eq,q1n43c9_eq]; decide +kernel
def q1n44 : List Nat := [132,264,48,576]
def q1n44c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[18,68,544,384],[66,20,288,640],[66,20,544,384],[66,516,144,288],[514,36,80,384],[514,36,144,320],[514,68,144,288]]
theorem q1n44c9_eq : shortlistM 9 sc1 q1n44 = q1n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n44c5 : List (List Nat) := [[18,40,320,640],[18,72,288,640],[18,72,544,384],[18,136,544,320],[66,520,144,288],[514,40,80,384],[514,40,144,320],[514,72,144,288],[514,136,80,288]]
theorem q1n44c5_eq : shortlistM 5 sc1 q1n44 = q1n44c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n44_ok : split4 9 5 sc1 q1n44=true := by
  unfold split4; rw [q1n44c5_eq,q1n44c9_eq]; decide +kernel
def q1n45 : List Nat := [132,264,80,544]
def q1n45c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[34,20,320,640],[34,20,576,384],[34,516,144,320],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q1n45c9_eq : shortlistM 9 sc1 q1n45 = q1n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n45c5 : List (List Nat) := [[18,40,320,640],[18,40,576,384],[18,72,288,640],[18,136,288,576],[34,520,144,320],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320]]
theorem q1n45c5_eq : shortlistM 5 sc1 q1n45 = q1n45c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n45_ok : split4 9 5 sc1 q1n45=true := by
  unfold split4; rw [q1n45c5_eq,q1n45c9_eq]; decide +kernel
def q1n46 : List Nat := [132,520,48,320]
def q1n46c9 : List (List Nat) := [[34,20,576,384],[34,516,80,384],[66,20,288,640],[66,20,544,384],[514,20,288,192],[514,36,80,384]]
theorem q1n46c9_eq : shortlistM 9 sc1 q1n46 = q1n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n46c5 : List (List Nat) := []
theorem q1n46c5_eq : shortlistM 5 sc1 q1n46 = q1n46c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n46_ok : split4 9 5 sc1 q1n46=true := by
  unfold split4; rw [q1n46c5_eq,q1n46c9_eq]; decide +kernel
def q1n47 : List Nat := [132,520,80,288]
def q1n47c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[66,20,544,384],[66,516,48,384],[514,20,160,320],[514,68,48,384]]
theorem q1n47c9_eq : shortlistM 9 sc1 q1n47 = q1n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n47c5 : List (List Nat) := []
theorem q1n47c5_eq : shortlistM 5 sc1 q1n47 = q1n47c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n47_ok : split4 9 5 sc1 q1n47=true := by
  unfold split4; rw [q1n47c5_eq,q1n47c9_eq]; decide +kernel
def q1n48 : List Nat := [516,40,80,384]
def q1n48c9 : List (List Nat) := [[18,68,160,768],[18,68,288,640],[18,132,288,576],[66,132,48,768],[130,68,48,768],[258,68,48,640],[258,132,48,576]]
theorem q1n48c9_eq : shortlistM 9 sc1 q1n48 = q1n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n48c5 : List (List Nat) := [[18,136,288,576],[18,264,160,576],[66,136,48,768],[66,264,48,640],[130,264,48,576],[258,136,48,576]]
theorem q1n48c5_eq : shortlistM 5 sc1 q1n48 = q1n48c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n48_ok : split4 9 5 sc1 q1n48=true := by
  unfold split4; rw [q1n48c5_eq,q1n48c9_eq]; decide +kernel
def q1n49 : List Nat := [516,40,144,320]
def q1n49c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[66,20,288,640],[130,20,288,576],[258,36,80,640],[258,68,48,640],[258,132,48,576],[258,132,80,544]]
theorem q1n49c9_eq : shortlistM 9 sc1 q1n49 = q1n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n49c5 : List (List Nat) := [[18,72,288,640],[34,264,80,640],[66,264,48,640],[130,264,48,576],[130,264,80,544],[258,72,48,640]]
theorem q1n49c5_eq : shortlistM 5 sc1 q1n49 = q1n49c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n49_ok : split4 9 5 sc1 q1n49=true := by
  unfold split4; rw [q1n49c5_eq,q1n49c9_eq]; decide +kernel
def q1n50 : List Nat := [516,40,272,192]
def q1n50c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[130,36,80,768],[130,68,48,768],[258,20,160,576]]
theorem q1n50c9_eq : shortlistM 9 sc1 q1n50 = q1n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n50c5 : List (List Nat) := [[18,72,160,768],[66,136,48,768],[130,72,48,768],[258,136,48,576],[258,520,80,160]]
theorem q1n50c5_eq : shortlistM 5 sc1 q1n50 = q1n50c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n50_ok : split4 9 5 sc1 q1n50=true := by
  unfold split4; rw [q1n50c5_eq,q1n50c9_eq]; decide +kernel
def q1n51 : List Nat := [516,72,48,384]
def q1n51c9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,132,544,320],[34,132,80,768],[130,36,80,768],[258,36,80,640],[258,132,80,544]]
theorem q1n51c9_eq : shortlistM 9 sc1 q1n51 = q1n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n51c5 : List (List Nat) := [[18,136,544,320],[18,264,544,192],[34,136,80,768],[34,264,80,640],[130,264,80,544],[258,136,80,544]]
theorem q1n51c5_eq : shortlistM 5 sc1 q1n51 = q1n51c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n51_ok : split4 9 5 sc1 q1n51=true := by
  unfold split4; rw [q1n51c5_eq,q1n51c9_eq]; decide +kernel
def q1n52 : List Nat := [516,72,144,288]
def q1n52c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,20,320,640],[130,20,544,320],[258,36,80,640],[258,68,48,640],[258,132,48,576],[258,132,80,544]]
theorem q1n52c9_eq : shortlistM 9 sc1 q1n52 = q1n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n52c5 : List (List Nat) := [[18,40,320,640],[34,264,80,640],[66,264,48,640],[130,264,48,576],[130,264,80,544],[258,40,80,640]]
theorem q1n52c5_eq : shortlistM 5 sc1 q1n52 = q1n52c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n52_ok : split4 9 5 sc1 q1n52=true := by
  unfold split4; rw [q1n52c5_eq,q1n52c9_eq]; decide +kernel
def q1n53 : List Nat := [516,72,272,160]
def q1n53c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[130,36,80,768],[130,68,48,768],[258,20,544,192]]
theorem q1n53c9_eq : shortlistM 9 sc1 q1n53 = q1n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n53c5 : List (List Nat) := [[18,40,192,768],[34,136,80,768],[130,40,80,768],[258,136,80,544],[258,520,48,192]]
theorem q1n53c5_eq : shortlistM 5 sc1 q1n53 = q1n53c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n53_ok : split4 9 5 sc1 q1n53=true := by
  unfold split4; rw [q1n53c5_eq,q1n53c9_eq]; decide +kernel
def q1n54 : List Nat := [516,136,48,320]
def q1n54c9 : List (List Nat) := [[34,20,192,768],[34,132,80,768],[130,36,80,768]]
theorem q1n54c9_eq : shortlistM 9 sc1 q1n54 = q1n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n54c5 : List (List Nat) := [[34,264,80,640],[130,264,80,544]]
theorem q1n54c5_eq : shortlistM 5 sc1 q1n54 = q1n54c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n54_ok : split4 9 5 sc1 q1n54=true := by
  unfold split4; rw [q1n54c5_eq,q1n54c9_eq]; decide +kernel
def q1n55 : List Nat := [516,136,80,288]
def q1n55c9 : List (List Nat) := [[66,20,160,768],[66,132,48,768],[130,68,48,768]]
theorem q1n55c9_eq : shortlistM 9 sc1 q1n55 = q1n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n55c5 : List (List Nat) := [[66,264,48,640],[130,264,48,576]]
theorem q1n55c5_eq : shortlistM 5 sc1 q1n55 = q1n55c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n55_ok : split4 9 5 sc1 q1n55=true := by
  unfold split4; rw [q1n55c5_eq,q1n55c9_eq]; decide +kernel
def q1n56 : List Nat := [516,264,48,192]
def q1n56c9 : List (List Nat) := [[18,36,320,640],[258,36,80,640]]
theorem q1n56c9_eq : shortlistM 9 sc1 q1n56 = q1n56c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n56c5 : List (List Nat) := []
theorem q1n56c5_eq : shortlistM 5 sc1 q1n56 = q1n56c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n56_ok : split4 9 5 sc1 q1n56=true := by
  unfold split4; rw [q1n56c5_eq,q1n56c9_eq]; decide +kernel
def q1n57 : List Nat := [516,264,80,160]
def q1n57c9 : List (List Nat) := [[18,68,288,640],[258,68,48,640]]
theorem q1n57c9_eq : shortlistM 9 sc1 q1n57 = q1n57c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n57c5 : List (List Nat) := []
theorem q1n57c5_eq : shortlistM 5 sc1 q1n57 = q1n57c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac5_eq]; decide +kernel
theorem q1n57_ok : split4 9 5 sc1 q1n57=true := by
  unfold split4; rw [q1n57c5_eq,q1n57c9_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 3)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17,q1n18,q1n19,q1n20,q1n21,q1n22,q1n23,q1n24,q1n25,q1n26,q1n27,q1n28,q1n29,q1n30,q1n31,q1n32,q1n33,q1n34,q1n35,q1n36,q1n37,q1n38,q1n39,q1n40,q1n41,q1n42,q1n43,q1n44,q1n45,q1n46,q1n47,q1n48,q1n49,q1n50,q1n51,q1n52,q1n53,q1n54,q1n55,q1n56,q1n57] := by rw [opts3_eq]; decide +kernel
theorem q1ok : checkFirst4 9 3 5 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,q1n18_ok,q1n19_ok,q1n20_ok,q1n21_ok,q1n22_ok,q1n23_ok,q1n24_ok,q1n25_ok,q1n26_ok,q1n27_ok,q1n28_ok,q1n29_ok,q1n30_ok,q1n31_ok,q1n32_ok,q1n33_ok,q1n34_ok,q1n35_ok,q1n36_ok,q1n37_ok,q1n38_ok,q1n39_ok,q1n40_ok,q1n41_ok,q1n42_ok,q1n43_ok,q1n44_ok,q1n45_ok,q1n46_ok,q1n47_ok,q1n48_ok,q1n49_ok,q1n50_ok,q1n51_ok,q1n52_ok,q1n53_ok,q1n54_ok,q1n55_ok,q1n56_ok,q1n57_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
