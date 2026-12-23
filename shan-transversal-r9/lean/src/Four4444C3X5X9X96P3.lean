import Four4444C3X5X9X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc3 : List Nat := [129,18,260,520]
def q3ac9 : List (List Nat) := [[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,272,576],[34,132,528,320],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288]]
theorem q3ac9_eq : (opts9.filter (looseApart sc3)) = q3ac9 := by decide +kernel
def q3ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[10,528,160,320],[10,528,288,192],[34,72,144,768],[34,72,272,640],[34,72,528,384],[34,136,80,768],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,80,768],[130,40,272,576],[130,40,528,320],[130,72,48,768],[130,72,272,544],[130,72,528,288],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q3ac5_eq : (opts5.filter (looseApart sc3)) = q3ac5 := by decide +kernel
private theorem q3fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q3n0 : List Nat := [12,48,192,768]
def q3n0c9 : List (List Nat) := [[258,20,160,576],[258,36,144,576],[258,68,528,160],[258,516,80,160]]
theorem q3n0c9_eq : shortlistM 9 sc3 q3n0 = q3n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n0c5 : List (List Nat) := [[66,264,528,160],[258,40,144,576],[258,72,528,160]]
theorem q3n0c5_eq : shortlistM 5 sc3 q3n0 = q3n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n0_ok : split4 9 5 sc3 q3n0=true := by
  unfold split4; rw [q3n0c5_eq,q3n0c9_eq]; decide +kernel
def q3n1 : List Nat := [12,48,320,640]
def q3n1c9 : List (List Nat) := [[130,20,288,576],[130,36,272,576],[130,68,272,544],[130,68,528,288],[130,516,80,288],[258,132,80,544],[514,132,80,288]]
theorem q3n1c9_eq : shortlistM 9 sc3 q3n1 = q3n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n1c5 : List (List Nat) := [[130,40,272,576],[130,72,272,544],[130,72,528,288],[258,136,80,544],[514,136,80,288]]
theorem q3n1c5_eq : shortlistM 5 sc3 q3n1 = q3n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n1_ok : split4 9 5 sc3 q3n1=true := by
  unfold split4; rw [q3n1c5_eq,q3n1c9_eq]; decide +kernel
def q3n2 : List Nat := [12,48,576,384]
def q3n2c9 : List (List Nat) := [[66,132,272,544],[66,132,528,288],[258,68,144,544],[514,68,144,288]]
theorem q3n2c9_eq : shortlistM 9 sc3 q3n2 = q3n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n2c5 : List (List Nat) := [[66,136,272,544],[66,136,528,288],[66,264,144,544],[258,72,144,544],[514,72,144,288]]
theorem q3n2c5_eq : shortlistM 5 sc3 q3n2 = q3n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n2_ok : split4 9 5 sc3 q3n2=true := by
  unfold split4; rw [q3n2c5_eq,q3n2c9_eq]; decide +kernel
def q3n3 : List Nat := [12,80,160,768]
def q3n3c9 : List (List Nat) := [[258,20,544,192],[258,36,528,192],[258,68,144,544],[258,516,48,192]]
theorem q3n3c9_eq : shortlistM 9 sc3 q3n3 = q3n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n3c5 : List (List Nat) := [[34,264,528,192],[258,40,528,192],[258,72,144,544]]
theorem q3n3c5_eq : shortlistM 5 sc3 q3n3 = q3n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n3_ok : split4 9 5 sc3 q3n3=true := by
  unfold split4; rw [q3n3c5_eq,q3n3c9_eq]; decide +kernel
def q3n4 : List Nat := [12,80,288,640]
def q3n4c9 : List (List Nat) := [[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,516,48,320],[258,132,48,576],[514,132,48,320]]
theorem q3n4c9_eq : shortlistM 9 sc3 q3n4 = q3n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n4c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,72,272,544],[258,136,48,576],[514,136,48,320]]
theorem q3n4c5_eq : shortlistM 5 sc3 q3n4 = q3n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n4_ok : split4 9 5 sc3 q3n4=true := by
  unfold split4; rw [q3n4c5_eq,q3n4c9_eq]; decide +kernel
def q3n5 : List Nat := [12,80,544,384]
def q3n5c9 : List (List Nat) := [[34,132,272,576],[34,132,528,320],[258,36,144,576],[514,36,144,320]]
theorem q3n5c9_eq : shortlistM 9 sc3 q3n5 = q3n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n5c5 : List (List Nat) := [[34,136,272,576],[34,136,528,320],[34,264,144,576],[258,40,144,576],[514,40,144,320]]
theorem q3n5c5_eq : shortlistM 5 sc3 q3n5 = q3n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n5_ok : split4 9 5 sc3 q3n5=true := by
  unfold split4; rw [q3n5c5_eq,q3n5c9_eq]; decide +kernel
def q3n6 : List Nat := [12,144,288,576]
def q3n6c9 : List (List Nat) := [[66,132,272,544]]
theorem q3n6c9_eq : shortlistM 9 sc3 q3n6 = q3n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n6c5 : List (List Nat) := [[66,136,272,544]]
theorem q3n6c5_eq : shortlistM 5 sc3 q3n6 = q3n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n6_ok : split4 9 5 sc3 q3n6=true := by
  unfold split4; rw [q3n6c5_eq,q3n6c9_eq]; decide +kernel
def q3n7 : List Nat := [12,144,544,320]
def q3n7c9 : List (List Nat) := [[34,132,272,576]]
theorem q3n7c9_eq : shortlistM 9 sc3 q3n7 = q3n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n7c5 : List (List Nat) := [[34,136,272,576]]
theorem q3n7c5_eq : shortlistM 5 sc3 q3n7 = q3n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n7_ok : split4 9 5 sc3 q3n7=true := by
  unfold split4; rw [q3n7c5_eq,q3n7c9_eq]; decide +kernel
def q3n8 : List Nat := [12,272,160,576]
def q3n8c9 : List (List Nat) := [[258,68,144,544]]
theorem q3n8c9_eq : shortlistM 9 sc3 q3n8 = q3n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n8c5 : List (List Nat) := [[258,72,144,544]]
theorem q3n8c5_eq : shortlistM 5 sc3 q3n8 = q3n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n8_ok : split4 9 5 sc3 q3n8=true := by
  unfold split4; rw [q3n8c5_eq,q3n8c9_eq]; decide +kernel
def q3n9 : List Nat := [12,272,544,192]
def q3n9c9 : List (List Nat) := [[258,36,144,576]]
theorem q3n9c9_eq : shortlistM 9 sc3 q3n9 = q3n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n9c5 : List (List Nat) := [[258,40,144,576]]
theorem q3n9c5_eq : shortlistM 5 sc3 q3n9 = q3n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n9_ok : split4 9 5 sc3 q3n9=true := by
  unfold split4; rw [q3n9c5_eq,q3n9c9_eq]; decide +kernel
def q3n10 : List Nat := [12,528,160,320]
def q3n10c9 : List (List Nat) := [[258,20,544,192]]
theorem q3n10c9_eq : shortlistM 9 sc3 q3n10 = q3n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n10c5 : List (List Nat) := []
theorem q3n10c5_eq : shortlistM 5 sc3 q3n10 = q3n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n10_ok : split4 9 5 sc3 q3n10=true := by
  unfold split4; rw [q3n10c5_eq,q3n10c9_eq]; decide +kernel
def q3n11 : List Nat := [12,528,288,192]
def q3n11c9 : List (List Nat) := [[258,20,160,576]]
theorem q3n11c9_eq : shortlistM 9 sc3 q3n11 = q3n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n11c5 : List (List Nat) := []
theorem q3n11c5_eq : shortlistM 5 sc3 q3n11 = q3n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n11_ok : split4 9 5 sc3 q3n11=true := by
  unfold split4; rw [q3n11c5_eq,q3n11c9_eq]; decide +kernel
def q3n12 : List Nat := [20,40,192,768]
def q3n12c9 : List (List Nat) := []
theorem q3n12c9_eq : shortlistM 9 sc3 q3n12 = q3n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n12c5 : List (List Nat) := [[10,528,160,320],[66,264,528,160]]
theorem q3n12c5_eq : shortlistM 5 sc3 q3n12 = q3n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n12_ok : split4 9 5 sc3 q3n12=true := by
  unfold split4; rw [q3n12c5_eq,q3n12c9_eq]; decide +kernel
def q3n13 : List Nat := [20,40,320,640]
def q3n13c9 : List (List Nat) := [[514,36,272,192],[514,132,80,288]]
theorem q3n13c9_eq : shortlistM 9 sc3 q3n13 = q3n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n13c5 : List (List Nat) := [[514,136,80,288]]
theorem q3n13c5_eq : shortlistM 5 sc3 q3n13 = q3n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n13_ok : split4 9 5 sc3 q3n13=true := by
  unfold split4; rw [q3n13c5_eq,q3n13c9_eq]; decide +kernel
def q3n14 : List Nat := [20,40,576,384]
def q3n14c9 : List (List Nat) := [[66,36,144,768],[66,36,272,640],[66,132,272,544],[66,132,528,288],[514,36,144,320],[514,36,272,192],[514,68,144,288]]
theorem q3n14c9_eq : shortlistM 9 sc3 q3n14 = q3n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n14c5 : List (List Nat) := [[10,144,544,320],[10,272,544,192],[10,528,288,192],[66,136,272,544],[66,136,528,288],[66,264,144,544],[514,72,144,288]]
theorem q3n14c5_eq : shortlistM 5 sc3 q3n14 = q3n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n14_ok : split4 9 5 sc3 q3n14=true := by
  unfold split4; rw [q3n14c5_eq,q3n14c9_eq]; decide +kernel
def q3n15 : List Nat := [20,72,160,768]
def q3n15c9 : List (List Nat) := []
theorem q3n15c9_eq : shortlistM 9 sc3 q3n15 = q3n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n15c5 : List (List Nat) := [[10,528,288,192],[34,264,528,192]]
theorem q3n15c5_eq : shortlistM 5 sc3 q3n15 = q3n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n15_ok : split4 9 5 sc3 q3n15=true := by
  unfold split4; rw [q3n15c5_eq,q3n15c9_eq]; decide +kernel
def q3n16 : List Nat := [20,72,288,640]
def q3n16c9 : List (List Nat) := [[514,68,272,160],[514,132,48,320]]
theorem q3n16c9_eq : shortlistM 9 sc3 q3n16 = q3n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n16c5 : List (List Nat) := [[514,136,48,320]]
theorem q3n16c5_eq : shortlistM 5 sc3 q3n16 = q3n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n16_ok : split4 9 5 sc3 q3n16=true := by
  unfold split4; rw [q3n16c5_eq,q3n16c9_eq]; decide +kernel
def q3n17 : List Nat := [20,72,544,384]
def q3n17c9 : List (List Nat) := [[34,68,144,768],[34,68,272,640],[34,132,272,576],[34,132,528,320],[514,36,144,320],[514,68,144,288],[514,68,272,160]]
theorem q3n17c9_eq : shortlistM 9 sc3 q3n17 = q3n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n17c5 : List (List Nat) := [[10,144,288,576],[10,272,160,576],[10,528,160,320],[34,136,272,576],[34,136,528,320],[34,264,144,576],[514,40,144,320]]
theorem q3n17c5_eq : shortlistM 5 sc3 q3n17 = q3n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n17_ok : split4 9 5 sc3 q3n17=true := by
  unfold split4; rw [q3n17c5_eq,q3n17c9_eq]; decide +kernel
def q3n18 : List Nat := [20,136,288,576]
def q3n18c9 : List (List Nat) := [[66,36,272,640],[66,132,272,544]]
theorem q3n18c9_eq : shortlistM 9 sc3 q3n18 = q3n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n18c5 : List (List Nat) := [[10,48,320,640],[66,40,272,640],[66,264,48,640]]
theorem q3n18c5_eq : shortlistM 5 sc3 q3n18 = q3n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n18_ok : split4 9 5 sc3 q3n18=true := by
  unfold split4; rw [q3n18c5_eq,q3n18c9_eq]; decide +kernel
def q3n19 : List Nat := [20,136,544,320]
def q3n19c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576]]
theorem q3n19c9_eq : shortlistM 9 sc3 q3n19 = q3n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n19c5 : List (List Nat) := [[10,80,288,640],[34,72,272,640],[34,264,80,640]]
theorem q3n19c5_eq : shortlistM 5 sc3 q3n19 = q3n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n19_ok : split4 9 5 sc3 q3n19=true := by
  unfold split4; rw [q3n19c5_eq,q3n19c9_eq]; decide +kernel
def q3n20 : List Nat := [20,264,160,576]
def q3n20c9 : List (List Nat) := []
theorem q3n20c9_eq : shortlistM 9 sc3 q3n20 = q3n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n20c5 : List (List Nat) := [[10,48,192,768],[10,528,288,192]]
theorem q3n20c5_eq : shortlistM 5 sc3 q3n20 = q3n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n20_ok : split4 9 5 sc3 q3n20=true := by
  unfold split4; rw [q3n20c5_eq,q3n20c9_eq]; decide +kernel
def q3n21 : List Nat := [20,264,544,192]
def q3n21c9 : List (List Nat) := []
theorem q3n21c9_eq : shortlistM 9 sc3 q3n21 = q3n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n21c5 : List (List Nat) := [[10,80,160,768],[10,528,160,320]]
theorem q3n21c5_eq : shortlistM 5 sc3 q3n21 = q3n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n21_ok : split4 9 5 sc3 q3n21=true := by
  unfold split4; rw [q3n21c5_eq,q3n21c9_eq]; decide +kernel
def q3n22 : List Nat := [36,72,144,768]
def q3n22c9 : List (List Nat) := [[34,20,576,384],[34,68,272,640],[34,68,528,384],[34,516,80,384],[34,516,272,192],[66,20,544,384],[66,516,48,384],[66,516,272,160],[130,68,272,544]]
theorem q3n22c9_eq : shortlistM 9 sc3 q3n22 = q3n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n22c5 : List (List Nat) := [[34,264,80,640],[34,264,528,192],[66,40,272,640],[66,40,528,384],[66,264,48,640],[66,264,528,160],[130,40,272,576],[130,264,48,576],[130,264,80,544]]
theorem q3n22c5_eq : shortlistM 5 sc3 q3n22 = q3n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n22_ok : split4 9 5 sc3 q3n22=true := by
  unfold split4; rw [q3n22c5_eq,q3n22c9_eq]; decide +kernel
def q3n23 : List Nat := [36,72,272,640]
def q3n23c9 : List (List Nat) := [[258,68,144,544],[514,68,48,384],[514,68,144,288]]
theorem q3n23c9_eq : shortlistM 9 sc3 q3n23 = q3n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n23c5 : List (List Nat) := [[258,40,144,576],[258,136,48,576],[258,136,80,544],[514,40,80,384],[514,40,144,320],[514,136,48,320],[514,136,80,288]]
theorem q3n23c5_eq : shortlistM 5 sc3 q3n23 = q3n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n23_ok : split4 9 5 sc3 q3n23=true := by
  unfold split4; rw [q3n23c5_eq,q3n23c9_eq]; decide +kernel
def q3n24 : List Nat := [36,72,528,384]
def q3n24c9 : List (List Nat) := [[34,68,144,768],[34,68,272,640],[34,132,272,576],[66,132,272,544],[258,68,144,544],[514,68,144,288],[514,68,272,160]]
theorem q3n24c9_eq : shortlistM 9 sc3 q3n24 = q3n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n24c5 : List (List Nat) := [[34,264,144,576],[66,40,144,768],[66,40,272,640],[66,264,144,544],[258,40,144,576],[514,40,144,320],[514,40,272,192]]
theorem q3n24c5_eq : shortlistM 5 sc3 q3n24 = q3n24c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n24_ok : split4 9 5 sc3 q3n24=true := by
  unfold split4; rw [q3n24c5_eq,q3n24c9_eq]; decide +kernel
def q3n25 : List Nat := [36,136,80,768]
def q3n25c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640],[130,20,544,320],[130,68,272,544],[258,20,544,192],[258,68,48,640],[258,68,144,544]]
theorem q3n25c9_eq : shortlistM 9 sc3 q3n25 = q3n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n25c5 : List (List Nat) := [[10,48,320,640],[10,144,544,320],[10,272,544,192],[34,72,272,640],[34,264,144,576],[66,40,272,640],[66,264,48,640],[66,264,144,544],[130,40,272,576],[130,72,272,544],[130,264,48,576],[258,40,144,576],[258,72,48,640],[258,72,144,544]]
theorem q3n25c5_eq : shortlistM 5 sc3 q3n25 = q3n25c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n25_ok : split4 9 5 sc3 q3n25=true := by
  unfold split4; rw [q3n25c5_eq,q3n25c9_eq]; decide +kernel
def q3n26 : List Nat := [36,136,272,576]
def q3n26c9 : List (List Nat) := [[66,20,288,640],[66,20,544,384],[258,68,48,640],[258,68,144,544]]
theorem q3n26c9_eq : shortlistM 9 sc3 q3n26 = q3n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n26c5 : List (List Nat) := [[10,48,320,640],[10,80,288,640],[10,80,544,384],[10,144,544,320],[66,264,48,640],[66,264,144,544],[258,40,80,640],[258,72,48,640],[258,72,144,544]]
theorem q3n26c5_eq : shortlistM 5 sc3 q3n26 = q3n26c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n26_ok : split4 9 5 sc3 q3n26=true := by
  unfold split4; rw [q3n26c5_eq,q3n26c9_eq]; decide +kernel
def q3n27 : List Nat := [36,136,528,320]
def q3n27c9 : List (List Nat) := [[34,20,576,384],[34,68,272,640],[34,132,272,576],[66,20,288,640],[66,20,544,384],[66,132,272,544],[258,20,544,192],[258,132,80,544]]
theorem q3n27c9_eq : shortlistM 9 sc3 q3n27 = q3n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n27c5 : List (List Nat) := [[34,72,272,640],[34,264,80,640],[66,40,272,640],[258,40,80,640]]
theorem q3n27c5_eq : shortlistM 5 sc3 q3n27 = q3n27c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n27_ok : split4 9 5 sc3 q3n27=true := by
  unfold split4; rw [q3n27c5_eq,q3n27c9_eq]; decide +kernel
def q3n28 : List Nat := [36,264,80,640]
def q3n28c9 : List (List Nat) := [[130,20,544,320],[130,68,48,768],[130,68,272,544],[258,20,544,192],[258,68,144,544]]
theorem q3n28c9_eq : shortlistM 9 sc3 q3n28 = q3n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n28c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,72,48,768],[130,72,272,544],[258,40,144,576],[258,40,528,192],[258,72,144,544],[258,136,48,576],[514,40,144,320],[514,40,272,192],[514,136,48,320]]
theorem q3n28c5_eq : shortlistM 5 sc3 q3n28 = q3n28c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n28_ok : split4 9 5 sc3 q3n28=true := by
  unfold split4; rw [q3n28c5_eq,q3n28c9_eq]; decide +kernel
def q3n29 : List Nat := [36,264,144,576]
def q3n29c9 : List (List Nat) := [[66,20,544,384]]
theorem q3n29c9_eq : shortlistM 9 sc3 q3n29 = q3n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n29c5 : List (List Nat) := [[66,40,528,384],[66,136,48,768],[66,136,272,544]]
theorem q3n29c5_eq : shortlistM 5 sc3 q3n29 = q3n29c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n29_ok : split4 9 5 sc3 q3n29=true := by
  unfold split4; rw [q3n29c5_eq,q3n29c9_eq]; decide +kernel
def q3n30 : List Nat := [36,264,528,192]
def q3n30c9 : List (List Nat) := [[66,20,160,768],[258,20,160,576]]
theorem q3n30c9_eq : shortlistM 9 sc3 q3n30 = q3n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n30c5 : List (List Nat) := [[66,40,144,768],[258,40,144,576]]
theorem q3n30c5_eq : shortlistM 5 sc3 q3n30 = q3n30c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n30_ok : split4 9 5 sc3 q3n30=true := by
  unfold split4; rw [q3n30c5_eq,q3n30c9_eq]; decide +kernel
def q3n31 : List Nat := [68,40,144,768]
def q3n31c9 : List (List Nat) := [[34,20,576,384],[34,516,80,384],[34,516,272,192],[66,20,544,384],[66,36,272,640],[66,36,528,384],[66,516,48,384],[66,516,272,160],[130,36,272,576]]
theorem q3n31c9_eq : shortlistM 9 sc3 q3n31 = q3n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n31c5 : List (List Nat) := [[34,72,272,640],[34,72,528,384],[34,264,80,640],[34,264,528,192],[66,264,48,640],[66,264,528,160],[130,72,272,544],[130,264,48,576],[130,264,80,544]]
theorem q3n31c5_eq : shortlistM 5 sc3 q3n31 = q3n31c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n31_ok : split4 9 5 sc3 q3n31=true := by
  unfold split4; rw [q3n31c5_eq,q3n31c9_eq]; decide +kernel
def q3n32 : List Nat := [68,40,272,640]
def q3n32c9 : List (List Nat) := [[258,36,144,576],[514,36,80,384],[514,36,144,320]]
theorem q3n32c9_eq : shortlistM 9 sc3 q3n32 = q3n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n32c5 : List (List Nat) := [[258,72,144,544],[258,136,48,576],[258,136,80,544],[514,72,48,384],[514,72,144,288],[514,136,48,320],[514,136,80,288]]
theorem q3n32c5_eq : shortlistM 5 sc3 q3n32 = q3n32c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n32_ok : split4 9 5 sc3 q3n32=true := by
  unfold split4; rw [q3n32c5_eq,q3n32c9_eq]; decide +kernel
def q3n33 : List Nat := [68,40,528,384]
def q3n33c9 : List (List Nat) := [[34,132,272,576],[66,36,144,768],[66,36,272,640],[66,132,272,544],[258,36,144,576],[514,36,144,320],[514,36,272,192]]
theorem q3n33c9_eq : shortlistM 9 sc3 q3n33 = q3n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n33c5 : List (List Nat) := [[34,72,144,768],[34,72,272,640],[34,264,144,576],[66,264,144,544],[258,72,144,544],[514,72,144,288],[514,72,272,160]]
theorem q3n33c5_eq : shortlistM 5 sc3 q3n33 = q3n33c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n33_ok : split4 9 5 sc3 q3n33=true := by
  unfold split4; rw [q3n33c5_eq,q3n33c9_eq]; decide +kernel
def q3n34 : List Nat := [68,136,48,768]
def q3n34c9 : List (List Nat) := [[66,20,288,640],[66,36,272,640],[130,20,288,576],[130,36,272,576],[258,20,160,576],[258,36,80,640],[258,36,144,576]]
theorem q3n34c9_eq : shortlistM 9 sc3 q3n34 = q3n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n34c5 : List (List Nat) := [[10,80,288,640],[10,144,288,576],[10,272,160,576],[34,72,272,640],[34,264,80,640],[34,264,144,576],[66,40,272,640],[66,264,144,544],[130,40,272,576],[130,72,272,544],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,72,144,544]]
theorem q3n34c5_eq : shortlistM 5 sc3 q3n34 = q3n34c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n34_ok : split4 9 5 sc3 q3n34=true := by
  unfold split4; rw [q3n34c5_eq,q3n34c9_eq]; decide +kernel
def q3n35 : List Nat := [68,136,272,544]
def q3n35c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[258,36,80,640],[258,36,144,576]]
theorem q3n35c9_eq : shortlistM 9 sc3 q3n35 = q3n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n35c5 : List (List Nat) := [[10,48,320,640],[10,48,576,384],[10,80,288,640],[10,144,288,576],[34,264,80,640],[34,264,144,576],[258,40,80,640],[258,40,144,576],[258,72,48,640]]
theorem q3n35c5_eq : shortlistM 5 sc3 q3n35 = q3n35c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n35_ok : split4 9 5 sc3 q3n35=true := by
  unfold split4; rw [q3n35c5_eq,q3n35c9_eq]; decide +kernel
def q3n36 : List Nat := [68,136,528,288]
def q3n36c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[34,132,272,576],[66,20,544,384],[66,36,272,640],[66,132,272,544],[258,20,160,576],[258,132,48,576]]
theorem q3n36c9_eq : shortlistM 9 sc3 q3n36 = q3n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n36c5 : List (List Nat) := [[34,72,272,640],[66,40,272,640],[66,264,48,640],[258,72,48,640]]
theorem q3n36c5_eq : shortlistM 5 sc3 q3n36 = q3n36c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n36_ok : split4 9 5 sc3 q3n36=true := by
  unfold split4; rw [q3n36c5_eq,q3n36c9_eq]; decide +kernel
def q3n37 : List Nat := [68,264,48,640]
def q3n37c9 : List (List Nat) := [[130,20,288,576],[130,36,80,768],[130,36,272,576],[258,20,160,576],[258,36,144,576]]
theorem q3n37c9_eq : shortlistM 9 sc3 q3n37 = q3n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n37c5 : List (List Nat) := [[130,40,80,768],[130,40,272,576],[130,72,272,544],[130,72,528,288],[258,40,144,576],[258,72,144,544],[258,72,528,160],[258,136,80,544],[514,72,144,288],[514,72,272,160],[514,136,80,288]]
theorem q3n37c5_eq : shortlistM 5 sc3 q3n37 = q3n37c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n37_ok : split4 9 5 sc3 q3n37=true := by
  unfold split4; rw [q3n37c5_eq,q3n37c9_eq]; decide +kernel
def q3n38 : List Nat := [68,264,144,544]
def q3n38c9 : List (List Nat) := [[34,20,576,384]]
theorem q3n38c9_eq : shortlistM 9 sc3 q3n38 = q3n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n38c5 : List (List Nat) := [[34,72,528,384],[34,136,80,768],[34,136,272,576]]
theorem q3n38c5_eq : shortlistM 5 sc3 q3n38 = q3n38c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n38_ok : split4 9 5 sc3 q3n38=true := by
  unfold split4; rw [q3n38c5_eq,q3n38c9_eq]; decide +kernel
def q3n39 : List Nat := [68,264,528,160]
def q3n39c9 : List (List Nat) := [[34,20,192,768],[258,20,544,192]]
theorem q3n39c9_eq : shortlistM 9 sc3 q3n39 = q3n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n39c5 : List (List Nat) := [[34,72,144,768],[258,72,144,544]]
theorem q3n39c5_eq : shortlistM 5 sc3 q3n39 = q3n39c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n39_ok : split4 9 5 sc3 q3n39=true := by
  unfold split4; rw [q3n39c5_eq,q3n39c9_eq]; decide +kernel
def q3n40 : List Nat := [132,40,80,768]
def q3n40c9 : List (List Nat) := [[34,20,320,640],[34,516,144,320],[130,20,544,320],[130,36,528,320],[130,516,48,320],[514,36,144,320]]
theorem q3n40c9_eq : shortlistM 9 sc3 q3n40 = q3n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n40c5 : List (List Nat) := [[10,48,320,640],[10,144,544,320]]
theorem q3n40c5_eq : shortlistM 5 sc3 q3n40 = q3n40c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n40_ok : split4 9 5 sc3 q3n40=true := by
  unfold split4; rw [q3n40c5_eq,q3n40c9_eq]; decide +kernel
def q3n41 : List Nat := [132,40,272,576]
def q3n41c9 : List (List Nat) := [[66,20,288,640],[66,20,544,384],[66,36,528,384],[66,516,48,384],[66,516,144,288],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q3n41c9_eq : shortlistM 9 sc3 q3n41 = q3n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n41c5 : List (List Nat) := [[10,48,320,640],[10,80,288,640],[10,80,544,384],[10,144,544,320],[66,136,528,288],[514,72,48,384],[514,72,144,288],[514,136,48,320],[514,136,80,288]]
theorem q3n41c5_eq : shortlistM 5 sc3 q3n41 = q3n41c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n41_ok : split4 9 5 sc3 q3n41=true := by
  unfold split4; rw [q3n41c5_eq,q3n41c9_eq]; decide +kernel
def q3n42 : List Nat := [132,40,528,320]
def q3n42c9 : List (List Nat) := [[34,20,576,384],[34,516,80,384],[66,20,288,640],[66,20,544,384],[514,20,288,192],[514,36,80,384]]
theorem q3n42c9_eq : shortlistM 9 sc3 q3n42 = q3n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n42c5 : List (List Nat) := []
theorem q3n42c5_eq : shortlistM 5 sc3 q3n42 = q3n42c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n42_ok : split4 9 5 sc3 q3n42=true := by
  unfold split4; rw [q3n42c5_eq,q3n42c9_eq]; decide +kernel
def q3n43 : List Nat := [132,72,48,768]
def q3n43c9 : List (List Nat) := [[66,20,288,640],[66,516,144,288],[130,20,288,576],[130,68,528,288],[130,516,80,288],[514,68,144,288]]
theorem q3n43c9_eq : shortlistM 9 sc3 q3n43 = q3n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n43c5 : List (List Nat) := [[10,80,288,640],[10,144,288,576]]
theorem q3n43c5_eq : shortlistM 5 sc3 q3n43 = q3n43c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n43_ok : split4 9 5 sc3 q3n43=true := by
  unfold split4; rw [q3n43c5_eq,q3n43c9_eq]; decide +kernel
def q3n44 : List Nat := [132,72,272,544]
def q3n44c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[34,68,528,384],[34,516,80,384],[34,516,144,320],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q3n44c9_eq : shortlistM 9 sc3 q3n44 = q3n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n44c5 : List (List Nat) := [[10,48,320,640],[10,48,576,384],[10,80,288,640],[10,144,288,576],[34,136,528,320],[514,40,80,384],[514,40,144,320],[514,136,48,320],[514,136,80,288]]
theorem q3n44c5_eq : shortlistM 5 sc3 q3n44 = q3n44c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n44_ok : split4 9 5 sc3 q3n44=true := by
  unfold split4; rw [q3n44c5_eq,q3n44c9_eq]; decide +kernel
def q3n45 : List Nat := [132,72,528,288]
def q3n45c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[66,20,544,384],[66,516,48,384],[514,20,160,320],[514,68,48,384]]
theorem q3n45c9_eq : shortlistM 9 sc3 q3n45 = q3n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n45c5 : List (List Nat) := []
theorem q3n45c5_eq : shortlistM 5 sc3 q3n45 = q3n45c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n45_ok : split4 9 5 sc3 q3n45=true := by
  unfold split4; rw [q3n45c5_eq,q3n45c9_eq]; decide +kernel
def q3n46 : List Nat := [132,264,48,576]
def q3n46c9 : List (List Nat) := [[514,68,144,288]]
theorem q3n46c9_eq : shortlistM 9 sc3 q3n46 = q3n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n46c5 : List (List Nat) := [[66,136,528,288],[514,72,144,288],[514,136,80,288]]
theorem q3n46c5_eq : shortlistM 5 sc3 q3n46 = q3n46c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n46_ok : split4 9 5 sc3 q3n46=true := by
  unfold split4; rw [q3n46c5_eq,q3n46c9_eq]; decide +kernel
def q3n47 : List Nat := [132,264,80,544]
def q3n47c9 : List (List Nat) := [[514,36,144,320]]
theorem q3n47c9_eq : shortlistM 9 sc3 q3n47 = q3n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n47c5 : List (List Nat) := [[34,136,528,320],[514,40,144,320],[514,136,48,320]]
theorem q3n47c5_eq : shortlistM 5 sc3 q3n47 = q3n47c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n47_ok : split4 9 5 sc3 q3n47=true := by
  unfold split4; rw [q3n47c5_eq,q3n47c9_eq]; decide +kernel
def q3n48 : List Nat := [516,40,80,384]
def q3n48c9 : List (List Nat) := [[34,68,144,768],[34,68,272,640],[34,132,272,576],[34,132,528,320],[66,36,144,768],[66,36,272,640],[66,132,272,544],[130,36,272,576],[130,36,528,320],[130,68,272,544],[258,36,144,576],[258,36,528,192],[258,68,144,544],[514,36,144,320],[514,36,272,192]]
theorem q3n48c9_eq : shortlistM 9 sc3 q3n48 = q3n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n48c5 : List (List Nat) := [[10,144,544,320],[10,272,544,192],[34,72,144,768],[34,72,272,640],[130,72,272,544],[258,72,144,544]]
theorem q3n48c5_eq : shortlistM 5 sc3 q3n48 = q3n48c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n48_ok : split4 9 5 sc3 q3n48=true := by
  unfold split4; rw [q3n48c5_eq,q3n48c9_eq]; decide +kernel
def q3n49 : List Nat := [516,40,144,320]
def q3n49c9 : List (List Nat) := [[34,20,192,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[66,36,272,640],[66,132,272,544],[130,36,80,768],[130,36,272,576],[130,68,272,544]]
theorem q3n49c9_eq : shortlistM 9 sc3 q3n49 = q3n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n49c5 : List (List Nat) := [[34,72,272,640],[130,72,272,544]]
theorem q3n49c5_eq : shortlistM 5 sc3 q3n49 = q3n49c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n49_ok : split4 9 5 sc3 q3n49=true := by
  unfold split4; rw [q3n49c5_eq,q3n49c9_eq]; decide +kernel
def q3n50 : List Nat := [516,40,272,192]
def q3n50c9 : List (List Nat) := [[66,36,144,768],[258,36,80,640],[258,36,144,576]]
theorem q3n50c9_eq : shortlistM 9 sc3 q3n50 = q3n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n50c5 : List (List Nat) := []
theorem q3n50c5_eq : shortlistM 5 sc3 q3n50 = q3n50c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n50_ok : split4 9 5 sc3 q3n50=true := by
  unfold split4; rw [q3n50c5_eq,q3n50c9_eq]; decide +kernel
def q3n51 : List Nat := [516,72,48,384]
def q3n51c9 : List (List Nat) := [[34,68,144,768],[34,68,272,640],[34,132,272,576],[66,36,144,768],[66,36,272,640],[66,132,272,544],[66,132,528,288],[130,36,272,576],[130,68,272,544],[130,68,528,288],[258,36,144,576],[258,68,144,544],[258,68,528,160],[514,68,144,288],[514,68,272,160]]
theorem q3n51c9_eq : shortlistM 9 sc3 q3n51 = q3n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n51c5 : List (List Nat) := [[10,144,288,576],[10,272,160,576],[66,40,144,768],[66,40,272,640],[130,40,272,576],[258,40,144,576]]
theorem q3n51c5_eq : shortlistM 5 sc3 q3n51 = q3n51c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n51_ok : split4 9 5 sc3 q3n51=true := by
  unfold split4; rw [q3n51c5_eq,q3n51c9_eq]; decide +kernel
def q3n52 : List Nat := [516,72,144,288]
def q3n52c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576],[66,20,160,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[130,36,272,576],[130,68,48,768],[130,68,272,544]]
theorem q3n52c9_eq : shortlistM 9 sc3 q3n52 = q3n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n52c5 : List (List Nat) := [[66,40,272,640],[130,40,272,576]]
theorem q3n52c5_eq : shortlistM 5 sc3 q3n52 = q3n52c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n52_ok : split4 9 5 sc3 q3n52=true := by
  unfold split4; rw [q3n52c5_eq,q3n52c9_eq]; decide +kernel
def q3n53 : List Nat := [516,72,272,160]
def q3n53c9 : List (List Nat) := [[34,68,144,768],[258,68,48,640],[258,68,144,544]]
theorem q3n53c9_eq : shortlistM 9 sc3 q3n53 = q3n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n53c5 : List (List Nat) := []
theorem q3n53c5_eq : shortlistM 5 sc3 q3n53 = q3n53c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n53_ok : split4 9 5 sc3 q3n53=true := by
  unfold split4; rw [q3n53c5_eq,q3n53c9_eq]; decide +kernel
def q3n54 : List Nat := [516,136,48,320]
def q3n54c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576],[66,20,288,640],[66,36,272,640],[66,132,272,544],[130,20,288,576],[130,36,272,576],[130,68,272,544],[258,36,80,640],[258,132,80,544]]
theorem q3n54c9_eq : shortlistM 9 sc3 q3n54 = q3n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n54c5 : List (List Nat) := [[10,80,288,640],[34,72,272,640],[66,40,272,640],[130,40,272,576],[130,72,272,544],[258,40,80,640]]
theorem q3n54c5_eq : shortlistM 5 sc3 q3n54 = q3n54c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n54_ok : split4 9 5 sc3 q3n54=true := by
  unfold split4; rw [q3n54c5_eq,q3n54c9_eq]; decide +kernel
def q3n55 : List Nat := [516,136,80,288]
def q3n55c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640],[34,132,272,576],[66,36,272,640],[66,132,272,544],[130,20,544,320],[130,36,272,576],[130,68,272,544],[258,68,48,640],[258,132,48,576]]
theorem q3n55c9_eq : shortlistM 9 sc3 q3n55 = q3n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n55c5 : List (List Nat) := [[10,48,320,640],[34,72,272,640],[66,40,272,640],[130,40,272,576],[130,72,272,544],[258,72,48,640]]
theorem q3n55c5_eq : shortlistM 5 sc3 q3n55 = q3n55c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n55_ok : split4 9 5 sc3 q3n55=true := by
  unfold split4; rw [q3n55c5_eq,q3n55c9_eq]; decide +kernel
def q3n56 : List Nat := [516,264,48,192]
def q3n56c9 : List (List Nat) := [[66,20,160,768],[66,36,144,768],[130,36,80,768],[258,20,160,576],[258,36,144,576],[258,68,528,160]]
theorem q3n56c9_eq : shortlistM 9 sc3 q3n56 = q3n56c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n56c5 : List (List Nat) := [[10,80,160,768],[66,40,144,768],[130,40,80,768],[258,40,144,576],[258,72,528,160]]
theorem q3n56c5_eq : shortlistM 5 sc3 q3n56 = q3n56c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n56_ok : split4 9 5 sc3 q3n56=true := by
  unfold split4; rw [q3n56c5_eq,q3n56c9_eq]; decide +kernel
def q3n57 : List Nat := [516,264,80,160]
def q3n57c9 : List (List Nat) := [[34,20,192,768],[34,68,144,768],[130,68,48,768],[258,20,544,192],[258,36,528,192],[258,68,144,544]]
theorem q3n57c9_eq : shortlistM 9 sc3 q3n57 = q3n57c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n57c5 : List (List Nat) := [[10,48,192,768],[34,72,144,768],[130,72,48,768],[258,40,528,192],[258,72,144,544]]
theorem q3n57c5_eq : shortlistM 5 sc3 q3n57 = q3n57c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n57_ok : split4 9 5 sc3 q3n57=true := by
  unfold split4; rw [q3n57c5_eq,q3n57c9_eq]; decide +kernel
theorem q3neighbors : (okMatch 4 (domain 3)).filter (looseApart sc3) = [q3n0,q3n1,q3n2,q3n3,q3n4,q3n5,q3n6,q3n7,q3n8,q3n9,q3n10,q3n11,q3n12,q3n13,q3n14,q3n15,q3n16,q3n17,q3n18,q3n19,q3n20,q3n21,q3n22,q3n23,q3n24,q3n25,q3n26,q3n27,q3n28,q3n29,q3n30,q3n31,q3n32,q3n33,q3n34,q3n35,q3n36,q3n37,q3n38,q3n39,q3n40,q3n41,q3n42,q3n43,q3n44,q3n45,q3n46,q3n47,q3n48,q3n49,q3n50,q3n51,q3n52,q3n53,q3n54,q3n55,q3n56,q3n57] := by rw [opts3_eq]; decide +kernel
theorem q3ok : checkFirst4 9 3 5 sc3=true := by
  unfold checkFirst4; rw [q3neighbors]; simp only [List.all_cons,List.all_nil,q3n0_ok,q3n1_ok,q3n2_ok,q3n3_ok,q3n4_ok,q3n5_ok,q3n6_ok,q3n7_ok,q3n8_ok,q3n9_ok,q3n10_ok,q3n11_ok,q3n12_ok,q3n13_ok,q3n14_ok,q3n15_ok,q3n16_ok,q3n17_ok,q3n18_ok,q3n19_ok,q3n20_ok,q3n21_ok,q3n22_ok,q3n23_ok,q3n24_ok,q3n25_ok,q3n26_ok,q3n27_ok,q3n28_ok,q3n29_ok,q3n30_ok,q3n31_ok,q3n32_ok,q3n33_ok,q3n34_ok,q3n35_ok,q3n36_ok,q3n37_ok,q3n38_ok,q3n39_ok,q3n40_ok,q3n41_ok,q3n42_ok,q3n43_ok,q3n44_ok,q3n45_ok,q3n46_ok,q3n47_ok,q3n48_ok,q3n49_ok,q3n50_ok,q3n51_ok,q3n52_ok,q3n53_ok,q3n54_ok,q3n55_ok,q3n56_ok,q3n57_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
