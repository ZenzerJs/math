import Four4444C3X5X9X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc4 : List Nat := [129,258,12,528]
def q4ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,260,80,640],[34,260,144,576],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,260,48,640],[66,260,144,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q4ac9_eq : (opts9.filter (looseApart sc4)) = q4ac9 := by decide +kernel
def q4ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,136,80,768],[34,136,272,576],[34,264,80,640],[34,264,144,576],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,136,48,768],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,272,576],[130,72,48,768],[130,72,272,544],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q4ac5_eq : (opts5.filter (looseApart sc4)) = q4ac5 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [20,40,192,768]
def q4n0c9 : List (List Nat) := [[34,132,272,576],[514,68,272,160],[514,260,80,160]]
theorem q4n0c9_eq : shortlistM 9 sc4 q4n0 = q4n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n0c5 : List (List Nat) := [[10,272,160,576],[514,72,272,160]]
theorem q4n0c5_eq : shortlistM 5 sc4 q4n0 = q4n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n0_ok : split4 9 5 sc4 q4n0=true := by
  unfold split4; rw [q4n0c5_eq,q4n0c9_eq]; decide +kernel
def q4n1 : List Nat := [20,40,320,640]
def q4n1c9 : List (List Nat) := [[34,132,80,768],[34,260,144,576],[66,132,48,768],[66,260,144,544],[66,516,144,288],[130,260,48,576],[130,260,80,544],[130,516,80,288],[514,132,80,288]]
theorem q4n1c9_eq : shortlistM 9 sc4 q4n1 = q4n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n1c5 : List (List Nat) := [[10,144,288,576],[34,72,144,768],[34,264,144,576],[66,264,144,544],[130,72,48,768],[130,264,48,576],[130,264,80,544],[514,72,144,288]]
theorem q4n1c5_eq : shortlistM 5 sc4 q4n1 = q4n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n1_ok : split4 9 5 sc4 q4n1=true := by
  unfold split4; rw [q4n1c5_eq,q4n1c9_eq]; decide +kernel
def q4n2 : List Nat := [20,40,576,384]
def q4n2c9 : List (List Nat) := [[34,68,144,768],[66,260,144,544],[66,516,144,288],[130,68,48,768],[130,68,272,544],[130,260,80,544],[130,516,80,288]]
theorem q4n2c9_eq : shortlistM 9 sc4 q4n2 = q4n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n2c5 : List (List Nat) := [[66,264,144,544],[130,264,80,544]]
theorem q4n2c5_eq : shortlistM 5 sc4 q4n2 = q4n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n2_ok : split4 9 5 sc4 q4n2=true := by
  unfold split4; rw [q4n2c5_eq,q4n2c9_eq]; decide +kernel
def q4n3 : List Nat := [20,72,160,768]
def q4n3c9 : List (List Nat) := [[66,132,272,544],[514,36,272,192],[514,260,48,192]]
theorem q4n3c9_eq : shortlistM 9 sc4 q4n3 = q4n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n3c5 : List (List Nat) := [[10,272,544,192],[514,40,272,192]]
theorem q4n3c5_eq : shortlistM 5 sc4 q4n3 = q4n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n3_ok : split4 9 5 sc4 q4n3=true := by
  unfold split4; rw [q4n3c5_eq,q4n3c9_eq]; decide +kernel
def q4n4 : List Nat := [20,72,288,640]
def q4n4c9 : List (List Nat) := [[34,132,80,768],[34,260,144,576],[34,516,144,320],[66,132,48,768],[66,260,144,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[514,132,48,320]]
theorem q4n4c9_eq : shortlistM 9 sc4 q4n4 = q4n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n4c5 : List (List Nat) := [[10,144,544,320],[34,264,144,576],[66,40,144,768],[66,264,144,544],[130,40,80,768],[130,264,48,576],[130,264,80,544],[514,40,144,320]]
theorem q4n4c5_eq : shortlistM 5 sc4 q4n4 = q4n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n4_ok : split4 9 5 sc4 q4n4=true := by
  unfold split4; rw [q4n4c5_eq,q4n4c9_eq]; decide +kernel
def q4n5 : List Nat := [20,72,544,384]
def q4n5c9 : List (List Nat) := [[34,260,144,576],[34,516,144,320],[66,36,144,768],[130,36,80,768],[130,36,272,576],[130,260,48,576],[130,516,48,320]]
theorem q4n5c9_eq : shortlistM 9 sc4 q4n5 = q4n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n5c5 : List (List Nat) := [[34,264,144,576],[130,264,48,576]]
theorem q4n5c5_eq : shortlistM 5 sc4 q4n5 = q4n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n5_ok : split4 9 5 sc4 q4n5=true := by
  unfold split4; rw [q4n5c5_eq,q4n5c9_eq]; decide +kernel
def q4n6 : List Nat := [20,136,288,576]
def q4n6c9 : List (List Nat) := [[18,68,544,384],[34,68,144,768],[130,68,48,768],[130,68,272,544],[514,68,48,384]]
theorem q4n6c9_eq : shortlistM 9 sc4 q4n6 = q4n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n6c5 : List (List Nat) := [[10,80,544,384],[66,40,144,768],[66,264,144,544],[130,40,80,768],[130,264,80,544],[514,40,80,384]]
theorem q4n6c5_eq : shortlistM 5 sc4 q4n6 = q4n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n6_ok : split4 9 5 sc4 q4n6=true := by
  unfold split4; rw [q4n6c5_eq,q4n6c9_eq]; decide +kernel
def q4n7 : List Nat := [20,136,544,320]
def q4n7c9 : List (List Nat) := [[18,36,576,384],[66,36,144,768],[130,36,80,768],[130,36,272,576],[514,36,80,384]]
theorem q4n7c9_eq : shortlistM 9 sc4 q4n7 = q4n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n7c5 : List (List Nat) := [[10,48,576,384],[34,72,144,768],[34,264,144,576],[130,72,48,768],[130,264,48,576],[514,72,48,384]]
theorem q4n7c5_eq : shortlistM 5 sc4 q4n7 = q4n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n7_ok : split4 9 5 sc4 q4n7=true := by
  unfold split4; rw [q4n7c5_eq,q4n7c9_eq]; decide +kernel
def q4n8 : List Nat := [20,264,160,576]
def q4n8c9 : List (List Nat) := [[66,260,144,544]]
theorem q4n8c9_eq : shortlistM 9 sc4 q4n8 = q4n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n8c5 : List (List Nat) := [[10,80,544,384],[66,40,144,768],[514,40,80,384]]
theorem q4n8c5_eq : shortlistM 5 sc4 q4n8 = q4n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n8_ok : split4 9 5 sc4 q4n8=true := by
  unfold split4; rw [q4n8c5_eq,q4n8c9_eq]; decide +kernel
def q4n9 : List Nat := [20,264,544,192]
def q4n9c9 : List (List Nat) := [[34,260,144,576]]
theorem q4n9c9_eq : shortlistM 9 sc4 q4n9 = q4n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n9c5 : List (List Nat) := [[10,48,576,384],[34,72,144,768],[514,72,48,384]]
theorem q4n9c5_eq : shortlistM 5 sc4 q4n9 = q4n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n9_ok : split4 9 5 sc4 q4n9=true := by
  unfold split4; rw [q4n9c5_eq,q4n9c9_eq]; decide +kernel
def q4n10 : List Nat := [20,520,160,320]
def q4n10c9 : List (List Nat) := [[18,36,192,768],[18,260,544,192],[130,36,80,768],[130,260,80,544],[514,36,80,384],[514,36,272,192],[514,260,48,192]]
theorem q4n10c9_eq : shortlistM 9 sc4 q4n10 = q4n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n10c5 : List (List Nat) := [[10,48,192,768],[10,80,544,384],[10,272,544,192]]
theorem q4n10c5_eq : shortlistM 5 sc4 q4n10 = q4n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n10_ok : split4 9 5 sc4 q4n10=true := by
  unfold split4; rw [q4n10c5_eq,q4n10c9_eq]; decide +kernel
def q4n11 : List Nat := [20,520,288,192]
def q4n11c9 : List (List Nat) := [[18,68,160,768],[18,260,160,576],[130,68,48,768],[130,260,48,576],[514,68,48,384],[514,68,272,160],[514,260,80,160]]
theorem q4n11c9_eq : shortlistM 9 sc4 q4n11 = q4n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n11c5 : List (List Nat) := [[10,48,576,384],[10,80,160,768],[10,272,160,576]]
theorem q4n11c5_eq : shortlistM 5 sc4 q4n11 = q4n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n11_ok : split4 9 5 sc4 q4n11=true := by
  unfold split4; rw [q4n11c5_eq,q4n11c9_eq]; decide +kernel
def q4n12 : List Nat := [36,72,144,768]
def q4n12c9 : List (List Nat) := [[66,132,272,544]]
theorem q4n12c9_eq : shortlistM 9 sc4 q4n12 = q4n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n12c5 : List (List Nat) := [[66,136,272,544]]
theorem q4n12c5_eq : shortlistM 5 sc4 q4n12 = q4n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n12_ok : split4 9 5 sc4 q4n12=true := by
  unfold split4; rw [q4n12c5_eq,q4n12c9_eq]; decide +kernel
def q4n13 : List Nat := [36,72,272,640]
def q4n13c9 : List (List Nat) := [[34,132,80,768],[34,516,144,320],[66,132,48,768],[66,260,144,544]]
theorem q4n13c9_eq : shortlistM 9 sc4 q4n13 = q4n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n13c5 : List (List Nat) := [[10,144,544,320],[34,136,80,768],[34,520,144,320],[66,40,144,768],[66,136,48,768],[66,264,144,544]]
theorem q4n13c5_eq : shortlistM 5 sc4 q4n13 = q4n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n13_ok : split4 9 5 sc4 q4n13=true := by
  unfold split4; rw [q4n13c5_eq,q4n13c9_eq]; decide +kernel
def q4n14 : List Nat := [36,136,80,768]
def q4n14c9 : List (List Nat) := [[66,132,272,544],[514,68,48,384],[514,68,272,160]]
theorem q4n14c9_eq : shortlistM 9 sc4 q4n14 = q4n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n14c5 : List (List Nat) := [[66,520,48,384],[66,520,272,160],[514,72,48,384],[514,72,272,160]]
theorem q4n14c5_eq : shortlistM 5 sc4 q4n14 = q4n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n14_ok : split4 9 5 sc4 q4n14=true := by
  unfold split4; rw [q4n14c5_eq,q4n14c9_eq]; decide +kernel
def q4n15 : List Nat := [36,136,272,576]
def q4n15c9 : List (List Nat) := [[18,68,544,384],[34,68,144,768]]
theorem q4n15c9_eq : shortlistM 9 sc4 q4n15 = q4n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n15c5 : List (List Nat) := [[10,80,544,384],[18,72,544,384],[34,72,144,768],[34,520,80,384],[66,40,144,768],[66,264,144,544],[66,520,48,384]]
theorem q4n15c5_eq : shortlistM 5 sc4 q4n15 = q4n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n15_ok : split4 9 5 sc4 q4n15=true := by
  unfold split4; rw [q4n15c5_eq,q4n15c9_eq]; decide +kernel
def q4n16 : List Nat := [36,264,80,640]
def q4n16c9 : List (List Nat) := [[34,516,144,320],[66,260,144,544],[66,516,48,384],[66,516,144,288]]
theorem q4n16c9_eq : shortlistM 9 sc4 q4n16 = q4n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n16c5 : List (List Nat) := [[10,144,544,320],[34,72,144,768],[34,520,144,320],[66,40,144,768],[66,136,48,768],[66,520,48,384],[66,520,144,288],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320]]
theorem q4n16c5_eq : shortlistM 5 sc4 q4n16 = q4n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n16_ok : split4 9 5 sc4 q4n16=true := by
  unfold split4; rw [q4n16c5_eq,q4n16c9_eq]; decide +kernel
def q4n17 : List Nat := [36,264,144,576]
def q4n17c9 : List (List Nat) := [[18,68,544,384],[66,20,544,384]]
theorem q4n17c9_eq : shortlistM 9 sc4 q4n17 = q4n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n17c5 : List (List Nat) := [[10,80,544,384],[18,72,544,384],[18,136,544,320],[66,136,272,544]]
theorem q4n17c5_eq : shortlistM 5 sc4 q4n17 = q4n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n17_ok : split4 9 5 sc4 q4n17=true := by
  unfold split4; rw [q4n17c5_eq,q4n17c9_eq]; decide +kernel
def q4n18 : List Nat := [36,520,80,384]
def q4n18c9 : List (List Nat) := [[66,516,272,160],[130,68,48,768],[130,68,272,544],[130,516,48,320]]
theorem q4n18c9_eq : shortlistM 9 sc4 q4n18 = q4n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n18c5 : List (List Nat) := [[66,136,48,768],[66,136,272,544]]
theorem q4n18c5_eq : shortlistM 5 sc4 q4n18 = q4n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n18_ok : split4 9 5 sc4 q4n18=true := by
  unfold split4; rw [q4n18c5_eq,q4n18c9_eq]; decide +kernel
def q4n19 : List Nat := [36,520,144,320]
def q4n19c9 : List (List Nat) := [[18,68,544,384],[130,68,272,544],[130,260,80,544]]
theorem q4n19c9_eq : shortlistM 9 sc4 q4n19 = q4n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n19c5 : List (List Nat) := [[10,80,544,384],[18,72,544,384],[130,72,272,544],[130,264,80,544]]
theorem q4n19c5_eq : shortlistM 5 sc4 q4n19 = q4n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n19_ok : split4 9 5 sc4 q4n19=true := by
  unfold split4; rw [q4n19c5_eq,q4n19c9_eq]; decide +kernel
def q4n20 : List Nat := [36,520,272,192]
def q4n20c9 : List (List Nat) := [[18,68,160,768]]
theorem q4n20c9_eq : shortlistM 9 sc4 q4n20 = q4n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n20c5 : List (List Nat) := [[10,80,160,768],[18,72,160,768],[34,136,80,768],[66,136,48,768]]
theorem q4n20c5_eq : shortlistM 5 sc4 q4n20 = q4n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n20_ok : split4 9 5 sc4 q4n20=true := by
  unfold split4; rw [q4n20c5_eq,q4n20c9_eq]; decide +kernel
def q4n21 : List Nat := [68,40,144,768]
def q4n21c9 : List (List Nat) := [[34,132,272,576]]
theorem q4n21c9_eq : shortlistM 9 sc4 q4n21 = q4n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n21c5 : List (List Nat) := [[34,136,272,576]]
theorem q4n21c5_eq : shortlistM 5 sc4 q4n21 = q4n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n21_ok : split4 9 5 sc4 q4n21=true := by
  unfold split4; rw [q4n21c5_eq,q4n21c9_eq]; decide +kernel
def q4n22 : List Nat := [68,40,272,640]
def q4n22c9 : List (List Nat) := [[34,132,80,768],[34,260,144,576],[66,132,48,768],[66,516,144,288]]
theorem q4n22c9_eq : shortlistM 9 sc4 q4n22 = q4n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n22c5 : List (List Nat) := [[10,144,288,576],[34,72,144,768],[34,136,80,768],[34,264,144,576],[66,136,48,768],[66,520,144,288]]
theorem q4n22c5_eq : shortlistM 5 sc4 q4n22 = q4n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n22_ok : split4 9 5 sc4 q4n22=true := by
  unfold split4; rw [q4n22c5_eq,q4n22c9_eq]; decide +kernel
def q4n23 : List Nat := [68,136,48,768]
def q4n23c9 : List (List Nat) := [[34,132,272,576],[514,36,80,384],[514,36,272,192]]
theorem q4n23c9_eq : shortlistM 9 sc4 q4n23 = q4n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n23c5 : List (List Nat) := [[34,520,80,384],[34,520,272,192],[514,40,80,384],[514,40,272,192]]
theorem q4n23c5_eq : shortlistM 5 sc4 q4n23 = q4n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n23_ok : split4 9 5 sc4 q4n23=true := by
  unfold split4; rw [q4n23c5_eq,q4n23c9_eq]; decide +kernel
def q4n24 : List Nat := [68,136,272,544]
def q4n24c9 : List (List Nat) := [[18,36,576,384],[66,36,144,768]]
theorem q4n24c9_eq : shortlistM 9 sc4 q4n24 = q4n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n24c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[34,72,144,768],[34,264,144,576],[34,520,80,384],[66,40,144,768],[66,520,48,384]]
theorem q4n24c5_eq : shortlistM 5 sc4 q4n24 = q4n24c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n24_ok : split4 9 5 sc4 q4n24=true := by
  unfold split4; rw [q4n24c5_eq,q4n24c9_eq]; decide +kernel
def q4n25 : List Nat := [68,264,48,640]
def q4n25c9 : List (List Nat) := [[34,260,144,576],[34,516,80,384],[34,516,144,320],[66,516,144,288]]
theorem q4n25c9_eq : shortlistM 9 sc4 q4n25 = q4n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n25c5 : List (List Nat) := [[10,144,288,576],[34,72,144,768],[34,136,80,768],[34,520,80,384],[34,520,144,320],[66,40,144,768],[66,520,144,288],[514,40,80,384],[514,40,144,320],[514,72,144,288],[514,136,80,288]]
theorem q4n25c5_eq : shortlistM 5 sc4 q4n25 = q4n25c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n25_ok : split4 9 5 sc4 q4n25=true := by
  unfold split4; rw [q4n25c5_eq,q4n25c9_eq]; decide +kernel
def q4n26 : List Nat := [68,264,144,544]
def q4n26c9 : List (List Nat) := [[18,36,576,384],[34,20,576,384]]
theorem q4n26c9_eq : shortlistM 9 sc4 q4n26 = q4n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n26c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[18,136,288,576],[34,136,272,576]]
theorem q4n26c5_eq : shortlistM 5 sc4 q4n26 = q4n26c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n26_ok : split4 9 5 sc4 q4n26=true := by
  unfold split4; rw [q4n26c5_eq,q4n26c9_eq]; decide +kernel
def q4n27 : List Nat := [68,520,48,384]
def q4n27c9 : List (List Nat) := [[34,516,272,192],[130,36,80,768],[130,36,272,576],[130,516,80,288]]
theorem q4n27c9_eq : shortlistM 9 sc4 q4n27 = q4n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n27c5 : List (List Nat) := [[34,136,80,768],[34,136,272,576]]
theorem q4n27c5_eq : shortlistM 5 sc4 q4n27 = q4n27c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n27_ok : split4 9 5 sc4 q4n27=true := by
  unfold split4; rw [q4n27c5_eq,q4n27c9_eq]; decide +kernel
def q4n28 : List Nat := [68,520,144,288]
def q4n28c9 : List (List Nat) := [[18,36,576,384],[130,36,272,576],[130,260,48,576]]
theorem q4n28c9_eq : shortlistM 9 sc4 q4n28 = q4n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n28c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[130,40,272,576],[130,264,48,576]]
theorem q4n28c5_eq : shortlistM 5 sc4 q4n28 = q4n28c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n28_ok : split4 9 5 sc4 q4n28=true := by
  unfold split4; rw [q4n28c5_eq,q4n28c9_eq]; decide +kernel
def q4n29 : List Nat := [68,520,272,160]
def q4n29c9 : List (List Nat) := [[18,36,192,768]]
theorem q4n29c9_eq : shortlistM 9 sc4 q4n29 = q4n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n29c5 : List (List Nat) := [[10,48,192,768],[18,40,192,768],[34,136,80,768],[66,136,48,768]]
theorem q4n29c5_eq : shortlistM 5 sc4 q4n29 = q4n29c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n29_ok : split4 9 5 sc4 q4n29=true := by
  unfold split4; rw [q4n29c5_eq,q4n29c9_eq]; decide +kernel
def q4n30 : List Nat := [132,40,80,768]
def q4n30c9 : List (List Nat) := [[34,68,272,640],[66,20,288,640],[66,36,272,640],[66,260,48,640],[66,516,272,160],[514,68,272,160]]
theorem q4n30c9_eq : shortlistM 9 sc4 q4n30 = q4n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n30c5 : List (List Nat) := [[34,72,272,640],[514,72,272,160]]
theorem q4n30c5_eq : shortlistM 5 sc4 q4n30 = q4n30c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n30_ok : split4 9 5 sc4 q4n30=true := by
  unfold split4; rw [q4n30c5_eq,q4n30c9_eq]; decide +kernel
def q4n31 : List Nat := [132,40,272,576]
def q4n31c9 : List (List Nat) := [[34,68,144,768],[66,516,144,288]]
theorem q4n31c9_eq : shortlistM 9 sc4 q4n31 = q4n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n31c5 : List (List Nat) := [[34,72,144,768],[34,136,80,768],[66,136,48,768]]
theorem q4n31c5_eq : shortlistM 5 sc4 q4n31 = q4n31c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n31_ok : split4 9 5 sc4 q4n31=true := by
  unfold split4; rw [q4n31c5_eq,q4n31c9_eq]; decide +kernel
def q4n32 : List Nat := [132,72,48,768]
def q4n32c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640],[34,260,80,640],[34,516,272,192],[66,36,272,640],[514,36,272,192]]
theorem q4n32c9_eq : shortlistM 9 sc4 q4n32 = q4n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n32c5 : List (List Nat) := [[66,40,272,640],[514,40,272,192]]
theorem q4n32c5_eq : shortlistM 5 sc4 q4n32 = q4n32c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n32_ok : split4 9 5 sc4 q4n32=true := by
  unfold split4; rw [q4n32c5_eq,q4n32c9_eq]; decide +kernel
def q4n33 : List Nat := [132,72,272,544]
def q4n33c9 : List (List Nat) := [[34,516,144,320],[66,36,144,768]]
theorem q4n33c9_eq : shortlistM 9 sc4 q4n33 = q4n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n33c5 : List (List Nat) := [[34,136,80,768],[66,40,144,768],[66,136,48,768]]
theorem q4n33c5_eq : shortlistM 5 sc4 q4n33 = q4n33c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n33_ok : split4 9 5 sc4 q4n33=true := by
  unfold split4; rw [q4n33c5_eq,q4n33c9_eq]; decide +kernel
def q4n34 : List Nat := [132,264,48,576]
def q4n34c9 : List (List Nat) := [[18,68,288,640],[34,20,320,640],[34,68,144,768],[34,68,272,640],[34,260,80,640],[34,516,80,384],[34,516,144,320],[66,20,288,640],[66,516,144,288],[514,68,144,288]]
theorem q4n34c9_eq : shortlistM 9 sc4 q4n34 = q4n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n34c5 : List (List Nat) := [[18,40,320,640],[18,72,288,640],[34,72,144,768],[34,72,272,640],[34,136,80,768],[66,40,144,768],[66,40,272,640],[514,40,80,384],[514,40,144,320],[514,72,144,288],[514,136,80,288]]
theorem q4n34c5_eq : shortlistM 5 sc4 q4n34 = q4n34c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n34_ok : split4 9 5 sc4 q4n34=true := by
  unfold split4; rw [q4n34c5_eq,q4n34c9_eq]; decide +kernel
def q4n35 : List Nat := [132,264,80,544]
def q4n35c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[34,516,144,320],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,260,48,640],[66,516,48,384],[66,516,144,288],[514,36,144,320]]
theorem q4n35c9_eq : shortlistM 9 sc4 q4n35 = q4n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n35c5 : List (List Nat) := [[18,40,320,640],[18,72,288,640],[34,72,144,768],[34,72,272,640],[66,40,144,768],[66,40,272,640],[66,136,48,768],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320]]
theorem q4n35c5_eq : shortlistM 5 sc4 q4n35 = q4n35c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n35_ok : split4 9 5 sc4 q4n35=true := by
  unfold split4; rw [q4n35c5_eq,q4n35c9_eq]; decide +kernel
def q4n36 : List Nat := [132,520,48,320]
def q4n36c9 : List (List Nat) := [[18,36,192,768],[18,68,288,640],[18,516,288,192],[34,68,272,640],[34,260,80,640],[34,516,80,384],[34,516,272,192],[66,36,272,640],[130,36,80,768],[130,516,80,288],[514,36,80,384],[514,36,272,192]]
theorem q4n36c9_eq : shortlistM 9 sc4 q4n36 = q4n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n36c5 : List (List Nat) := [[18,72,288,640],[34,72,272,640]]
theorem q4n36c5_eq : shortlistM 5 sc4 q4n36 = q4n36c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n36_ok : split4 9 5 sc4 q4n36=true := by
  unfold split4; rw [q4n36c5_eq,q4n36c9_eq]; decide +kernel
def q4n37 : List Nat := [132,520,80,288]
def q4n37c9 : List (List Nat) := [[18,36,320,640],[18,68,160,768],[18,516,160,320],[34,68,272,640],[66,36,272,640],[66,260,48,640],[66,516,48,384],[66,516,272,160],[130,68,48,768],[130,516,48,320],[514,68,48,384],[514,68,272,160]]
theorem q4n37c9_eq : shortlistM 9 sc4 q4n37 = q4n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n37c5 : List (List Nat) := [[18,40,320,640],[66,40,272,640]]
theorem q4n37c5_eq : shortlistM 5 sc4 q4n37 = q4n37c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n37_ok : split4 9 5 sc4 q4n37=true := by
  unfold split4; rw [q4n37c5_eq,q4n37c9_eq]; decide +kernel
def q4n38 : List Nat := [260,40,80,640]
def q4n38c9 : List (List Nat) := [[66,132,48,768],[66,516,144,288]]
theorem q4n38c9_eq : shortlistM 9 sc4 q4n38 = q4n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n38c5 : List (List Nat) := [[34,72,144,768],[34,264,144,576],[66,264,144,544],[66,520,144,288],[514,72,144,288]]
theorem q4n38c5_eq : shortlistM 5 sc4 q4n38 = q4n38c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n38_ok : split4 9 5 sc4 q4n38=true := by
  unfold split4; rw [q4n38c5_eq,q4n38c9_eq]; decide +kernel
def q4n39 : List Nat := [260,40,144,576]
def q4n39c9 : List (List Nat) := [[18,68,288,640],[34,68,272,640],[66,20,288,640]]
theorem q4n39c9_eq : shortlistM 9 sc4 q4n39 = q4n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n39c5 : List (List Nat) := [[18,72,288,640],[34,72,272,640],[34,264,80,640],[66,264,48,640]]
theorem q4n39c5_eq : shortlistM 5 sc4 q4n39 = q4n39c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n39_ok : split4 9 5 sc4 q4n39=true := by
  unfold split4; rw [q4n39c5_eq,q4n39c9_eq]; decide +kernel
def q4n40 : List Nat := [260,72,48,640]
def q4n40c9 : List (List Nat) := [[34,132,80,768],[34,516,144,320]]
theorem q4n40c9_eq : shortlistM 9 sc4 q4n40 = q4n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n40c5 : List (List Nat) := [[34,264,144,576],[34,520,144,320],[66,40,144,768],[66,264,144,544],[514,40,144,320]]
theorem q4n40c5_eq : shortlistM 5 sc4 q4n40 = q4n40c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n40_ok : split4 9 5 sc4 q4n40=true := by
  unfold split4; rw [q4n40c5_eq,q4n40c9_eq]; decide +kernel
def q4n41 : List Nat := [260,72,144,544]
def q4n41c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[66,36,272,640]]
theorem q4n41c9_eq : shortlistM 9 sc4 q4n41 = q4n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n41c5 : List (List Nat) := [[18,40,320,640],[34,264,80,640],[66,40,272,640],[66,264,48,640]]
theorem q4n41c5_eq : shortlistM 5 sc4 q4n41 = q4n41c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n41_ok : split4 9 5 sc4 q4n41=true := by
  unfold split4; rw [q4n41c5_eq,q4n41c9_eq]; decide +kernel
def q4n42 : List Nat := [260,136,48,576]
def q4n42c9 : List (List Nat) := [[18,68,544,384],[34,68,144,768],[34,68,272,640]]
theorem q4n42c9_eq : shortlistM 9 sc4 q4n42 = q4n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n42c5 : List (List Nat) := [[18,40,192,768],[18,72,544,384],[18,264,544,192],[34,72,144,768],[34,72,272,640],[34,264,80,640],[34,520,80,384],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,264,144,544],[514,40,80,384],[514,40,272,192]]
theorem q4n42c5_eq : shortlistM 5 sc4 q4n42 = q4n42c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n42_ok : split4 9 5 sc4 q4n42=true := by
  unfold split4; rw [q4n42c5_eq,q4n42c9_eq]; decide +kernel
def q4n43 : List Nat := [260,136,80,544]
def q4n43c9 : List (List Nat) := [[18,36,576,384],[66,36,144,768],[66,36,272,640]]
theorem q4n43c9_eq : shortlistM 9 sc4 q4n43 = q4n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n43c5 : List (List Nat) := [[18,40,576,384],[18,72,160,768],[18,264,160,576],[34,72,144,768],[34,72,272,640],[34,264,144,576],[66,40,144,768],[66,40,272,640],[66,264,48,640],[66,520,48,384],[66,520,272,160],[514,72,48,384],[514,72,272,160]]
theorem q4n43c5_eq : shortlistM 5 sc4 q4n43 = q4n43c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n43_ok : split4 9 5 sc4 q4n43=true := by
  unfold split4; rw [q4n43c5_eq,q4n43c9_eq]; decide +kernel
def q4n44 : List Nat := [260,520,48,192]
def q4n44c9 : List (List Nat) := [[18,68,160,768],[34,68,272,640],[514,68,272,160]]
theorem q4n44c9_eq : shortlistM 9 sc4 q4n44 = q4n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n44c5 : List (List Nat) := [[18,72,160,768],[34,72,272,640],[514,72,272,160]]
theorem q4n44c5_eq : shortlistM 5 sc4 q4n44 = q4n44c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n44_ok : split4 9 5 sc4 q4n44=true := by
  unfold split4; rw [q4n44c5_eq,q4n44c9_eq]; decide +kernel
def q4n45 : List Nat := [260,520,80,160]
def q4n45c9 : List (List Nat) := [[18,36,192,768],[66,36,272,640],[514,36,272,192]]
theorem q4n45c9_eq : shortlistM 9 sc4 q4n45 = q4n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n45c5 : List (List Nat) := [[18,40,192,768],[66,40,272,640],[514,40,272,192]]
theorem q4n45c5_eq : shortlistM 5 sc4 q4n45 = q4n45c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n45_ok : split4 9 5 sc4 q4n45=true := by
  unfold split4; rw [q4n45c5_eq,q4n45c9_eq]; decide +kernel
def q4n46 : List Nat := [516,40,80,384]
def q4n46c9 : List (List Nat) := [[34,68,272,640],[34,132,272,576],[66,20,288,640],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,260,48,640],[130,20,288,576],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576]]
theorem q4n46c9_eq : shortlistM 9 sc4 q4n46 = q4n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n46c5 : List (List Nat) := [[66,264,48,640],[130,264,48,576]]
theorem q4n46c5_eq : shortlistM 5 sc4 q4n46 = q4n46c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n46_ok : split4 9 5 sc4 q4n46=true := by
  unfold split4; rw [q4n46c5_eq,q4n46c9_eq]; decide +kernel
def q4n47 : List Nat := [516,40,144,320]
def q4n47c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[34,68,272,640],[34,132,272,576],[34,260,80,640],[66,20,288,640],[66,36,272,640],[66,132,272,544],[66,260,48,640],[130,20,288,576],[130,36,272,576],[130,68,272,544],[130,260,48,576],[130,260,80,544]]
theorem q4n47c9_eq : shortlistM 9 sc4 q4n47 = q4n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n47c5 : List (List Nat) := [[10,80,288,640],[18,72,288,640],[34,72,272,640],[34,264,80,640],[66,264,48,640],[130,72,272,544],[130,264,48,576],[130,264,80,544]]
theorem q4n47c5_eq : shortlistM 5 sc4 q4n47 = q4n47c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n47_ok : split4 9 5 sc4 q4n47=true := by
  unfold split4; rw [q4n47c5_eq,q4n47c9_eq]; decide +kernel
def q4n48 : List Nat := [516,40,272,192]
def q4n48c9 : List (List Nat) := [[34,132,80,768],[66,132,48,768]]
theorem q4n48c9_eq : shortlistM 9 sc4 q4n48 = q4n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n48c5 : List (List Nat) := []
theorem q4n48c5_eq : shortlistM 5 sc4 q4n48 = q4n48c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n48_ok : split4 9 5 sc4 q4n48=true := by
  unfold split4; rw [q4n48c5_eq,q4n48c9_eq]; decide +kernel
def q4n49 : List Nat := [516,72,48,384]
def q4n49c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,260,80,640],[66,36,272,640],[66,132,272,544],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,272,544],[130,260,80,544]]
theorem q4n49c9_eq : shortlistM 9 sc4 q4n49 = q4n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n49c5 : List (List Nat) := [[34,264,80,640],[130,264,80,544]]
theorem q4n49c5_eq : shortlistM 5 sc4 q4n49 = q4n49c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n49_ok : split4 9 5 sc4 q4n49=true := by
  unfold split4; rw [q4n49c5_eq,q4n49c9_eq]; decide +kernel
def q4n50 : List Nat := [516,72,144,288]
def q4n50c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,20,320,640],[34,68,272,640],[34,132,272,576],[34,260,80,640],[66,36,272,640],[66,132,272,544],[66,260,48,640],[130,20,544,320],[130,36,272,576],[130,68,272,544],[130,260,48,576],[130,260,80,544]]
theorem q4n50c9_eq : shortlistM 9 sc4 q4n50 = q4n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n50c5 : List (List Nat) := [[10,48,320,640],[18,40,320,640],[34,264,80,640],[66,40,272,640],[66,264,48,640],[130,40,272,576],[130,264,48,576],[130,264,80,544]]
theorem q4n50c5_eq : shortlistM 5 sc4 q4n50 = q4n50c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n50_ok : split4 9 5 sc4 q4n50=true := by
  unfold split4; rw [q4n50c5_eq,q4n50c9_eq]; decide +kernel
def q4n51 : List Nat := [516,72,272,160]
def q4n51c9 : List (List Nat) := [[34,132,80,768],[66,132,48,768]]
theorem q4n51c9_eq : shortlistM 9 sc4 q4n51 = q4n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n51c5 : List (List Nat) := []
theorem q4n51c5_eq : shortlistM 5 sc4 q4n51 = q4n51c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n51_ok : split4 9 5 sc4 q4n51=true := by
  unfold split4; rw [q4n51c5_eq,q4n51c9_eq]; decide +kernel
def q4n52 : List Nat := [516,136,48,320]
def q4n52c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[34,68,272,640],[34,132,80,768],[34,132,272,576],[66,36,272,640],[66,132,272,544],[130,36,80,768],[130,36,272,576],[130,68,272,544],[514,36,80,384]]
theorem q4n52c9_eq : shortlistM 9 sc4 q4n52 = q4n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n52c5 : List (List Nat) := [[10,80,544,384],[18,72,544,384],[34,72,272,640],[34,264,80,640],[34,520,80,384],[130,72,272,544],[130,264,80,544]]
theorem q4n52c5_eq : shortlistM 5 sc4 q4n52 = q4n52c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n52_ok : split4 9 5 sc4 q4n52=true := by
  unfold split4; rw [q4n52c5_eq,q4n52c9_eq]; decide +kernel
def q4n53 : List Nat := [516,136,80,288]
def q4n53c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[34,68,272,640],[34,132,272,576],[66,36,272,640],[66,132,48,768],[66,132,272,544],[130,36,272,576],[130,68,48,768],[130,68,272,544],[514,68,48,384]]
theorem q4n53c9_eq : shortlistM 9 sc4 q4n53 = q4n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n53c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[66,40,272,640],[66,264,48,640],[66,520,48,384],[130,40,272,576],[130,264,48,576]]
theorem q4n53c5_eq : shortlistM 5 sc4 q4n53 = q4n53c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n53_ok : split4 9 5 sc4 q4n53=true := by
  unfold split4; rw [q4n53c5_eq,q4n53c9_eq]; decide +kernel
def q4n54 : List Nat := [516,264,48,192]
def q4n54c9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[34,68,272,640],[34,260,80,640]]
theorem q4n54c9_eq : shortlistM 9 sc4 q4n54 = q4n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n54c5 : List (List Nat) := [[34,72,272,640],[34,520,80,384]]
theorem q4n54c5_eq : shortlistM 5 sc4 q4n54 = q4n54c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n54_ok : split4 9 5 sc4 q4n54=true := by
  unfold split4; rw [q4n54c5_eq,q4n54c9_eq]; decide +kernel
def q4n55 : List Nat := [516,264,80,160]
def q4n55c9 : List (List Nat) := [[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,260,48,640]]
theorem q4n55c9_eq : shortlistM 9 sc4 q4n55 = q4n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n55c5 : List (List Nat) := [[66,40,272,640],[66,520,48,384]]
theorem q4n55c5_eq : shortlistM 5 sc4 q4n55 = q4n55c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n55_ok : split4 9 5 sc4 q4n55=true := by
  unfold split4; rw [q4n55c5_eq,q4n55c9_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 3)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20,q4n21,q4n22,q4n23,q4n24,q4n25,q4n26,q4n27,q4n28,q4n29,q4n30,q4n31,q4n32,q4n33,q4n34,q4n35,q4n36,q4n37,q4n38,q4n39,q4n40,q4n41,q4n42,q4n43,q4n44,q4n45,q4n46,q4n47,q4n48,q4n49,q4n50,q4n51,q4n52,q4n53,q4n54,q4n55] := by rw [opts3_eq]; decide +kernel
theorem q4ok : checkFirst4 9 3 5 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,q4n21_ok,q4n22_ok,q4n23_ok,q4n24_ok,q4n25_ok,q4n26_ok,q4n27_ok,q4n28_ok,q4n29_ok,q4n30_ok,q4n31_ok,q4n32_ok,q4n33_ok,q4n34_ok,q4n35_ok,q4n36_ok,q4n37_ok,q4n38_ok,q4n39_ok,q4n40_ok,q4n41_ok,q4n42_ok,q4n43_ok,q4n44_ok,q4n45_ok,q4n46_ok,q4n47_ok,q4n48_ok,q4n49_ok,q4n50_ok,q4n51_ok,q4n52_ok,q4n53_ok,q4n54_ok,q4n55_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X96
