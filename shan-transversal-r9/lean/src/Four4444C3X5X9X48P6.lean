import Four4444C3X5X9X48Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X48
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc6 : List Nat := [129,258,516,72]
def q6ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,260,80,544],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q6ac9_eq : (opts9.filter (looseApart sc6)) = q6ac9 := by decide +kernel
def q6ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,136,80,768],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,272,576],[130,40,528,320],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q6ac5_eq : (opts5.filter (looseApart sc6)) = q6ac5 := by decide +kernel
private theorem q6fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q6n0 : List Nat := [12,48,192,768]
def q6n0c9 : List (List Nat) := []
theorem q6n0c9_eq : shortlistM 9 sc6 q6n0 = q6n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n0c5 : List (List Nat) := [[130,40,272,576]]
theorem q6n0c5_eq : shortlistM 5 sc6 q6n0 = q6n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n0_ok : split4 9 5 sc6 q6n0=true := by
  unfold split4; rw [q6n0c5_eq,q6n0c9_eq]; decide +kernel
def q6n1 : List Nat := [12,48,320,640]
def q6n1c9 : List (List Nat) := [[18,260,544,192]]
theorem q6n1c9_eq : shortlistM 9 sc6 q6n1 = q6n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n1c5 : List (List Nat) := [[18,264,544,192]]
theorem q6n1c5_eq : shortlistM 5 sc6 q6n1 = q6n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n1_ok : split4 9 5 sc6 q6n1=true := by
  unfold split4; rw [q6n1c5_eq,q6n1c9_eq]; decide +kernel
def q6n2 : List Nat := [12,48,576,384]
def q6n2c9 : List (List Nat) := [[514,20,288,192]]
theorem q6n2c9_eq : shortlistM 9 sc6 q6n2 = q6n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n2c5 : List (List Nat) := [[130,520,80,288],[514,40,272,192],[514,136,80,288]]
theorem q6n2c5_eq : shortlistM 5 sc6 q6n2 = q6n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n2_ok : split4 9 5 sc6 q6n2=true := by
  unfold split4; rw [q6n2c5_eq,q6n2c9_eq]; decide +kernel
def q6n3 : List Nat := [12,80,160,768]
def q6n3c9 : List (List Nat) := [[18,260,544,192],[514,20,288,192]]
theorem q6n3c9_eq : shortlistM 9 sc6 q6n3 = q6n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n3c5 : List (List Nat) := [[18,264,544,192],[18,520,288,192]]
theorem q6n3c5_eq : shortlistM 5 sc6 q6n3 = q6n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n3_ok : split4 9 5 sc6 q6n3=true := by
  unfold split4; rw [q6n3c5_eq,q6n3c9_eq]; decide +kernel
def q6n4 : List Nat := [12,80,288,640]
def q6n4c9 : List (List Nat) := [[18,132,544,320],[18,260,160,576]]
theorem q6n4c9_eq : shortlistM 9 sc6 q6n4 = q6n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n4c5 : List (List Nat) := [[18,40,576,384],[18,136,544,320],[18,264,160,576],[18,520,160,320]]
theorem q6n4c5_eq : shortlistM 5 sc6 q6n4 = q6n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n4_ok : split4 9 5 sc6 q6n4=true := by
  unfold split4; rw [q6n4c5_eq,q6n4c9_eq]; decide +kernel
def q6n5 : List Nat := [12,80,544,384]
def q6n5c9 : List (List Nat) := [[130,20,288,576],[514,20,160,320]]
theorem q6n5c9_eq : shortlistM 9 sc6 q6n5 = q6n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n5c5 : List (List Nat) := []
theorem q6n5c5_eq : shortlistM 5 sc6 q6n5 = q6n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n5_ok : split4 9 5 sc6 q6n5=true := by
  unfold split4; rw [q6n5c5_eq,q6n5c9_eq]; decide +kernel
def q6n6 : List Nat := [12,144,288,576]
def q6n6c9 : List (List Nat) := [[514,68,48,384]]
theorem q6n6c9_eq : shortlistM 9 sc6 q6n6 = q6n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n6c5 : List (List Nat) := [[514,40,80,384],[514,136,48,320]]
theorem q6n6c5_eq : shortlistM 5 sc6 q6n6 = q6n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n6_ok : split4 9 5 sc6 q6n6=true := by
  unfold split4; rw [q6n6c5_eq,q6n6c9_eq]; decide +kernel
def q6n7 : List Nat := [12,144,544,320]
def q6n7c9 : List (List Nat) := []
theorem q6n7c9_eq : shortlistM 9 sc6 q6n7 = q6n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n7c5 : List (List Nat) := []
theorem q6n7c5_eq : shortlistM 5 sc6 q6n7 = q6n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n7_ok : split4 9 5 sc6 q6n7=true := by
  unfold split4; rw [q6n7c5_eq,q6n7c9_eq]; decide +kernel
def q6n8 : List Nat := [12,272,160,576]
def q6n8c9 : List (List Nat) := [[514,20,288,192],[514,260,48,192]]
theorem q6n8c9_eq : shortlistM 9 sc6 q6n8 = q6n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n8c5 : List (List Nat) := [[18,520,288,192],[34,520,80,384],[514,40,80,384],[514,264,48,192]]
theorem q6n8c5_eq : shortlistM 5 sc6 q6n8 = q6n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n8_ok : split4 9 5 sc6 q6n8=true := by
  unfold split4; rw [q6n8c5_eq,q6n8c9_eq]; decide +kernel
def q6n9 : List Nat := [12,272,544,192]
def q6n9c9 : List (List Nat) := []
theorem q6n9c9_eq : shortlistM 9 sc6 q6n9 = q6n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n9c5 : List (List Nat) := []
theorem q6n9c5_eq : shortlistM 5 sc6 q6n9 = q6n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n9_ok : split4 9 5 sc6 q6n9=true := by
  unfold split4; rw [q6n9c5_eq,q6n9c9_eq]; decide +kernel
def q6n10 : List Nat := [12,528,160,320]
def q6n10c9 : List (List Nat) := [[18,260,544,192],[514,260,48,192]]
theorem q6n10c9_eq : shortlistM 9 sc6 q6n10 = q6n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n10c5 : List (List Nat) := [[18,264,544,192],[514,264,48,192]]
theorem q6n10c5_eq : shortlistM 5 sc6 q6n10 = q6n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n10_ok : split4 9 5 sc6 q6n10=true := by
  unfold split4; rw [q6n10c5_eq,q6n10c9_eq]; decide +kernel
def q6n11 : List Nat := [12,528,288,192]
def q6n11c9 : List (List Nat) := []
theorem q6n11c9_eq : shortlistM 9 sc6 q6n11 = q6n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n11c5 : List (List Nat) := []
theorem q6n11c5_eq : shortlistM 5 sc6 q6n11 = q6n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n11_ok : split4 9 5 sc6 q6n11=true := by
  unfold split4; rw [q6n11c5_eq,q6n11c9_eq]; decide +kernel
def q6n12 : List Nat := [20,40,192,768]
def q6n12c9 : List (List Nat) := []
theorem q6n12c9_eq : shortlistM 9 sc6 q6n12 = q6n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n12c5 : List (List Nat) := []
theorem q6n12c5_eq : shortlistM 5 sc6 q6n12 = q6n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n12_ok : split4 9 5 sc6 q6n12=true := by
  unfold split4; rw [q6n12c5_eq,q6n12c9_eq]; decide +kernel
def q6n13 : List Nat := [20,40,320,640]
def q6n13c9 : List (List Nat) := [[18,260,544,192],[66,260,144,544]]
theorem q6n13c9_eq : shortlistM 9 sc6 q6n13 = q6n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n13c5 : List (List Nat) := [[10,80,544,384],[18,264,544,192],[66,264,144,544]]
theorem q6n13c5_eq : shortlistM 5 sc6 q6n13 = q6n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n13_ok : split4 9 5 sc6 q6n13=true := by
  unfold split4; rw [q6n13c5_eq,q6n13c9_eq]; decide +kernel
def q6n14 : List Nat := [20,40,576,384]
def q6n14c9 : List (List Nat) := [[514,68,144,288]]
theorem q6n14c9_eq : shortlistM 9 sc6 q6n14 = q6n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n14c5 : List (List Nat) := []
theorem q6n14c5_eq : shortlistM 5 sc6 q6n14 = q6n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n14_ok : split4 9 5 sc6 q6n14=true := by
  unfold split4; rw [q6n14c5_eq,q6n14c9_eq]; decide +kernel
def q6n15 : List Nat := [20,136,288,576]
def q6n15c9 : List (List Nat) := [[514,68,48,384]]
theorem q6n15c9_eq : shortlistM 9 sc6 q6n15 = q6n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n15c5 : List (List Nat) := [[10,80,544,384],[514,40,80,384]]
theorem q6n15c5_eq : shortlistM 5 sc6 q6n15 = q6n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n15_ok : split4 9 5 sc6 q6n15=true := by
  unfold split4; rw [q6n15c5_eq,q6n15c9_eq]; decide +kernel
def q6n16 : List Nat := [20,136,544,320]
def q6n16c9 : List (List Nat) := []
theorem q6n16c9_eq : shortlistM 9 sc6 q6n16 = q6n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n16c5 : List (List Nat) := []
theorem q6n16c5_eq : shortlistM 5 sc6 q6n16 = q6n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n16_ok : split4 9 5 sc6 q6n16=true := by
  unfold split4; rw [q6n16c5_eq,q6n16c9_eq]; decide +kernel
def q6n17 : List Nat := [20,264,160,576]
def q6n17c9 : List (List Nat) := [[514,260,48,192]]
theorem q6n17c9_eq : shortlistM 9 sc6 q6n17 = q6n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n17c5 : List (List Nat) := [[10,80,544,384],[514,40,80,384]]
theorem q6n17c5_eq : shortlistM 5 sc6 q6n17 = q6n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n17_ok : split4 9 5 sc6 q6n17=true := by
  unfold split4; rw [q6n17c5_eq,q6n17c9_eq]; decide +kernel
def q6n18 : List Nat := [20,264,544,192]
def q6n18c9 : List (List Nat) := [[66,260,528,160],[514,260,80,160]]
theorem q6n18c9_eq : shortlistM 9 sc6 q6n18 = q6n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n18c5 : List (List Nat) := [[10,80,160,768],[10,528,160,320]]
theorem q6n18c5_eq : shortlistM 5 sc6 q6n18 = q6n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n18_ok : split4 9 5 sc6 q6n18=true := by
  unfold split4; rw [q6n18c5_eq,q6n18c9_eq]; decide +kernel
def q6n19 : List Nat := [20,520,160,320]
def q6n19c9 : List (List Nat) := [[18,260,544,192],[514,36,80,384],[514,260,48,192]]
theorem q6n19c9_eq : shortlistM 9 sc6 q6n19 = q6n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n19c5 : List (List Nat) := [[10,80,544,384],[18,264,544,192],[514,40,80,384],[514,264,48,192]]
theorem q6n19c5_eq : shortlistM 5 sc6 q6n19 = q6n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n19_ok : split4 9 5 sc6 q6n19=true := by
  unfold split4; rw [q6n19c5_eq,q6n19c9_eq]; decide +kernel
def q6n20 : List Nat := [20,520,288,192]
def q6n20c9 : List (List Nat) := [[18,68,160,768],[18,260,160,576],[514,68,48,384],[514,68,272,160],[514,260,80,160]]
theorem q6n20c9_eq : shortlistM 9 sc6 q6n20 = q6n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n20c5 : List (List Nat) := [[10,48,576,384],[10,80,160,768],[10,272,160,576],[18,40,576,384],[18,264,160,576],[514,40,80,384],[514,264,80,160]]
theorem q6n20c5_eq : shortlistM 5 sc6 q6n20 = q6n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n20_ok : split4 9 5 sc6 q6n20=true := by
  unfold split4; rw [q6n20c5_eq,q6n20c9_eq]; decide +kernel
def q6n21 : List Nat := [36,136,80,768]
def q6n21c9 : List (List Nat) := []
theorem q6n21c9_eq : shortlistM 9 sc6 q6n21 = q6n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n21c5 : List (List Nat) := []
theorem q6n21c5_eq : shortlistM 5 sc6 q6n21 = q6n21c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n21_ok : split4 9 5 sc6 q6n21=true := by
  unfold split4; rw [q6n21c5_eq,q6n21c9_eq]; decide +kernel
def q6n22 : List Nat := [36,136,272,576]
def q6n22c9 : List (List Nat) := [[34,68,144,768],[514,68,48,384],[514,68,144,288]]
theorem q6n22c9_eq : shortlistM 9 sc6 q6n22 = q6n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n22c5 : List (List Nat) := [[34,520,80,384],[34,520,144,320],[66,40,144,768],[66,520,48,384],[66,520,144,288],[514,40,80,384],[514,40,144,320]]
theorem q6n22c5_eq : shortlistM 5 sc6 q6n22 = q6n22c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n22_ok : split4 9 5 sc6 q6n22=true := by
  unfold split4; rw [q6n22c5_eq,q6n22c9_eq]; decide +kernel
def q6n23 : List Nat := [36,136,528,320]
def q6n23c9 : List (List Nat) := [[66,260,144,544]]
theorem q6n23c9_eq : shortlistM 9 sc6 q6n23 = q6n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n23c5 : List (List Nat) := [[66,40,144,768],[66,264,144,544]]
theorem q6n23c5_eq : shortlistM 5 sc6 q6n23 = q6n23c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n23_ok : split4 9 5 sc6 q6n23=true := by
  unfold split4; rw [q6n23c5_eq,q6n23c9_eq]; decide +kernel
def q6n24 : List Nat := [36,264,80,640]
def q6n24c9 : List (List Nat) := [[34,132,528,320],[66,260,528,160]]
theorem q6n24c9_eq : shortlistM 9 sc6 q6n24 = q6n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n24c5 : List (List Nat) := [[10,528,160,320],[34,136,528,320],[66,40,528,384]]
theorem q6n24c5_eq : shortlistM 5 sc6 q6n24 = q6n24c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n24_ok : split4 9 5 sc6 q6n24=true := by
  unfold split4; rw [q6n24c5_eq,q6n24c9_eq]; decide +kernel
def q6n25 : List Nat := [36,264,144,576]
def q6n25c9 : List (List Nat) := [[34,68,528,384],[514,68,48,384]]
theorem q6n25c9_eq : shortlistM 9 sc6 q6n25 = q6n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n25c5 : List (List Nat) := [[34,136,528,320],[66,40,528,384],[514,40,80,384],[514,136,48,320]]
theorem q6n25c5_eq : shortlistM 5 sc6 q6n25 = q6n25c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n25_ok : split4 9 5 sc6 q6n25=true := by
  unfold split4; rw [q6n25c5_eq,q6n25c9_eq]; decide +kernel
def q6n26 : List Nat := [36,264,528,192]
def q6n26c9 : List (List Nat) := []
theorem q6n26c9_eq : shortlistM 9 sc6 q6n26 = q6n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n26c5 : List (List Nat) := []
theorem q6n26c5_eq : shortlistM 5 sc6 q6n26 = q6n26c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n26_ok : split4 9 5 sc6 q6n26=true := by
  unfold split4; rw [q6n26c5_eq,q6n26c9_eq]; decide +kernel
def q6n27 : List Nat := [36,520,80,384]
def q6n27c9 : List (List Nat) := [[514,68,272,160]]
theorem q6n27c9_eq : shortlistM 9 sc6 q6n27 = q6n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n27c5 : List (List Nat) := []
theorem q6n27c5_eq : shortlistM 5 sc6 q6n27 = q6n27c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n27_ok : split4 9 5 sc6 q6n27=true := by
  unfold split4; rw [q6n27c5_eq,q6n27c9_eq]; decide +kernel
def q6n28 : List Nat := [36,520,144,320]
def q6n28c9 : List (List Nat) := [[514,68,48,384]]
theorem q6n28c9_eq : shortlistM 9 sc6 q6n28 = q6n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n28c5 : List (List Nat) := [[66,40,528,384],[514,40,80,384]]
theorem q6n28c5_eq : shortlistM 5 sc6 q6n28 = q6n28c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n28_ok : split4 9 5 sc6 q6n28=true := by
  unfold split4; rw [q6n28c5_eq,q6n28c9_eq]; decide +kernel
def q6n29 : List Nat := [36,520,272,192]
def q6n29c9 : List (List Nat) := [[514,68,48,384]]
theorem q6n29c9_eq : shortlistM 9 sc6 q6n29 = q6n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n29c5 : List (List Nat) := [[66,40,528,384],[514,40,80,384]]
theorem q6n29c5_eq : shortlistM 5 sc6 q6n29 = q6n29c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n29_ok : split4 9 5 sc6 q6n29=true := by
  unfold split4; rw [q6n29c5_eq,q6n29c9_eq]; decide +kernel
def q6n30 : List Nat := [68,40,144,768]
def q6n30c9 : List (List Nat) := [[18,36,576,384],[34,20,576,384],[34,132,272,576],[34,132,528,320],[34,260,528,192],[66,36,528,384],[130,36,272,576],[130,36,528,320],[514,36,80,384],[514,36,272,192]]
theorem q6n30c9_eq : shortlistM 9 sc6 q6n30 = q6n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n30c5 : List (List Nat) := [[34,136,272,576],[34,136,528,320]]
theorem q6n30c5_eq : shortlistM 5 sc6 q6n30 = q6n30c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n30_ok : split4 9 5 sc6 q6n30=true := by
  unfold split4; rw [q6n30c5_eq,q6n30c9_eq]; decide +kernel
def q6n31 : List Nat := [68,40,272,640]
def q6n31c9 : List (List Nat) := [[34,132,80,768],[34,132,528,320],[34,260,144,576],[34,260,528,192]]
theorem q6n31c9_eq : shortlistM 9 sc6 q6n31 = q6n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n31c5 : List (List Nat) := [[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320]]
theorem q6n31c5_eq : shortlistM 5 sc6 q6n31 = q6n31c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n31_ok : split4 9 5 sc6 q6n31=true := by
  unfold split4; rw [q6n31c5_eq,q6n31c9_eq]; decide +kernel
def q6n32 : List Nat := [68,40,528,384]
def q6n32c9 : List (List Nat) := [[130,36,80,768],[130,36,272,576],[514,36,144,320],[514,36,272,192]]
theorem q6n32c9_eq : shortlistM 9 sc6 q6n32 = q6n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n32c5 : List (List Nat) := []
theorem q6n32c5_eq : shortlistM 5 sc6 q6n32 = q6n32c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n32_ok : split4 9 5 sc6 q6n32=true := by
  unfold split4; rw [q6n32c5_eq,q6n32c9_eq]; decide +kernel
def q6n33 : List Nat := [68,136,48,768]
def q6n33c9 : List (List Nat) := [[514,132,80,288]]
theorem q6n33c9_eq : shortlistM 9 sc6 q6n33 = q6n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n33c5 : List (List Nat) := [[130,520,80,288]]
theorem q6n33c5_eq : shortlistM 5 sc6 q6n33 = q6n33c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n33_ok : split4 9 5 sc6 q6n33=true := by
  unfold split4; rw [q6n33c5_eq,q6n33c9_eq]; decide +kernel
def q6n34 : List Nat := [68,136,272,544]
def q6n34c9 : List (List Nat) := []
theorem q6n34c9_eq : shortlistM 9 sc6 q6n34 = q6n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n34c5 : List (List Nat) := []
theorem q6n34c5_eq : shortlistM 5 sc6 q6n34 = q6n34c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n34_ok : split4 9 5 sc6 q6n34=true := by
  unfold split4; rw [q6n34c5_eq,q6n34c9_eq]; decide +kernel
def q6n35 : List Nat := [68,136,528,288]
def q6n35c9 : List (List Nat) := []
theorem q6n35c9_eq : shortlistM 9 sc6 q6n35 = q6n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n35c5 : List (List Nat) := []
theorem q6n35c5_eq : shortlistM 5 sc6 q6n35 = q6n35c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n35_ok : split4 9 5 sc6 q6n35=true := by
  unfold split4; rw [q6n35c5_eq,q6n35c9_eq]; decide +kernel
def q6n36 : List Nat := [68,264,48,640]
def q6n36c9 : List (List Nat) := [[34,132,528,320],[34,260,528,192]]
theorem q6n36c9_eq : shortlistM 9 sc6 q6n36 = q6n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n36c5 : List (List Nat) := [[34,136,528,320]]
theorem q6n36c5_eq : shortlistM 5 sc6 q6n36 = q6n36c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n36_ok : split4 9 5 sc6 q6n36=true := by
  unfold split4; rw [q6n36c5_eq,q6n36c9_eq]; decide +kernel
def q6n37 : List Nat := [68,264,144,544]
def q6n37c9 : List (List Nat) := []
theorem q6n37c9_eq : shortlistM 9 sc6 q6n37 = q6n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n37c5 : List (List Nat) := [[34,136,528,320],[514,136,48,320]]
theorem q6n37c5_eq : shortlistM 5 sc6 q6n37 = q6n37c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n37_ok : split4 9 5 sc6 q6n37=true := by
  unfold split4; rw [q6n37c5_eq,q6n37c9_eq]; decide +kernel
def q6n38 : List Nat := [68,264,528,160]
def q6n38c9 : List (List Nat) := [[514,260,48,192]]
theorem q6n38c9_eq : shortlistM 9 sc6 q6n38 = q6n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n38c5 : List (List Nat) := []
theorem q6n38c5_eq : shortlistM 5 sc6 q6n38 = q6n38c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n38_ok : split4 9 5 sc6 q6n38=true := by
  unfold split4; rw [q6n38c5_eq,q6n38c9_eq]; decide +kernel
def q6n39 : List Nat := [68,520,48,384]
def q6n39c9 : List (List Nat) := [[130,36,272,576],[514,36,272,192]]
theorem q6n39c9_eq : shortlistM 9 sc6 q6n39 = q6n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n39c5 : List (List Nat) := [[130,40,272,576],[514,40,272,192],[514,136,80,288]]
theorem q6n39c5_eq : shortlistM 5 sc6 q6n39 = q6n39c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n39_ok : split4 9 5 sc6 q6n39=true := by
  unfold split4; rw [q6n39c5_eq,q6n39c9_eq]; decide +kernel
def q6n40 : List Nat := [68,520,144,288]
def q6n40c9 : List (List Nat) := [[18,36,576,384],[514,36,80,384]]
theorem q6n40c9_eq : shortlistM 9 sc6 q6n40 = q6n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n40c5 : List (List Nat) := [[18,40,576,384],[34,136,272,576],[514,40,80,384],[514,136,48,320]]
theorem q6n40c5_eq : shortlistM 5 sc6 q6n40 = q6n40c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n40_ok : split4 9 5 sc6 q6n40=true := by
  unfold split4; rw [q6n40c5_eq,q6n40c9_eq]; decide +kernel
def q6n41 : List Nat := [68,520,272,160]
def q6n41c9 : List (List Nat) := [[514,36,80,384],[514,260,48,192]]
theorem q6n41c9_eq : shortlistM 9 sc6 q6n41 = q6n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n41c5 : List (List Nat) := [[514,40,80,384],[514,264,48,192]]
theorem q6n41c5_eq : shortlistM 5 sc6 q6n41 = q6n41c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n41_ok : split4 9 5 sc6 q6n41=true := by
  unfold split4; rw [q6n41c5_eq,q6n41c9_eq]; decide +kernel
def q6n42 : List Nat := [132,40,80,768]
def q6n42c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[34,20,320,640],[34,68,272,640],[66,20,288,640],[66,36,272,640],[514,20,288,192],[514,36,272,192]]
theorem q6n42c9_eq : shortlistM 9 sc6 q6n42 = q6n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n42c5 : List (List Nat) := []
theorem q6n42c5_eq : shortlistM 5 sc6 q6n42 = q6n42c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n42_ok : split4 9 5 sc6 q6n42=true := by
  unfold split4; rw [q6n42c5_eq,q6n42c9_eq]; decide +kernel
def q6n43 : List Nat := [132,40,272,576]
def q6n43c9 : List (List Nat) := [[34,20,192,768],[34,68,144,768],[514,20,288,192],[514,68,48,384],[514,68,144,288],[514,260,48,192]]
theorem q6n43c9_eq : shortlistM 9 sc6 q6n43 = q6n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n43c5 : List (List Nat) := [[514,264,48,192]]
theorem q6n43c5_eq : shortlistM 5 sc6 q6n43 = q6n43c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n43_ok : split4 9 5 sc6 q6n43=true := by
  unfold split4; rw [q6n43c5_eq,q6n43c9_eq]; decide +kernel
def q6n44 : List Nat := [132,40,528,320]
def q6n44c9 : List (List Nat) := [[18,36,192,768],[66,36,144,768],[66,36,272,640],[66,260,48,640],[514,36,272,192],[514,260,48,192]]
theorem q6n44c9_eq : shortlistM 9 sc6 q6n44 = q6n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n44c5 : List (List Nat) := [[10,48,192,768],[66,264,48,640],[514,264,48,192]]
theorem q6n44c5_eq : shortlistM 5 sc6 q6n44 = q6n44c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n44_ok : split4 9 5 sc6 q6n44=true := by
  unfold split4; rw [q6n44c5_eq,q6n44c9_eq]; decide +kernel
def q6n45 : List Nat := [132,264,48,576]
def q6n45c9 : List (List Nat) := [[514,20,288,192]]
theorem q6n45c9_eq : shortlistM 9 sc6 q6n45 = q6n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n45c5 : List (List Nat) := [[514,40,272,192],[514,136,80,288]]
theorem q6n45c5_eq : shortlistM 5 sc6 q6n45 = q6n45c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n45_ok : split4 9 5 sc6 q6n45=true := by
  unfold split4; rw [q6n45c5_eq,q6n45c9_eq]; decide +kernel
def q6n46 : List Nat := [132,264,80,544]
def q6n46c9 : List (List Nat) := [[34,20,320,640],[66,20,160,768],[66,20,288,640],[66,260,48,640],[514,20,160,320]]
theorem q6n46c9_eq : shortlistM 9 sc6 q6n46 = q6n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n46c5 : List (List Nat) := [[10,48,320,640],[66,136,48,768],[514,136,48,320]]
theorem q6n46c5_eq : shortlistM 5 sc6 q6n46 = q6n46c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n46_ok : split4 9 5 sc6 q6n46=true := by
  unfold split4; rw [q6n46c5_eq,q6n46c9_eq]; decide +kernel
def q6n47 : List Nat := [132,520,48,320]
def q6n47c9 : List (List Nat) := [[514,36,272,192]]
theorem q6n47c9_eq : shortlistM 9 sc6 q6n47 = q6n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n47c5 : List (List Nat) := [[514,40,272,192],[514,136,80,288]]
theorem q6n47c5_eq : shortlistM 5 sc6 q6n47 = q6n47c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n47_ok : split4 9 5 sc6 q6n47=true := by
  unfold split4; rw [q6n47c5_eq,q6n47c9_eq]; decide +kernel
def q6n48 : List Nat := [132,520,80,288]
def q6n48c9 : List (List Nat) := [[18,68,160,768],[514,68,48,384],[514,68,272,160]]
theorem q6n48c9_eq : shortlistM 9 sc6 q6n48 = q6n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n48c5 : List (List Nat) := [[514,136,48,320]]
theorem q6n48c5_eq : shortlistM 5 sc6 q6n48 = q6n48c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n48_ok : split4 9 5 sc6 q6n48=true := by
  unfold split4; rw [q6n48c5_eq,q6n48c9_eq]; decide +kernel
def q6n49 : List Nat := [260,40,80,640]
def q6n49c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320]]
theorem q6n49c9_eq : shortlistM 9 sc6 q6n49 = q6n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n49c5 : List (List Nat) := [[10,144,544,320],[10,528,160,320],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[34,136,528,320],[34,264,144,576],[34,264,528,192],[34,520,144,320],[66,264,144,544],[66,264,528,160]]
theorem q6n49c5_eq : shortlistM 5 sc6 q6n49 = q6n49c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n49_ok : split4 9 5 sc6 q6n49=true := by
  unfold split4; rw [q6n49c5_eq,q6n49c9_eq]; decide +kernel
def q6n50 : List Nat := [260,40,144,576]
def q6n50c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640],[34,68,528,384],[514,68,48,384]]
theorem q6n50c9_eq : shortlistM 9 sc6 q6n50 = q6n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n50c5 : List (List Nat) := [[34,136,528,320],[514,136,48,320]]
theorem q6n50c5_eq : shortlistM 5 sc6 q6n50 = q6n50c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n50_ok : split4 9 5 sc6 q6n50=true := by
  unfold split4; rw [q6n50c5_eq,q6n50c9_eq]; decide +kernel
def q6n51 : List Nat := [260,40,528,192]
def q6n51c9 : List (List Nat) := [[130,68,48,768]]
theorem q6n51c9_eq : shortlistM 9 sc6 q6n51 = q6n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n51c5 : List (List Nat) := [[10,48,320,640],[66,264,48,640],[130,264,48,576],[130,520,48,320]]
theorem q6n51c5_eq : shortlistM 5 sc6 q6n51 = q6n51c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n51_ok : split4 9 5 sc6 q6n51=true := by
  unfold split4; rw [q6n51c5_eq,q6n51c9_eq]; decide +kernel
def q6n52 : List Nat := [260,136,48,576]
def q6n52c9 : List (List Nat) := [[514,68,144,288]]
theorem q6n52c9_eq : shortlistM 9 sc6 q6n52 = q6n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n52c5 : List (List Nat) := [[10,144,544,320],[34,520,144,320],[66,264,144,544],[66,520,144,288],[130,264,80,544],[130,520,80,288],[514,40,144,320]]
theorem q6n52c5_eq : shortlistM 5 sc6 q6n52 = q6n52c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n52_ok : split4 9 5 sc6 q6n52=true := by
  unfold split4; rw [q6n52c5_eq,q6n52c9_eq]; decide +kernel
def q6n53 : List Nat := [260,136,80,544]
def q6n53c9 : List (List Nat) := []
theorem q6n53c9_eq : shortlistM 9 sc6 q6n53 = q6n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n53c5 : List (List Nat) := [[10,48,320,640],[66,264,48,640],[130,264,48,576],[130,520,48,320]]
theorem q6n53c5_eq : shortlistM 5 sc6 q6n53 = q6n53c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n53_ok : split4 9 5 sc6 q6n53=true := by
  unfold split4; rw [q6n53c5_eq,q6n53c9_eq]; decide +kernel
def q6n54 : List Nat := [260,520,48,192]
def q6n54c9 : List (List Nat) := [[514,68,272,160]]
theorem q6n54c9_eq : shortlistM 9 sc6 q6n54 = q6n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n54c5 : List (List Nat) := [[10,272,160,576],[10,528,160,320],[18,264,160,576],[66,264,528,160],[130,40,272,576],[130,40,528,320],[514,264,80,160]]
theorem q6n54c5_eq : shortlistM 5 sc6 q6n54 = q6n54c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n54_ok : split4 9 5 sc6 q6n54=true := by
  unfold split4; rw [q6n54c5_eq,q6n54c9_eq]; decide +kernel
def q6n55 : List Nat := [260,520,80,160]
def q6n55c9 : List (List Nat) := []
theorem q6n55c9_eq : shortlistM 9 sc6 q6n55 = q6n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n55c5 : List (List Nat) := [[18,264,544,192],[514,264,48,192]]
theorem q6n55c5_eq : shortlistM 5 sc6 q6n55 = q6n55c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n55_ok : split4 9 5 sc6 q6n55=true := by
  unfold split4; rw [q6n55c5_eq,q6n55c9_eq]; decide +kernel
theorem q6neighbors : (okMatch 4 (domain 3)).filter (looseApart sc6) = [q6n0,q6n1,q6n2,q6n3,q6n4,q6n5,q6n6,q6n7,q6n8,q6n9,q6n10,q6n11,q6n12,q6n13,q6n14,q6n15,q6n16,q6n17,q6n18,q6n19,q6n20,q6n21,q6n22,q6n23,q6n24,q6n25,q6n26,q6n27,q6n28,q6n29,q6n30,q6n31,q6n32,q6n33,q6n34,q6n35,q6n36,q6n37,q6n38,q6n39,q6n40,q6n41,q6n42,q6n43,q6n44,q6n45,q6n46,q6n47,q6n48,q6n49,q6n50,q6n51,q6n52,q6n53,q6n54,q6n55] := by rw [opts3_eq]; decide +kernel
theorem q6ok : checkFirst4 9 3 5 sc6=true := by
  unfold checkFirst4; rw [q6neighbors]; simp only [List.all_cons,List.all_nil,q6n0_ok,q6n1_ok,q6n2_ok,q6n3_ok,q6n4_ok,q6n5_ok,q6n6_ok,q6n7_ok,q6n8_ok,q6n9_ok,q6n10_ok,q6n11_ok,q6n12_ok,q6n13_ok,q6n14_ok,q6n15_ok,q6n16_ok,q6n17_ok,q6n18_ok,q6n19_ok,q6n20_ok,q6n21_ok,q6n22_ok,q6n23_ok,q6n24_ok,q6n25_ok,q6n26_ok,q6n27_ok,q6n28_ok,q6n29_ok,q6n30_ok,q6n31_ok,q6n32_ok,q6n33_ok,q6n34_ok,q6n35_ok,q6n36_ok,q6n37_ok,q6n38_ok,q6n39_ok,q6n40_ok,q6n41_ok,q6n42_ok,q6n43_ok,q6n44_ok,q6n45_ok,q6n46_ok,q6n47_ok,q6n48_ok,q6n49_ok,q6n50_ok,q6n51_ok,q6n52_ok,q6n53_ok,q6n54_ok,q6n55_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X9X48
