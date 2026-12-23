import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc5 : List Nat := [129,258,40,576]
def q5ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,544,320],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,528,320],[34,260,80,640],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,544,320],[130,36,80,768],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,260,80,544],[130,516,48,320],[130,516,80,288],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q5ac9_eq : (opts9.filter (looseApart sc5)) = q5ac9 := by decide +kernel
def q5ac33 : List (List Nat) := [[10,20,192,768],[10,20,320,640],[10,68,144,768],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,528,320],[10,260,80,640],[10,260,528,192],[10,516,80,384],[10,516,144,320],[10,516,272,192],[18,12,192,768],[18,12,320,640],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,12,144,768],[66,12,272,640],[66,12,528,384],[66,20,136,768],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,12,80,768],[130,12,528,320],[130,20,72,768],[130,20,520,320],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,20,264,192],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q5ac33_eq : (opts33.filter (looseApart sc5)) = q5ac33 := by decide +kernel
private theorem q5fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q5n0 : List Nat := [12,48,192,768]
def q5n0c9 : List (List Nat) := [[514,20,160,320]]
theorem q5n0c9_eq : shortlistM 9 sc5 q5n0 = q5n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n0c33 : List (List Nat) := [[18,132,520,320],[130,20,520,320]]
theorem q5n0c33_eq : shortlistM 33 sc5 q5n0 = q5n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n0_ok : split4 33 9 sc5 q5n0=true := by
  unfold split4; rw [q5n0c9_eq,q5n0c33_eq]; decide +kernel
def q5n1 : List Nat := [12,48,320,640]
def q5n1c9 : List (List Nat) := [[18,260,544,192],[18,516,288,192]]
theorem q5n1c9_eq : shortlistM 9 sc5 q5n1 = q5n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n1c33 : List (List Nat) := [[18,132,72,768],[18,260,520,192]]
theorem q5n1c33_eq : shortlistM 33 sc5 q5n1 = q5n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n1_ok : split4 33 9 sc5 q5n1=true := by
  unfold split4; rw [q5n1c9_eq,q5n1c33_eq]; decide +kernel
def q5n2 : List Nat := [12,80,160,768]
def q5n2c9 : List (List Nat) := [[18,132,544,320],[130,20,544,320],[514,132,48,320]]
theorem q5n2c9_eq : shortlistM 9 sc5 q5n2 = q5n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n2c33 : List (List Nat) := [[18,132,520,320],[130,20,520,320],[514,20,136,320]]
theorem q5n2c33_eq : shortlistM 33 sc5 q5n2 = q5n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n2_ok : split4 33 9 sc5 q5n2=true := by
  unfold split4; rw [q5n2c9_eq,q5n2c33_eq]; decide +kernel
def q5n3 : List Nat := [12,80,288,640]
def q5n3c9 : List (List Nat) := [[18,260,544,192],[514,260,48,192]]
theorem q5n3c9_eq : shortlistM 9 sc5 q5n3 = q5n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n3c33 : List (List Nat) := [[18,260,520,192],[18,516,264,192]]
theorem q5n3c33_eq : shortlistM 33 sc5 q5n3 = q5n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n3_ok : split4 33 9 sc5 q5n3=true := by
  unfold split4; rw [q5n3c9_eq,q5n3c33_eq]; decide +kernel
def q5n4 : List Nat := [12,80,544,384]
def q5n4c9 : List (List Nat) := [[18,516,160,320],[66,516,272,160],[514,20,160,320]]
theorem q5n4c9_eq : shortlistM 9 sc5 q5n4 = q5n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n4c33 : List (List Nat) := [[18,516,136,320],[66,516,136,272],[130,20,520,320],[130,516,72,272],[514,20,136,320]]
theorem q5n4c33_eq : shortlistM 33 sc5 q5n4 = q5n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n4_ok : split4 33 9 sc5 q5n4=true := by
  unfold split4; rw [q5n4c9_eq,q5n4c33_eq]; decide +kernel
def q5n5 : List Nat := [12,144,544,320]
def q5n5c9 : List (List Nat) := [[514,36,80,384],[514,260,80,160]]
theorem q5n5c9_eq : shortlistM 9 sc5 q5n5 = q5n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n5c33 : List (List Nat) := [[514,20,72,384],[514,260,136,80]]
theorem q5n5c33_eq : shortlistM 33 sc5 q5n5 = q5n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n5_ok : split4 33 9 sc5 q5n5=true := by
  unfold split4; rw [q5n5c9_eq,q5n5c33_eq]; decide +kernel
def q5n6 : List Nat := [12,272,544,192]
def q5n6c9 : List (List Nat) := []
theorem q5n6c9_eq : shortlistM 9 sc5 q5n6 = q5n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n6c33 : List (List Nat) := [[66,20,520,384],[130,20,520,320],[130,260,520,80],[514,20,72,384]]
theorem q5n6c33_eq : shortlistM 33 sc5 q5n6 = q5n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n6_ok : split4 33 9 sc5 q5n6=true := by
  unfold split4; rw [q5n6c9_eq,q5n6c33_eq]; decide +kernel
def q5n7 : List Nat := [12,528,160,320]
def q5n7c9 : List (List Nat) := [[130,36,80,768]]
theorem q5n7c9_eq : shortlistM 9 sc5 q5n7 = q5n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n7c33 : List (List Nat) := [[130,20,72,768]]
theorem q5n7c33_eq : shortlistM 33 sc5 q5n7 = q5n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n7_ok : split4 33 9 sc5 q5n7=true := by
  unfold split4; rw [q5n7c9_eq,q5n7c33_eq]; decide +kernel
def q5n8 : List Nat := [12,528,288,192]
def q5n8c9 : List (List Nat) := [[514,260,80,160]]
theorem q5n8c9_eq : shortlistM 9 sc5 q5n8 = q5n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n8c33 : List (List Nat) := []
theorem q5n8c33_eq : shortlistM 33 sc5 q5n8 = q5n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n8_ok : split4 33 9 sc5 q5n8=true := by
  unfold split4; rw [q5n8c9_eq,q5n8c33_eq]; decide +kernel
def q5n9 : List Nat := [20,72,160,768]
def q5n9c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320],[66,36,528,384],[66,132,528,288],[130,36,528,320],[514,132,48,320]]
theorem q5n9c9_eq : shortlistM 9 sc5 q5n9 = q5n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n9c33 : List (List Nat) := [[10,132,528,320],[66,12,528,384],[130,12,528,320]]
theorem q5n9c33_eq : shortlistM 33 sc5 q5n9 = q5n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n9_ok : split4 33 9 sc5 q5n9=true := by
  unfold split4; rw [q5n9c9_eq,q5n9c33_eq]; decide +kernel
def q5n10 : List Nat := [20,72,288,640]
def q5n10c9 : List (List Nat) := [[18,260,544,192],[34,260,528,192],[66,260,528,160],[66,516,48,384],[514,260,48,192]]
theorem q5n10c9_eq : shortlistM 9 sc5 q5n10 = q5n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n10c33 : List (List Nat) := [[10,260,528,192],[18,516,264,192]]
theorem q5n10c33_eq : shortlistM 33 sc5 q5n10 = q5n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n10_ok : split4 33 9 sc5 q5n10=true := by
  unfold split4; rw [q5n10c9_eq,q5n10c33_eq]; decide +kernel
def q5n11 : List Nat := [20,72,544,384]
def q5n11c9 : List (List Nat) := [[18,516,160,320],[66,516,144,288],[66,516,272,160]]
theorem q5n11c9_eq : shortlistM 9 sc5 q5n11 = q5n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n11c33 : List (List Nat) := [[10,516,144,320],[66,12,144,768],[66,516,264,144],[514,12,144,320]]
theorem q5n11c33_eq : shortlistM 33 sc5 q5n11 = q5n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n11_ok : split4 33 9 sc5 q5n11=true := by
  unfold split4; rw [q5n11c9_eq,q5n11c33_eq]; decide +kernel
def q5n12 : List Nat := [20,136,544,320]
def q5n12c9 : List (List Nat) := [[130,36,80,768],[514,36,80,384],[514,260,80,160]]
theorem q5n12c9_eq : shortlistM 9 sc5 q5n12 = q5n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n12c33 : List (List Nat) := [[130,12,80,768],[514,12,80,384]]
theorem q5n12c33_eq : shortlistM 33 sc5 q5n12 = q5n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n12_ok : split4 33 9 sc5 q5n12=true := by
  unfold split4; rw [q5n12c9_eq,q5n12c33_eq]; decide +kernel
def q5n13 : List Nat := [20,264,544,192]
def q5n13c9 : List (List Nat) := []
theorem q5n13c9_eq : shortlistM 9 sc5 q5n13 = q5n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n13c33 : List (List Nat) := [[514,12,80,384]]
theorem q5n13c33_eq : shortlistM 33 sc5 q5n13 = q5n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n13_ok : split4 33 9 sc5 q5n13=true := by
  unfold split4; rw [q5n13c9_eq,q5n13c33_eq]; decide +kernel
def q5n14 : List Nat := [20,520,160,320]
def q5n14c9 : List (List Nat) := [[18,36,192,768],[130,36,80,768],[514,36,80,384]]
theorem q5n14c9_eq : shortlistM 9 sc5 q5n14 = q5n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n14c33 : List (List Nat) := [[18,12,192,768],[130,12,80,768],[514,12,80,384]]
theorem q5n14c33_eq : shortlistM 33 sc5 q5n14 = q5n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n14_ok : split4 33 9 sc5 q5n14=true := by
  unfold split4; rw [q5n14c9_eq,q5n14c33_eq]; decide +kernel
def q5n15 : List Nat := [20,520,288,192]
def q5n15c9 : List (List Nat) := [[514,68,48,384],[514,260,80,160]]
theorem q5n15c9_eq : shortlistM 9 sc5 q5n15 = q5n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n15c33 : List (List Nat) := [[514,12,80,384]]
theorem q5n15c33_eq : shortlistM 33 sc5 q5n15 = q5n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n15_ok : split4 33 9 sc5 q5n15=true := by
  unfold split4; rw [q5n15c9_eq,q5n15c33_eq]; decide +kernel
def q5n16 : List Nat := [36,72,144,768]
def q5n16c9 : List (List Nat) := [[66,132,272,544],[66,260,528,160],[514,68,272,160]]
theorem q5n16c9_eq : shortlistM 9 sc5 q5n16 = q5n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n16c33 : List (List Nat) := [[66,260,136,528],[514,68,136,272]]
theorem q5n16c33_eq : shortlistM 33 sc5 q5n16 = q5n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n16_ok : split4 33 9 sc5 q5n16=true := by
  unfold split4; rw [q5n16c9_eq,q5n16c33_eq]; decide +kernel
def q5n17 : List Nat := [36,72,272,640]
def q5n17c9 : List (List Nat) := [[66,132,48,768],[66,132,528,288],[66,260,144,544],[66,516,144,288]]
theorem q5n17c9_eq : shortlistM 9 sc5 q5n17 = q5n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n17c33 : List (List Nat) := [[66,132,264,528],[66,260,520,144],[66,516,264,144]]
theorem q5n17c33_eq : shortlistM 33 sc5 q5n17 = q5n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n17_ok : split4 33 9 sc5 q5n17=true := by
  unfold split4; rw [q5n17c9_eq,q5n17c33_eq]; decide +kernel
def q5n18 : List Nat := [36,72,528,384]
def q5n18c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,260,144,544],[66,516,144,288],[66,516,272,160],[514,68,144,288],[514,68,272,160]]
theorem q5n18c9_eq : shortlistM 9 sc5 q5n18 = q5n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n18c33 : List (List Nat) := [[10,68,144,768],[66,260,520,144],[66,516,264,144],[514,68,264,144]]
theorem q5n18c33_eq : shortlistM 33 sc5 q5n18 = q5n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n18_ok : split4 33 9 sc5 q5n18=true := by
  unfold split4; rw [q5n18c9_eq,q5n18c33_eq]; decide +kernel
def q5n19 : List Nat := [36,136,80,768]
def q5n19c9 : List (List Nat) := [[18,132,544,320]]
theorem q5n19c9_eq : shortlistM 9 sc5 q5n19 = q5n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n19c33 : List (List Nat) := [[18,132,520,320]]
theorem q5n19c33_eq : shortlistM 33 sc5 q5n19 = q5n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n19_ok : split4 33 9 sc5 q5n19=true := by
  unfold split4; rw [q5n19c9_eq,q5n19c33_eq]; decide +kernel
def q5n20 : List Nat := [36,136,528,320]
def q5n20c9 : List (List Nat) := [[18,68,160,768],[514,260,80,160]]
theorem q5n20c9_eq : shortlistM 9 sc5 q5n20 = q5n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n20c33 : List (List Nat) := []
theorem q5n20c33_eq : shortlistM 33 sc5 q5n20 = q5n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n20_ok : split4 33 9 sc5 q5n20=true := by
  unfold split4; rw [q5n20c9_eq,q5n20c33_eq]; decide +kernel
def q5n21 : List Nat := [36,264,80,640]
def q5n21c9 : List (List Nat) := [[66,132,528,288]]
theorem q5n21c9_eq : shortlistM 9 sc5 q5n21 = q5n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n21c33 : List (List Nat) := [[66,260,136,528]]
theorem q5n21c33_eq : shortlistM 33 sc5 q5n21 = q5n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n21_ok : split4 33 9 sc5 q5n21=true := by
  unfold split4; rw [q5n21c9_eq,q5n21c33_eq]; decide +kernel
def q5n22 : List Nat := [36,264,528,192]
def q5n22c9 : List (List Nat) := []
theorem q5n22c9_eq : shortlistM 9 sc5 q5n22 = q5n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n22c33 : List (List Nat) := []
theorem q5n22c33_eq : shortlistM 33 sc5 q5n22 = q5n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n22_ok : split4 33 9 sc5 q5n22=true := by
  unfold split4; rw [q5n22c9_eq,q5n22c33_eq]; decide +kernel
def q5n23 : List Nat := [36,520,80,384]
def q5n23c9 : List (List Nat) := [[18,516,160,320],[66,516,272,160],[514,68,272,160]]
theorem q5n23c9_eq : shortlistM 9 sc5 q5n23 = q5n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n23c33 : List (List Nat) := [[18,516,136,320],[66,516,136,272],[514,68,136,272]]
theorem q5n23c33_eq : shortlistM 33 sc5 q5n23 = q5n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n23_ok : split4 33 9 sc5 q5n23=true := by
  unfold split4; rw [q5n23c9_eq,q5n23c33_eq]; decide +kernel
def q5n24 : List Nat := [36,520,144,320]
def q5n24c9 : List (List Nat) := [[514,68,272,160],[514,260,80,160]]
theorem q5n24c9_eq : shortlistM 9 sc5 q5n24 = q5n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n24c33 : List (List Nat) := [[514,68,136,272],[514,260,136,80]]
theorem q5n24c33_eq : shortlistM 33 sc5 q5n24 = q5n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n24_ok : split4 33 9 sc5 q5n24=true := by
  unfold split4; rw [q5n24c9_eq,q5n24c33_eq]; decide +kernel
def q5n25 : List Nat := [36,520,272,192]
def q5n25c9 : List (List Nat) := []
theorem q5n25c9_eq : shortlistM 9 sc5 q5n25 = q5n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n25c33 : List (List Nat) := []
theorem q5n25c33_eq : shortlistM 33 sc5 q5n25 = q5n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n25_ok : split4 33 9 sc5 q5n25=true := by
  unfold split4; rw [q5n25c9_eq,q5n25c33_eq]; decide +kernel
def q5n26 : List Nat := [68,136,48,768]
def q5n26c9 : List (List Nat) := []
theorem q5n26c9_eq : shortlistM 9 sc5 q5n26 = q5n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n26c33 : List (List Nat) := [[18,132,520,320]]
theorem q5n26c33_eq : shortlistM 33 sc5 q5n26 = q5n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n26_ok : split4 33 9 sc5 q5n26=true := by
  unfold split4; rw [q5n26c9_eq,q5n26c33_eq]; decide +kernel
def q5n27 : List Nat := [68,136,272,544]
def q5n27c9 : List (List Nat) := [[66,36,144,768],[130,36,80,768],[514,36,80,384],[514,36,144,320]]
theorem q5n27c9_eq : shortlistM 9 sc5 q5n27 = q5n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n27c33 : List (List Nat) := [[66,12,144,768],[66,260,520,144],[130,12,80,768],[130,260,520,80],[514,12,80,384],[514,12,144,320],[514,260,72,144]]
theorem q5n27c33_eq : shortlistM 33 sc5 q5n27 = q5n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n27_ok : split4 33 9 sc5 q5n27=true := by
  unfold split4; rw [q5n27c9_eq,q5n27c33_eq]; decide +kernel
def q5n28 : List Nat := [68,136,528,288]
def q5n28c9 : List (List Nat) := []
theorem q5n28c9_eq : shortlistM 9 sc5 q5n28 = q5n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n28c33 : List (List Nat) := []
theorem q5n28c33_eq : shortlistM 33 sc5 q5n28 = q5n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n28_ok : split4 33 9 sc5 q5n28=true := by
  unfold split4; rw [q5n28c9_eq,q5n28c33_eq]; decide +kernel
def q5n29 : List Nat := [68,264,48,640]
def q5n29c9 : List (List Nat) := [[18,516,288,192],[34,260,528,192],[66,132,528,288]]
theorem q5n29c9_eq : shortlistM 9 sc5 q5n29 = q5n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n29c33 : List (List Nat) := [[10,260,528,192],[18,132,72,768],[18,260,520,192],[130,260,72,528]]
theorem q5n29c33_eq : shortlistM 33 sc5 q5n29 = q5n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n29_ok : split4 33 9 sc5 q5n29=true := by
  unfold split4; rw [q5n29c9_eq,q5n29c33_eq]; decide +kernel
def q5n30 : List Nat := [68,264,144,544]
def q5n30c9 : List (List Nat) := [[66,36,528,384],[514,36,80,384]]
theorem q5n30c9_eq : shortlistM 9 sc5 q5n30 = q5n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n30c33 : List (List Nat) := [[66,260,136,528],[130,260,72,528],[514,20,72,384],[514,260,136,80]]
theorem q5n30c33_eq : shortlistM 33 sc5 q5n30 = q5n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n30_ok : split4 33 9 sc5 q5n30=true := by
  unfold split4; rw [q5n30c9_eq,q5n30c33_eq]; decide +kernel
def q5n31 : List Nat := [68,264,528,160]
def q5n31c9 : List (List Nat) := [[130,36,80,768]]
theorem q5n31c9_eq : shortlistM 9 sc5 q5n31 = q5n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n31c33 : List (List Nat) := [[130,20,72,768]]
theorem q5n31c33_eq : shortlistM 33 sc5 q5n31 = q5n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n31_ok : split4 33 9 sc5 q5n31=true := by
  unfold split4; rw [q5n31c9_eq,q5n31c33_eq]; decide +kernel
def q5n32 : List Nat := [68,520,48,384]
def q5n32c9 : List (List Nat) := [[18,516,288,192]]
theorem q5n32c9_eq : shortlistM 9 sc5 q5n32 = q5n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n32c33 : List (List Nat) := [[10,516,272,192],[18,12,192,768],[130,516,72,272],[514,12,272,192]]
theorem q5n32c33_eq : shortlistM 33 sc5 q5n32 = q5n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n32_ok : split4 33 9 sc5 q5n32=true := by
  unfold split4; rw [q5n32c9_eq,q5n32c33_eq]; decide +kernel
def q5n33 : List Nat := [68,520,144,288]
def q5n33c9 : List (List Nat) := [[34,260,528,192],[66,36,528,384],[514,36,80,384],[514,36,272,192],[514,260,48,192]]
theorem q5n33c9_eq : shortlistM 9 sc5 q5n33 = q5n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n33c33 : List (List Nat) := [[10,260,528,192]]
theorem q5n33c33_eq : shortlistM 33 sc5 q5n33 = q5n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n33_ok : split4 33 9 sc5 q5n33=true := by
  unfold split4; rw [q5n33c9_eq,q5n33c33_eq]; decide +kernel
def q5n34 : List Nat := [68,520,272,160]
def q5n34c9 : List (List Nat) := [[66,36,528,384],[130,36,80,768],[130,36,528,320],[514,36,80,384]]
theorem q5n34c9_eq : shortlistM 9 sc5 q5n34 = q5n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n34c33 : List (List Nat) := [[66,12,528,384],[130,12,80,768],[130,12,528,320],[514,12,80,384]]
theorem q5n34c33_eq : shortlistM 33 sc5 q5n34 = q5n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n34_ok : split4 33 9 sc5 q5n34=true := by
  unfold split4; rw [q5n34c9_eq,q5n34c33_eq]; decide +kernel
def q5n35 : List Nat := [132,72,48,768]
def q5n35c9 : List (List Nat) := [[18,36,320,640],[18,516,160,320],[66,36,272,640],[66,516,272,160],[514,20,160,320],[514,68,272,160]]
theorem q5n35c9_eq : shortlistM 9 sc5 q5n35 = q5n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n35c33 : List (List Nat) := [[10,20,320,640],[10,68,272,640],[18,12,320,640],[66,12,272,640]]
theorem q5n35c33_eq : shortlistM 33 sc5 q5n35 = q5n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n35_ok : split4 33 9 sc5 q5n35=true := by
  unfold split4; rw [q5n35c9_eq,q5n35c33_eq]; decide +kernel
def q5n36 : List Nat := [132,72,272,544]
def q5n36c9 : List (List Nat) := [[66,36,144,768],[66,516,48,384],[130,36,80,768],[130,516,48,320],[514,36,80,384],[514,36,144,320]]
theorem q5n36c9_eq : shortlistM 9 sc5 q5n36 = q5n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n36c33 : List (List Nat) := [[10,516,80,384],[10,516,144,320],[66,12,144,768],[66,516,264,144],[130,12,80,768],[130,516,264,80],[514,12,80,384],[514,12,144,320]]
theorem q5n36c33_eq : shortlistM 33 sc5 q5n36 = q5n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n36_ok : split4 33 9 sc5 q5n36=true := by
  unfold split4; rw [q5n36c9_eq,q5n36c33_eq]; decide +kernel
def q5n37 : List Nat := [132,72,528,288]
def q5n37c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,36,272,640],[66,260,48,640],[66,516,272,160],[514,68,272,160],[514,260,80,160]]
theorem q5n37c9_eq : shortlistM 9 sc5 q5n37 = q5n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n37c33 : List (List Nat) := [[10,68,272,640],[10,260,80,640],[18,68,264,640],[66,20,264,640]]
theorem q5n37c33_eq : shortlistM 33 sc5 q5n37 = q5n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n37_ok : split4 33 9 sc5 q5n37=true := by
  unfold split4; rw [q5n37c9_eq,q5n37c33_eq]; decide +kernel
def q5n38 : List Nat := [132,264,80,544]
def q5n38c9 : List (List Nat) := []
theorem q5n38c9_eq : shortlistM 9 sc5 q5n38 = q5n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n38c33 : List (List Nat) := [[18,516,136,320],[66,516,136,272],[130,516,72,272],[514,20,136,320]]
theorem q5n38c33_eq : shortlistM 33 sc5 q5n38 = q5n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n38_ok : split4 33 9 sc5 q5n38=true := by
  unfold split4; rw [q5n38c9_eq,q5n38c33_eq]; decide +kernel
def q5n39 : List Nat := [132,520,48,320]
def q5n39c9 : List (List Nat) := [[18,36,192,768],[18,68,160,768],[66,516,272,160],[130,36,80,768],[514,36,272,192],[514,68,272,160],[514,260,80,160]]
theorem q5n39c9_eq : shortlistM 9 sc5 q5n39 = q5n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n39c33 : List (List Nat) := [[10,516,272,192],[18,12,192,768],[130,12,80,768],[130,516,72,272],[514,12,272,192]]
theorem q5n39c33_eq : shortlistM 33 sc5 q5n39 = q5n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n39_ok : split4 33 9 sc5 q5n39=true := by
  unfold split4; rw [q5n39c9_eq,q5n39c33_eq]; decide +kernel
def q5n40 : List Nat := [132,520,80,288]
def q5n40c9 : List (List Nat) := [[18,516,160,320],[66,516,272,160],[514,36,272,192],[514,68,272,160],[514,260,48,192]]
theorem q5n40c9_eq : shortlistM 9 sc5 q5n40 = q5n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n40c33 : List (List Nat) := [[10,516,272,192],[18,516,264,192],[514,12,272,192]]
theorem q5n40c33_eq : shortlistM 33 sc5 q5n40 = q5n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n40_ok : split4 33 9 sc5 q5n40=true := by
  unfold split4; rw [q5n40c9_eq,q5n40c33_eq]; decide +kernel
def q5n41 : List Nat := [260,72,48,640]
def q5n41c9 : List (List Nat) := [[18,516,288,192],[66,132,528,288],[66,516,144,288]]
theorem q5n41c9_eq : shortlistM 9 sc5 q5n41 = q5n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n41c33 : List (List Nat) := []
theorem q5n41c33_eq : shortlistM 33 sc5 q5n41 = q5n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n41_ok : split4 33 9 sc5 q5n41=true := by
  unfold split4; rw [q5n41c9_eq,q5n41c33_eq]; decide +kernel
def q5n42 : List Nat := [260,72,144,544]
def q5n42c9 : List (List Nat) := [[66,36,272,640],[66,36,528,384],[514,36,80,384]]
theorem q5n42c9_eq : shortlistM 9 sc5 q5n42 = q5n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n42c33 : List (List Nat) := []
theorem q5n42c33_eq : shortlistM 33 sc5 q5n42 = q5n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n42_ok : split4 33 9 sc5 q5n42=true := by
  unfold split4; rw [q5n42c9_eq,q5n42c33_eq]; decide +kernel
def q5n43 : List Nat := [260,72,528,160]
def q5n43c9 : List (List Nat) := [[66,20,288,640],[66,36,144,768]]
theorem q5n43c9_eq : shortlistM 9 sc5 q5n43 = q5n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n43c33 : List (List Nat) := []
theorem q5n43c33_eq : shortlistM 33 sc5 q5n43 = q5n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n43_ok : split4 33 9 sc5 q5n43=true := by
  unfold split4; rw [q5n43c9_eq,q5n43c33_eq]; decide +kernel
def q5n44 : List Nat := [260,136,80,544]
def q5n44c9 : List (List Nat) := [[514,36,144,320]]
theorem q5n44c9_eq : shortlistM 9 sc5 q5n44 = q5n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n44c33 : List (List Nat) := [[514,12,144,320]]
theorem q5n44c33_eq : shortlistM 33 sc5 q5n44 = q5n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n44_ok : split4 33 9 sc5 q5n44=true := by
  unfold split4; rw [q5n44c9_eq,q5n44c33_eq]; decide +kernel
def q5n45 : List Nat := [260,520,48,192]
def q5n45c9 : List (List Nat) := [[18,68,288,640]]
theorem q5n45c9_eq : shortlistM 9 sc5 q5n45 = q5n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n45c33 : List (List Nat) := [[18,12,320,640]]
theorem q5n45c33_eq : shortlistM 33 sc5 q5n45 = q5n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n45_ok : split4 33 9 sc5 q5n45=true := by
  unfold split4; rw [q5n45c9_eq,q5n45c33_eq]; decide +kernel
def q5n46 : List Nat := [260,520,80,160]
def q5n46c9 : List (List Nat) := []
theorem q5n46c9_eq : shortlistM 9 sc5 q5n46 = q5n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n46c33 : List (List Nat) := []
theorem q5n46c33_eq : shortlistM 33 sc5 q5n46 = q5n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n46_ok : split4 33 9 sc5 q5n46=true := by
  unfold split4; rw [q5n46c9_eq,q5n46c33_eq]; decide +kernel
def q5n47 : List Nat := [516,72,48,384]
def q5n47c9 : List (List Nat) := [[18,68,288,640],[18,132,544,320],[66,20,288,640],[66,132,272,544],[130,20,544,320],[130,68,272,544]]
theorem q5n47c9_eq : shortlistM 9 sc5 q5n47 = q5n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n47c33 : List (List Nat) := [[10,20,320,640],[10,68,272,640],[18,12,320,640],[18,132,520,320],[66,12,272,640],[66,132,520,272],[130,20,520,320],[130,68,520,272]]
theorem q5n47c33_eq : shortlistM 33 sc5 q5n47 = q5n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n47_ok : split4 33 9 sc5 q5n47=true := by
  unfold split4; rw [q5n47c9_eq,q5n47c33_eq]; decide +kernel
def q5n48 : List Nat := [516,72,144,288]
def q5n48c9 : List (List Nat) := [[18,68,544,384],[34,68,272,640],[34,68,528,384],[34,260,80,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[66,260,48,640],[514,36,80,384],[514,68,48,384]]
theorem q5n48c9_eq : shortlistM 9 sc5 q5n48 = q5n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n48c33 : List (List Nat) := [[10,68,272,640],[10,68,528,384],[10,260,80,640]]
theorem q5n48c33_eq : shortlistM 33 sc5 q5n48 = q5n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n48_ok : split4 33 9 sc5 q5n48=true := by
  unfold split4; rw [q5n48c9_eq,q5n48c33_eq]; decide +kernel
def q5n49 : List Nat := [516,72,272,160]
def q5n49c9 : List (List Nat) := [[18,132,544,320],[34,132,80,768],[34,132,528,320],[66,20,544,384],[66,36,528,384],[66,132,48,768],[66,132,528,288],[130,20,544,320],[130,36,80,768],[130,36,528,320],[514,36,80,384],[514,132,48,320],[514,132,80,288]]
theorem q5n49c9_eq : shortlistM 9 sc5 q5n49 = q5n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n49c33 : List (List Nat) := [[10,132,80,768],[10,132,528,320],[18,132,520,320],[66,12,528,384],[66,20,520,384],[130,12,80,768],[130,12,528,320],[130,20,520,320],[514,12,80,384]]
theorem q5n49c33_eq : shortlistM 33 sc5 q5n49 = q5n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n49_ok : split4 33 9 sc5 q5n49=true := by
  unfold split4; rw [q5n49c9_eq,q5n49c33_eq]; decide +kernel
def q5n50 : List Nat := [516,136,48,320]
def q5n50c9 : List (List Nat) := [[34,132,80,768],[130,36,80,768],[130,260,80,544]]
theorem q5n50c9_eq : shortlistM 9 sc5 q5n50 = q5n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n50c33 : List (List Nat) := [[10,132,80,768],[18,132,72,768],[130,12,80,768],[130,260,520,80]]
theorem q5n50c33_eq : shortlistM 33 sc5 q5n50 = q5n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n50_ok : split4 33 9 sc5 q5n50=true := by
  unfold split4; rw [q5n50c9_eq,q5n50c33_eq]; decide +kernel
def q5n51 : List Nat := [516,136,80,288]
def q5n51c9 : List (List Nat) := []
theorem q5n51c9_eq : shortlistM 9 sc5 q5n51 = q5n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n51c33 : List (List Nat) := []
theorem q5n51c33_eq : shortlistM 33 sc5 q5n51 = q5n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n51_ok : split4 33 9 sc5 q5n51=true := by
  unfold split4; rw [q5n51c9_eq,q5n51c33_eq]; decide +kernel
def q5n52 : List Nat := [516,264,48,192]
def q5n52c9 : List (List Nat) := [[18,68,288,640],[34,20,320,640],[34,260,80,640],[66,20,288,640],[514,132,80,288]]
theorem q5n52c9_eq : shortlistM 9 sc5 q5n52 = q5n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n52c33 : List (List Nat) := [[10,20,320,640],[10,260,80,640],[18,12,320,640],[18,132,520,320],[18,260,72,640],[130,20,520,320],[130,260,520,80]]
theorem q5n52c33_eq : shortlistM 33 sc5 q5n52 = q5n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n52_ok : split4 33 9 sc5 q5n52=true := by
  unfold split4; rw [q5n52c9_eq,q5n52c33_eq]; decide +kernel
def q5n53 : List Nat := [516,264,80,160]
def q5n53c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320],[66,132,528,288],[130,20,544,320],[130,36,528,320]]
theorem q5n53c9_eq : shortlistM 9 sc5 q5n53 = q5n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n53c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[130,12,528,320],[130,20,520,320]]
theorem q5n53c33_eq : shortlistM 33 sc5 q5n53 = q5n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac33_eq]; decide +kernel
theorem q5n53_ok : split4 33 9 sc5 q5n53=true := by
  unfold split4; rw [q5n53c9_eq,q5n53c33_eq]; decide +kernel
theorem q5neighbors : (okMatch 4 (domain 3)).filter (looseApart sc5) = [q5n0,q5n1,q5n2,q5n3,q5n4,q5n5,q5n6,q5n7,q5n8,q5n9,q5n10,q5n11,q5n12,q5n13,q5n14,q5n15,q5n16,q5n17,q5n18,q5n19,q5n20,q5n21,q5n22,q5n23,q5n24,q5n25,q5n26,q5n27,q5n28,q5n29,q5n30,q5n31,q5n32,q5n33,q5n34,q5n35,q5n36,q5n37,q5n38,q5n39,q5n40,q5n41,q5n42,q5n43,q5n44,q5n45,q5n46,q5n47,q5n48,q5n49,q5n50,q5n51,q5n52,q5n53] := by rw [opts3_eq]; decide +kernel
theorem q5ok : checkFirst4 33 3 9 sc5=true := by
  unfold checkFirst4; rw [q5neighbors]; simp only [List.all_cons,List.all_nil,q5n0_ok,q5n1_ok,q5n2_ok,q5n3_ok,q5n4_ok,q5n5_ok,q5n6_ok,q5n7_ok,q5n8_ok,q5n9_ok,q5n10_ok,q5n11_ok,q5n12_ok,q5n13_ok,q5n14_ok,q5n15_ok,q5n16_ok,q5n17_ok,q5n18_ok,q5n19_ok,q5n20_ok,q5n21_ok,q5n22_ok,q5n23_ok,q5n24_ok,q5n25_ok,q5n26_ok,q5n27_ok,q5n28_ok,q5n29_ok,q5n30_ok,q5n31_ok,q5n32_ok,q5n33_ok,q5n34_ok,q5n35_ok,q5n36_ok,q5n37_ok,q5n38_ok,q5n39_ok,q5n40_ok,q5n41_ok,q5n42_ok,q5n43_ok,q5n44_ok,q5n45_ok,q5n46_ok,q5n47_ok,q5n48_ok,q5n49_ok,q5n50_ok,q5n51_ok,q5n52_ok,q5n53_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
