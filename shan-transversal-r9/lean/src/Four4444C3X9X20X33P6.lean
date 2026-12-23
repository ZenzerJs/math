import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc6 : List Nat := [129,258,72,544]
def q6ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,132,288,576],[18,260,160,576],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,528,288],[130,260,48,576],[130,516,48,320],[130,516,80,288],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q6ac9_eq : (opts9.filter (looseApart sc6)) = q6ac9 := by decide +kernel
def q6ac33 : List (List Nat) := [[10,20,192,768],[10,20,320,640],[10,20,576,384],[10,68,144,768],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,272,576],[10,132,528,320],[10,260,80,640],[10,260,144,576],[10,260,528,192],[10,516,80,384],[10,516,144,320],[10,516,272,192],[18,12,192,768],[18,12,320,640],[18,12,576,384],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,264,576],[18,132,520,320],[18,260,136,576],[18,260,520,192],[18,516,136,320],[18,516,264,192],[66,12,144,768],[66,12,272,640],[66,12,528,384],[66,20,136,768],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,12,80,768],[130,12,272,576],[130,12,528,320],[130,20,264,576],[130,20,520,320],[130,68,264,528],[130,68,520,272],[130,260,520,80],[130,516,264,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,136,320],[514,20,264,192],[514,68,136,272],[514,68,264,144],[514,132,264,80],[514,260,136,80]]
theorem q6ac33_eq : (opts33.filter (looseApart sc6)) = q6ac33 := by decide +kernel
private theorem q6fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q6n0 : List Nat := [12,48,192,768]
def q6n0c9 : List (List Nat) := [[18,132,288,576],[130,20,288,576],[514,132,80,288]]
theorem q6n0c9_eq : shortlistM 9 sc6 q6n0 = q6n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n0c33 : List (List Nat) := [[18,132,520,320],[130,20,520,320],[514,20,136,320]]
theorem q6n0c33_eq : shortlistM 33 sc6 q6n0 = q6n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n0_ok : split4 33 9 sc6 q6n0=true := by
  unfold split4; rw [q6n0c9_eq,q6n0c33_eq]; decide +kernel
def q6n1 : List Nat := [12,48,320,640]
def q6n1c9 : List (List Nat) := [[18,260,160,576],[514,260,80,160]]
theorem q6n1c9_eq : shortlistM 9 sc6 q6n1 = q6n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n1c33 : List (List Nat) := [[18,260,520,192],[18,516,264,192]]
theorem q6n1c33_eq : shortlistM 33 sc6 q6n1 = q6n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n1_ok : split4 33 9 sc6 q6n1=true := by
  unfold split4; rw [q6n1c9_eq,q6n1c33_eq]; decide +kernel
def q6n2 : List Nat := [12,48,576,384]
def q6n2c9 : List (List Nat) := [[18,516,288,192],[34,516,272,192],[514,20,288,192]]
theorem q6n2c9_eq : shortlistM 9 sc6 q6n2 = q6n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n2c33 : List (List Nat) := [[10,516,272,192],[18,260,520,192],[18,516,136,320],[18,516,264,192],[130,20,520,320],[514,20,136,320],[514,20,264,192]]
theorem q6n2c33_eq : shortlistM 33 sc6 q6n2 = q6n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n2_ok : split4 33 9 sc6 q6n2=true := by
  unfold split4; rw [q6n2c9_eq,q6n2c33_eq]; decide +kernel
def q6n3 : List Nat := [12,80,160,768]
def q6n3c9 : List (List Nat) := [[514,20,288,192]]
theorem q6n3c9_eq : shortlistM 9 sc6 q6n3 = q6n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n3c33 : List (List Nat) := [[18,132,520,320],[18,260,520,192],[130,20,520,320]]
theorem q6n3c33_eq : shortlistM 33 sc6 q6n3 = q6n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n3_ok : split4 33 9 sc6 q6n3=true := by
  unfold split4; rw [q6n3c9_eq,q6n3c33_eq]; decide +kernel
def q6n4 : List Nat := [12,80,288,640]
def q6n4c9 : List (List Nat) := [[18,260,160,576],[18,516,160,320]]
theorem q6n4c9_eq : shortlistM 9 sc6 q6n4 = q6n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n4c33 : List (List Nat) := [[18,132,520,320],[18,260,520,192]]
theorem q6n4c33_eq : shortlistM 33 sc6 q6n4 = q6n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n4_ok : split4 33 9 sc6 q6n4=true := by
  unfold split4; rw [q6n4c9_eq,q6n4c33_eq]; decide +kernel
def q6n5 : List Nat := [12,144,288,576]
def q6n5c9 : List (List Nat) := [[514,68,48,384],[514,260,48,192]]
theorem q6n5c9_eq : shortlistM 9 sc6 q6n5 = q6n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n5c33 : List (List Nat) := [[514,68,136,272],[514,260,136,80]]
theorem q6n5c33_eq : shortlistM 33 sc6 q6n5 = q6n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n5_ok : split4 33 9 sc6 q6n5=true := by
  unfold split4; rw [q6n5c9_eq,q6n5c33_eq]; decide +kernel
def q6n6 : List Nat := [12,272,160,576]
def q6n6c9 : List (List Nat) := []
theorem q6n6c9_eq : shortlistM 9 sc6 q6n6 = q6n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n6c33 : List (List Nat) := [[66,20,520,384],[130,20,520,320],[130,260,520,80]]
theorem q6n6c33_eq : shortlistM 33 sc6 q6n6 = q6n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n6_ok : split4 33 9 sc6 q6n6=true := by
  unfold split4; rw [q6n6c9_eq,q6n6c33_eq]; decide +kernel
def q6n7 : List Nat := [12,528,160,320]
def q6n7c9 : List (List Nat) := [[514,260,48,192]]
theorem q6n7c9_eq : shortlistM 9 sc6 q6n7 = q6n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n7c33 : List (List Nat) := [[18,260,520,192],[514,20,264,192]]
theorem q6n7c33_eq : shortlistM 33 sc6 q6n7 = q6n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n7_ok : split4 33 9 sc6 q6n7=true := by
  unfold split4; rw [q6n7c9_eq,q6n7c33_eq]; decide +kernel
def q6n8 : List Nat := [12,528,288,192]
def q6n8c9 : List (List Nat) := [[130,68,48,768]]
theorem q6n8c9_eq : shortlistM 9 sc6 q6n8 = q6n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n8c33 : List (List Nat) := [[130,20,520,320]]
theorem q6n8c33_eq : shortlistM 33 sc6 q6n8 = q6n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n8_ok : split4 33 9 sc6 q6n8=true := by
  unfold split4; rw [q6n8c9_eq,q6n8c33_eq]; decide +kernel
def q6n9 : List Nat := [20,40,192,768]
def q6n9c9 : List (List Nat) := [[18,132,288,576],[34,68,528,384],[34,132,528,320],[66,132,528,288],[130,68,528,288],[514,132,80,288]]
theorem q6n9c9_eq : shortlistM 9 sc6 q6n9 = q6n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n9c33 : List (List Nat) := [[10,68,528,384],[10,132,528,320],[18,12,576,384],[66,12,528,384],[130,12,528,320],[514,12,80,384]]
theorem q6n9c33_eq : shortlistM 33 sc6 q6n9 = q6n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n9_ok : split4 33 9 sc6 q6n9=true := by
  unfold split4; rw [q6n9c9_eq,q6n9c33_eq]; decide +kernel
def q6n10 : List Nat := [20,40,320,640]
def q6n10c9 : List (List Nat) := [[18,260,160,576],[34,260,528,192],[34,516,80,384],[66,260,528,160],[514,260,80,160]]
theorem q6n10c9_eq : shortlistM 9 sc6 q6n10 = q6n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n10c33 : List (List Nat) := [[10,260,528,192],[10,516,80,384],[18,516,264,192]]
theorem q6n10c33_eq : shortlistM 33 sc6 q6n10 = q6n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n10_ok : split4 33 9 sc6 q6n10=true := by
  unfold split4; rw [q6n10c9_eq,q6n10c33_eq]; decide +kernel
def q6n11 : List Nat := [20,40,576,384]
def q6n11c9 : List (List Nat) := [[18,516,288,192],[34,516,144,320],[34,516,272,192]]
theorem q6n11c9_eq : shortlistM 9 sc6 q6n11 = q6n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n11c33 : List (List Nat) := [[10,516,144,320],[10,516,272,192],[18,12,192,768],[18,516,264,192],[514,12,144,320],[514,12,272,192]]
theorem q6n11c33_eq : shortlistM 33 sc6 q6n11 = q6n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n11_ok : split4 33 9 sc6 q6n11=true := by
  unfold split4; rw [q6n11c9_eq,q6n11c33_eq]; decide +kernel
def q6n12 : List Nat := [20,136,288,576]
def q6n12c9 : List (List Nat) := [[130,68,48,768],[514,68,48,384],[514,260,48,192]]
theorem q6n12c9_eq : shortlistM 9 sc6 q6n12 = q6n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n12c33 : List (List Nat) := [[18,12,192,768]]
theorem q6n12c33_eq : shortlistM 33 sc6 q6n12 = q6n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n12_ok : split4 33 9 sc6 q6n12=true := by
  unfold split4; rw [q6n12c9_eq,q6n12c33_eq]; decide +kernel
def q6n13 : List Nat := [20,264,160,576]
def q6n13c9 : List (List Nat) := []
theorem q6n13c9_eq : shortlistM 9 sc6 q6n13 = q6n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n13c33 : List (List Nat) := []
theorem q6n13c33_eq : shortlistM 33 sc6 q6n13 = q6n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n13_ok : split4 33 9 sc6 q6n13=true := by
  unfold split4; rw [q6n13c9_eq,q6n13c33_eq]; decide +kernel
def q6n14 : List Nat := [20,520,160,320]
def q6n14c9 : List (List Nat) := [[514,36,80,384],[514,260,48,192]]
theorem q6n14c9_eq : shortlistM 9 sc6 q6n14 = q6n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n14c33 : List (List Nat) := [[514,12,80,384]]
theorem q6n14c33_eq : shortlistM 33 sc6 q6n14 = q6n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n14_ok : split4 33 9 sc6 q6n14=true := by
  unfold split4; rw [q6n14c9_eq,q6n14c33_eq]; decide +kernel
def q6n15 : List Nat := [20,520,288,192]
def q6n15c9 : List (List Nat) := [[18,68,160,768],[130,68,48,768],[514,68,48,384]]
theorem q6n15c9_eq : shortlistM 9 sc6 q6n15 = q6n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n15c33 : List (List Nat) := [[18,12,576,384],[130,12,80,768],[514,12,80,384]]
theorem q6n15c33_eq : shortlistM 33 sc6 q6n15 = q6n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n15_ok : split4 33 9 sc6 q6n15=true := by
  unfold split4; rw [q6n15c9_eq,q6n15c33_eq]; decide +kernel
def q6n16 : List Nat := [36,136,80,768]
def q6n16c9 : List (List Nat) := []
theorem q6n16c9_eq : shortlistM 9 sc6 q6n16 = q6n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n16c33 : List (List Nat) := []
theorem q6n16c33_eq : shortlistM 33 sc6 q6n16 = q6n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n16_ok : split4 33 9 sc6 q6n16=true := by
  unfold split4; rw [q6n16c9_eq,q6n16c33_eq]; decide +kernel
def q6n17 : List Nat := [36,136,272,576]
def q6n17c9 : List (List Nat) := [[34,68,144,768],[130,68,48,768],[514,68,48,384],[514,68,144,288]]
theorem q6n17c9_eq : shortlistM 9 sc6 q6n17 = q6n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n17c33 : List (List Nat) := [[10,68,144,768],[18,68,520,384],[66,12,144,768],[66,260,520,144],[514,68,264,144]]
theorem q6n17c33_eq : shortlistM 33 sc6 q6n17 = q6n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n17_ok : split4 33 9 sc6 q6n17=true := by
  unfold split4; rw [q6n17c9_eq,q6n17c33_eq]; decide +kernel
def q6n18 : List Nat := [36,136,528,320]
def q6n18c9 : List (List Nat) := []
theorem q6n18c9_eq : shortlistM 9 sc6 q6n18 = q6n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n18c33 : List (List Nat) := []
theorem q6n18c33_eq : shortlistM 33 sc6 q6n18 = q6n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n18_ok : split4 33 9 sc6 q6n18=true := by
  unfold split4; rw [q6n18c9_eq,q6n18c33_eq]; decide +kernel
def q6n19 : List Nat := [36,264,80,640]
def q6n19c9 : List (List Nat) := [[18,516,160,320],[34,132,528,320],[66,260,528,160]]
theorem q6n19c9_eq : shortlistM 9 sc6 q6n19 = q6n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n19c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320]]
theorem q6n19c33_eq : shortlistM 33 sc6 q6n19 = q6n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n19_ok : split4 33 9 sc6 q6n19=true := by
  unfold split4; rw [q6n19c9_eq,q6n19c33_eq]; decide +kernel
def q6n20 : List Nat := [36,264,144,576]
def q6n20c9 : List (List Nat) := [[34,68,528,384],[514,68,48,384]]
theorem q6n20c9_eq : shortlistM 9 sc6 q6n20 = q6n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n20c33 : List (List Nat) := [[10,68,528,384],[66,260,136,528],[514,68,136,272]]
theorem q6n20c33_eq : shortlistM 33 sc6 q6n20 = q6n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n20_ok : split4 33 9 sc6 q6n20=true := by
  unfold split4; rw [q6n20c9_eq,q6n20c33_eq]; decide +kernel
def q6n21 : List Nat := [36,264,528,192]
def q6n21c9 : List (List Nat) := [[130,68,48,768]]
theorem q6n21c9_eq : shortlistM 9 sc6 q6n21 = q6n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n21c33 : List (List Nat) := [[130,20,520,320]]
theorem q6n21c33_eq : shortlistM 33 sc6 q6n21 = q6n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n21_ok : split4 33 9 sc6 q6n21=true := by
  unfold split4; rw [q6n21c9_eq,q6n21c33_eq]; decide +kernel
def q6n22 : List Nat := [36,520,80,384]
def q6n22c9 : List (List Nat) := [[18,516,160,320]]
theorem q6n22c9_eq : shortlistM 9 sc6 q6n22 = q6n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n22c33 : List (List Nat) := []
theorem q6n22c33_eq : shortlistM 33 sc6 q6n22 = q6n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n22_ok : split4 33 9 sc6 q6n22=true := by
  unfold split4; rw [q6n22c9_eq,q6n22c33_eq]; decide +kernel
def q6n23 : List Nat := [36,520,144,320]
def q6n23c9 : List (List Nat) := [[34,68,528,384],[66,260,528,160],[514,68,48,384],[514,68,272,160],[514,260,80,160]]
theorem q6n23c9_eq : shortlistM 9 sc6 q6n23 = q6n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n23c33 : List (List Nat) := [[10,68,528,384]]
theorem q6n23c33_eq : shortlistM 33 sc6 q6n23 = q6n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n23_ok : split4 33 9 sc6 q6n23=true := by
  unfold split4; rw [q6n23c9_eq,q6n23c33_eq]; decide +kernel
def q6n24 : List Nat := [36,520,272,192]
def q6n24c9 : List (List Nat) := [[34,68,528,384],[130,68,48,768],[130,68,528,288],[514,68,48,384]]
theorem q6n24c9_eq : shortlistM 9 sc6 q6n24 = q6n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n24c33 : List (List Nat) := [[10,68,528,384],[66,12,528,384],[130,12,80,768],[130,12,528,320],[514,12,80,384]]
theorem q6n24c33_eq : shortlistM 33 sc6 q6n24 = q6n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n24_ok : split4 33 9 sc6 q6n24=true := by
  unfold split4; rw [q6n24c9_eq,q6n24c33_eq]; decide +kernel
def q6n25 : List Nat := [68,40,144,768]
def q6n25c9 : List (List Nat) := [[34,132,272,576],[34,260,528,192],[514,36,272,192]]
theorem q6n25c9_eq : shortlistM 9 sc6 q6n25 = q6n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n25c33 : List (List Nat) := [[10,132,272,576],[10,260,528,192],[18,260,136,576],[66,260,136,528],[514,260,136,80]]
theorem q6n25c33_eq : shortlistM 33 sc6 q6n25 = q6n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n25_ok : split4 33 9 sc6 q6n25=true := by
  unfold split4; rw [q6n25c9_eq,q6n25c33_eq]; decide +kernel
def q6n26 : List Nat := [68,40,272,640]
def q6n26c9 : List (List Nat) := [[34,132,80,768],[34,132,528,320],[34,260,144,576],[34,516,144,320]]
theorem q6n26c9_eq : shortlistM 9 sc6 q6n26 = q6n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n26c33 : List (List Nat) := [[10,132,80,768],[10,132,528,320],[10,260,144,576],[10,516,144,320],[18,132,264,576],[18,132,520,320],[66,132,264,528],[66,260,520,144],[66,516,264,144],[514,132,264,80]]
theorem q6n26c33_eq : shortlistM 33 sc6 q6n26 = q6n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n26_ok : split4 33 9 sc6 q6n26=true := by
  unfold split4; rw [q6n26c9_eq,q6n26c33_eq]; decide +kernel
def q6n27 : List Nat := [68,40,528,384]
def q6n27c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[34,260,144,576],[34,516,144,320],[34,516,272,192],[514,36,144,320],[514,36,272,192]]
theorem q6n27c9_eq : shortlistM 9 sc6 q6n27 = q6n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n27c33 : List (List Nat) := [[10,20,192,768],[10,260,144,576],[10,516,144,320],[10,516,272,192],[18,260,520,192],[18,516,264,192],[514,20,264,192]]
theorem q6n27c33_eq : shortlistM 33 sc6 q6n27 = q6n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n27_ok : split4 33 9 sc6 q6n27=true := by
  unfold split4; rw [q6n27c9_eq,q6n27c33_eq]; decide +kernel
def q6n28 : List Nat := [68,136,48,768]
def q6n28c9 : List (List Nat) := [[18,132,288,576]]
theorem q6n28c9_eq : shortlistM 9 sc6 q6n28 = q6n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n28c33 : List (List Nat) := [[18,132,264,576],[18,260,520,192]]
theorem q6n28c33_eq : shortlistM 33 sc6 q6n28 = q6n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n28_ok : split4 33 9 sc6 q6n28=true := by
  unfold split4; rw [q6n28c9_eq,q6n28c33_eq]; decide +kernel
def q6n29 : List Nat := [68,136,528,288]
def q6n29c9 : List (List Nat) := [[18,36,192,768],[514,260,48,192]]
theorem q6n29c9_eq : shortlistM 9 sc6 q6n29 = q6n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n29c33 : List (List Nat) := [[18,260,520,192]]
theorem q6n29c33_eq : shortlistM 33 sc6 q6n29 = q6n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n29_ok : split4 33 9 sc6 q6n29=true := by
  unfold split4; rw [q6n29c9_eq,q6n29c33_eq]; decide +kernel
def q6n30 : List Nat := [68,264,48,640]
def q6n30c9 : List (List Nat) := [[34,132,528,320]]
theorem q6n30c9_eq : shortlistM 9 sc6 q6n30 = q6n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n30c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[18,260,136,576],[18,516,136,320],[66,260,136,528]]
theorem q6n30c33_eq : shortlistM 33 sc6 q6n30 = q6n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n30_ok : split4 33 9 sc6 q6n30=true := by
  unfold split4; rw [q6n30c9_eq,q6n30c33_eq]; decide +kernel
def q6n31 : List Nat := [68,264,528,160]
def q6n31c9 : List (List Nat) := []
theorem q6n31c9_eq : shortlistM 9 sc6 q6n31 = q6n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n31c33 : List (List Nat) := []
theorem q6n31c33_eq : shortlistM 33 sc6 q6n31 = q6n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n31_ok : split4 33 9 sc6 q6n31=true := by
  unfold split4; rw [q6n31c9_eq,q6n31c33_eq]; decide +kernel
def q6n32 : List Nat := [68,520,48,384]
def q6n32c9 : List (List Nat) := [[18,516,288,192],[34,516,272,192],[514,36,272,192]]
theorem q6n32c9_eq : shortlistM 9 sc6 q6n32 = q6n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n32c33 : List (List Nat) := [[10,516,272,192],[18,260,136,576],[18,516,136,320],[18,516,264,192],[514,12,272,192]]
theorem q6n32c33_eq : shortlistM 33 sc6 q6n32 = q6n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n32_ok : split4 33 9 sc6 q6n32=true := by
  unfold split4; rw [q6n32c9_eq,q6n32c33_eq]; decide +kernel
def q6n33 : List Nat := [68,520,144,288]
def q6n33c9 : List (List Nat) := [[514,36,272,192],[514,260,48,192]]
theorem q6n33c9_eq : shortlistM 9 sc6 q6n33 = q6n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n33c33 : List (List Nat) := [[18,260,136,576],[514,260,136,80]]
theorem q6n33c33_eq : shortlistM 33 sc6 q6n33 = q6n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n33_ok : split4 33 9 sc6 q6n33=true := by
  unfold split4; rw [q6n33c9_eq,q6n33c33_eq]; decide +kernel
def q6n34 : List Nat := [68,520,272,160]
def q6n34c9 : List (List Nat) := []
theorem q6n34c9_eq : shortlistM 9 sc6 q6n34 = q6n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n34c33 : List (List Nat) := []
theorem q6n34c33_eq : shortlistM 33 sc6 q6n34 = q6n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n34_ok : split4 33 9 sc6 q6n34=true := by
  unfold split4; rw [q6n34c9_eq,q6n34c33_eq]; decide +kernel
def q6n35 : List Nat := [132,40,80,768]
def q6n35c9 : List (List Nat) := [[18,68,288,640],[18,516,288,192],[34,68,272,640],[34,516,272,192],[514,20,288,192],[514,36,272,192]]
theorem q6n35c9_eq : shortlistM 9 sc6 q6n35 = q6n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n35c33 : List (List Nat) := [[10,68,272,640],[10,516,272,192],[514,12,272,192]]
theorem q6n35c33_eq : shortlistM 33 sc6 q6n35 = q6n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n35_ok : split4 33 9 sc6 q6n35=true := by
  unfold split4; rw [q6n35c9_eq,q6n35c33_eq]; decide +kernel
def q6n36 : List Nat := [132,40,272,576]
def q6n36c9 : List (List Nat) := [[34,68,144,768],[34,516,80,384],[130,68,48,768],[130,516,80,288],[514,68,48,384],[514,68,144,288]]
theorem q6n36c9_eq : shortlistM 9 sc6 q6n36 = q6n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n36c33 : List (List Nat) := [[10,68,144,768],[10,516,80,384],[130,12,80,768],[130,516,264,80],[514,12,80,384],[514,68,264,144]]
theorem q6n36c33_eq : shortlistM 33 sc6 q6n36 = q6n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n36_ok : split4 33 9 sc6 q6n36=true := by
  unfold split4; rw [q6n36c9_eq,q6n36c33_eq]; decide +kernel
def q6n37 : List Nat := [132,40,528,320]
def q6n37c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[34,68,272,640],[34,260,80,640],[34,516,272,192],[514,36,272,192],[514,260,48,192]]
theorem q6n37c9_eq : shortlistM 9 sc6 q6n37 = q6n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n37c33 : List (List Nat) := [[10,20,192,768],[10,68,272,640],[10,260,80,640],[10,516,272,192],[18,68,264,640],[18,516,264,192],[514,20,264,192]]
theorem q6n37c33_eq : shortlistM 33 sc6 q6n37 = q6n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n37_ok : split4 33 9 sc6 q6n37=true := by
  unfold split4; rw [q6n37c9_eq,q6n37c33_eq]; decide +kernel
def q6n38 : List Nat := [132,264,48,576]
def q6n38c9 : List (List Nat) := []
theorem q6n38c9_eq : shortlistM 9 sc6 q6n38 = q6n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n38c33 : List (List Nat) := [[514,68,136,272]]
theorem q6n38c33_eq : shortlistM 33 sc6 q6n38 = q6n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n38_ok : split4 33 9 sc6 q6n38=true := by
  unfold split4; rw [q6n38c9_eq,q6n38c33_eq]; decide +kernel
def q6n39 : List Nat := [132,520,48,320]
def q6n39c9 : List (List Nat) := [[18,516,288,192],[34,516,272,192],[514,36,272,192],[514,68,272,160],[514,260,80,160]]
theorem q6n39c9_eq : shortlistM 9 sc6 q6n39 = q6n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n39c33 : List (List Nat) := [[10,516,272,192],[18,516,264,192],[514,12,272,192]]
theorem q6n39c33_eq : shortlistM 33 sc6 q6n39 = q6n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n39_ok : split4 33 9 sc6 q6n39=true := by
  unfold split4; rw [q6n39c9_eq,q6n39c33_eq]; decide +kernel
def q6n40 : List Nat := [132,520,80,288]
def q6n40c9 : List (List Nat) := [[18,36,192,768],[18,68,160,768],[34,516,272,192],[130,68,48,768],[514,36,272,192],[514,68,272,160],[514,260,48,192]]
theorem q6n40c9_eq : shortlistM 9 sc6 q6n40 = q6n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n40c33 : List (List Nat) := [[10,516,272,192],[18,12,192,768],[514,12,272,192]]
theorem q6n40c33_eq : shortlistM 33 sc6 q6n40 = q6n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n40_ok : split4 33 9 sc6 q6n40=true := by
  unfold split4; rw [q6n40c9_eq,q6n40c33_eq]; decide +kernel
def q6n41 : List Nat := [260,40,80,640]
def q6n41c9 : List (List Nat) := [[18,516,160,320],[34,132,528,320],[34,516,144,320]]
theorem q6n41c9_eq : shortlistM 9 sc6 q6n41 = q6n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n41c33 : List (List Nat) := [[10,132,528,320],[10,516,144,320],[18,132,520,320]]
theorem q6n41c33_eq : shortlistM 33 sc6 q6n41 = q6n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n41_ok : split4 33 9 sc6 q6n41=true := by
  unfold split4; rw [q6n41c9_eq,q6n41c33_eq]; decide +kernel
def q6n42 : List Nat := [260,40,144,576]
def q6n42c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[514,68,48,384]]
theorem q6n42c9_eq : shortlistM 9 sc6 q6n42 = q6n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n42c33 : List (List Nat) := [[10,68,272,640],[10,68,528,384],[514,68,136,272]]
theorem q6n42c33_eq : shortlistM 33 sc6 q6n42 = q6n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n42_ok : split4 33 9 sc6 q6n42=true := by
  unfold split4; rw [q6n42c9_eq,q6n42c33_eq]; decide +kernel
def q6n43 : List Nat := [260,40,528,192]
def q6n43c9 : List (List Nat) := [[34,20,320,640],[34,68,144,768]]
theorem q6n43c9_eq : shortlistM 9 sc6 q6n43 = q6n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n43c33 : List (List Nat) := [[10,20,320,640],[10,68,144,768]]
theorem q6n43c33_eq : shortlistM 33 sc6 q6n43 = q6n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n43_ok : split4 33 9 sc6 q6n43=true := by
  unfold split4; rw [q6n43c9_eq,q6n43c33_eq]; decide +kernel
def q6n44 : List Nat := [260,136,48,576]
def q6n44c9 : List (List Nat) := [[514,68,144,288]]
theorem q6n44c9_eq : shortlistM 9 sc6 q6n44 = q6n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n44c33 : List (List Nat) := [[514,68,264,144]]
theorem q6n44c33_eq : shortlistM 33 sc6 q6n44 = q6n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n44_ok : split4 33 9 sc6 q6n44=true := by
  unfold split4; rw [q6n44c9_eq,q6n44c33_eq]; decide +kernel
def q6n45 : List Nat := [260,520,48,192]
def q6n45c9 : List (List Nat) := []
theorem q6n45c9_eq : shortlistM 9 sc6 q6n45 = q6n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n45c33 : List (List Nat) := []
theorem q6n45c33_eq : shortlistM 33 sc6 q6n45 = q6n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n45_ok : split4 33 9 sc6 q6n45=true := by
  unfold split4; rw [q6n45c9_eq,q6n45c33_eq]; decide +kernel
def q6n46 : List Nat := [260,520,80,160]
def q6n46c9 : List (List Nat) := [[18,36,320,640]]
theorem q6n46c9_eq : shortlistM 9 sc6 q6n46 = q6n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n46c33 : List (List Nat) := [[18,12,320,640]]
theorem q6n46c33_eq : shortlistM 33 sc6 q6n46 = q6n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n46_ok : split4 33 9 sc6 q6n46=true := by
  unfold split4; rw [q6n46c9_eq,q6n46c33_eq]; decide +kernel
def q6n47 : List Nat := [516,40,80,384]
def q6n47c9 : List (List Nat) := [[18,36,320,640],[18,132,288,576],[34,20,320,640],[34,132,272,576],[130,20,288,576],[130,36,272,576]]
theorem q6n47c9_eq : shortlistM 9 sc6 q6n47 = q6n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n47c33 : List (List Nat) := [[10,20,320,640],[10,132,272,576],[18,12,320,640],[18,132,520,320],[130,12,272,576],[130,20,520,320]]
theorem q6n47c33_eq : shortlistM 33 sc6 q6n47 = q6n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n47_ok : split4 33 9 sc6 q6n47=true := by
  unfold split4; rw [q6n47c9_eq,q6n47c33_eq]; decide +kernel
def q6n48 : List Nat := [516,40,144,320]
def q6n48c9 : List (List Nat) := [[18,36,576,384],[34,20,576,384],[34,68,272,640],[34,68,528,384],[34,260,80,640],[66,36,272,640],[66,36,528,384],[66,260,48,640],[514,36,80,384],[514,68,48,384]]
theorem q6n48c9_eq : shortlistM 9 sc6 q6n48 = q6n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n48c33 : List (List Nat) := [[10,20,576,384],[10,68,272,640],[10,68,528,384],[10,260,80,640]]
theorem q6n48c33_eq : shortlistM 33 sc6 q6n48 = q6n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n48_ok : split4 33 9 sc6 q6n48=true := by
  unfold split4; rw [q6n48c9_eq,q6n48c33_eq]; decide +kernel
def q6n49 : List Nat := [516,40,272,192]
def q6n49c9 : List (List Nat) := [[18,132,288,576],[34,20,576,384],[34,68,528,384],[34,132,80,768],[34,132,528,320],[66,132,48,768],[66,132,528,288],[130,20,288,576],[130,68,48,768],[130,68,528,288],[514,68,48,384],[514,132,48,320],[514,132,80,288]]
theorem q6n49c9_eq : shortlistM 9 sc6 q6n49 = q6n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n49c33 : List (List Nat) := [[10,20,576,384],[10,68,528,384],[10,132,80,768],[10,132,528,320],[18,12,576,384],[18,68,520,384],[18,132,520,320],[66,12,528,384],[66,20,520,384],[130,12,80,768],[130,12,528,320],[130,20,520,320],[514,12,80,384]]
theorem q6n49c33_eq : shortlistM 33 sc6 q6n49 = q6n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n49_ok : split4 33 9 sc6 q6n49=true := by
  unfold split4; rw [q6n49c9_eq,q6n49c33_eq]; decide +kernel
def q6n50 : List Nat := [516,136,48,320]
def q6n50c9 : List (List Nat) := []
theorem q6n50c9_eq : shortlistM 9 sc6 q6n50 = q6n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n50c33 : List (List Nat) := []
theorem q6n50c33_eq : shortlistM 33 sc6 q6n50 = q6n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n50_ok : split4 33 9 sc6 q6n50=true := by
  unfold split4; rw [q6n50c9_eq,q6n50c33_eq]; decide +kernel
def q6n51 : List Nat := [516,136,80,288]
def q6n51c9 : List (List Nat) := [[66,132,48,768],[130,68,48,768],[130,260,48,576]]
theorem q6n51c9_eq : shortlistM 9 sc6 q6n51 = q6n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n51c33 : List (List Nat) := []
theorem q6n51c33_eq : shortlistM 33 sc6 q6n51 = q6n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n51_ok : split4 33 9 sc6 q6n51=true := by
  unfold split4; rw [q6n51c9_eq,q6n51c33_eq]; decide +kernel
def q6n52 : List Nat := [516,264,48,192]
def q6n52c9 : List (List Nat) := [[18,132,288,576],[34,132,528,320],[66,132,528,288],[130,20,288,576],[130,68,528,288]]
theorem q6n52c9_eq : shortlistM 9 sc6 q6n52 = q6n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n52c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[130,12,528,320],[130,20,520,320]]
theorem q6n52c33_eq : shortlistM 33 sc6 q6n52 = q6n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n52_ok : split4 33 9 sc6 q6n52=true := by
  unfold split4; rw [q6n52c9_eq,q6n52c33_eq]; decide +kernel
def q6n53 : List Nat := [516,264,80,160]
def q6n53c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[66,20,288,640],[66,260,48,640],[514,132,48,320]]
theorem q6n53c9_eq : shortlistM 9 sc6 q6n53 = q6n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n53c33 : List (List Nat) := [[10,20,320,640],[18,12,320,640],[18,132,520,320],[130,20,520,320]]
theorem q6n53c33_eq : shortlistM 33 sc6 q6n53 = q6n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac33_eq]; decide +kernel
theorem q6n53_ok : split4 33 9 sc6 q6n53=true := by
  unfold split4; rw [q6n53c9_eq,q6n53c33_eq]; decide +kernel
theorem q6neighbors : (okMatch 4 (domain 3)).filter (looseApart sc6) = [q6n0,q6n1,q6n2,q6n3,q6n4,q6n5,q6n6,q6n7,q6n8,q6n9,q6n10,q6n11,q6n12,q6n13,q6n14,q6n15,q6n16,q6n17,q6n18,q6n19,q6n20,q6n21,q6n22,q6n23,q6n24,q6n25,q6n26,q6n27,q6n28,q6n29,q6n30,q6n31,q6n32,q6n33,q6n34,q6n35,q6n36,q6n37,q6n38,q6n39,q6n40,q6n41,q6n42,q6n43,q6n44,q6n45,q6n46,q6n47,q6n48,q6n49,q6n50,q6n51,q6n52,q6n53] := by rw [opts3_eq]; decide +kernel
theorem q6ok : checkFirst4 33 3 9 sc6=true := by
  unfold checkFirst4; rw [q6neighbors]; simp only [List.all_cons,List.all_nil,q6n0_ok,q6n1_ok,q6n2_ok,q6n3_ok,q6n4_ok,q6n5_ok,q6n6_ok,q6n7_ok,q6n8_ok,q6n9_ok,q6n10_ok,q6n11_ok,q6n12_ok,q6n13_ok,q6n14_ok,q6n15_ok,q6n16_ok,q6n17_ok,q6n18_ok,q6n19_ok,q6n20_ok,q6n21_ok,q6n22_ok,q6n23_ok,q6n24_ok,q6n25_ok,q6n26_ok,q6n27_ok,q6n28_ok,q6n29_ok,q6n30_ok,q6n31_ok,q6n32_ok,q6n33_ok,q6n34_ok,q6n35_ok,q6n36_ok,q6n37_ok,q6n38_ok,q6n39_ok,q6n40_ok,q6n41_ok,q6n42_ok,q6n43_ok,q6n44_ok,q6n45_ok,q6n46_ok,q6n47_ok,q6n48_ok,q6n49_ok,q6n50_ok,q6n51_ok,q6n52_ok,q6n53_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
