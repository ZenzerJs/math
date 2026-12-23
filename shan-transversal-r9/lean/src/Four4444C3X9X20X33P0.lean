import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc0 : List Nat := [129,10,288,576]
def q0ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,68,160,768],[18,68,544,384],[18,132,544,320],[18,260,544,192],[18,516,160,320],[34,20,192,768],[34,20,320,640],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,528,320],[34,260,80,640],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,272,160],[130,20,544,320],[130,36,80,768],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,260,80,544],[130,516,48,320],[258,20,544,192],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,132,48,320],[514,260,48,192],[514,260,80,160]]
theorem q0ac9_eq : (opts9.filter (looseApart sc0)) = q0ac9 := by decide +kernel
def q0ac33 : List (List Nat) := [[18,12,192,768],[18,12,320,640],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,12,144,768],[66,12,272,640],[66,12,528,384],[66,20,136,768],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,12,80,768],[130,12,528,320],[130,20,72,768],[130,20,520,320],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,12,80,640],[258,12,528,192],[258,20,72,640],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,20,264,192],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q0ac33_eq : (opts33.filter (looseApart sc0)) = q0ac33 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [12,48,192,768]
def q0n0c9 : List (List Nat) := [[18,36,320,640],[34,68,272,640],[34,260,80,640],[66,36,272,640],[130,68,272,544],[130,260,80,544],[258,36,80,640]]
theorem q0n0c9_eq : shortlistM 9 sc0 q0n0 = q0n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n0c33 : List (List Nat) := [[18,260,72,640]]
theorem q0n0c33_eq : shortlistM 33 sc0 q0n0 = q0n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n0_ok : split4 33 9 sc0 q0n0=true := by
  unfold split4; rw [q0n0c9_eq,q0n0c33_eq]; decide +kernel
def q0n1 : List Nat := [12,48,320,640]
def q0n1c9 : List (List Nat) := [[18,36,192,768],[258,36,528,192]]
theorem q0n1c9_eq : shortlistM 9 sc0 q0n1 = q0n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n1c33 : List (List Nat) := []
theorem q0n1c33_eq : shortlistM 33 sc0 q0n1 = q0n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n1_ok : split4 33 9 sc0 q0n1=true := by
  unfold split4; rw [q0n1c9_eq,q0n1c33_eq]; decide +kernel
def q0n2 : List Nat := [12,80,160,768]
def q0n2c9 : List (List Nat) := [[18,68,544,384],[34,68,528,384],[66,36,528,384],[66,516,48,384],[130,36,528,320],[130,516,48,320],[514,68,48,384]]
theorem q0n2c9_eq : shortlistM 9 sc0 q0n2 = q0n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n2c33 : List (List Nat) := [[18,516,72,384]]
theorem q0n2c33_eq : shortlistM 33 sc0 q0n2 = q0n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n2_ok : split4 33 9 sc0 q0n2=true := by
  unfold split4; rw [q0n2c9_eq,q0n2c33_eq]; decide +kernel
def q0n3 : List Nat := [12,80,544,384]
def q0n3c9 : List (List Nat) := [[18,68,160,768],[514,68,272,160]]
theorem q0n3c9_eq : shortlistM 9 sc0 q0n3 = q0n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n3c33 : List (List Nat) := [[18,132,72,768],[514,68,264,144],[514,132,72,272],[514,260,72,144]]
theorem q0n3c33_eq : shortlistM 33 sc0 q0n3 = q0n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n3_ok : split4 33 9 sc0 q0n3=true := by
  unfold split4; rw [q0n3c9_eq,q0n3c33_eq]; decide +kernel
def q0n4 : List Nat := [12,144,544,320]
def q0n4c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[66,36,272,640],[66,36,528,384],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,528,160],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160]]
theorem q0n4c9_eq : shortlistM 9 sc0 q0n4 = q0n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n4c33 : List (List Nat) := [[258,68,136,528],[514,68,136,272]]
theorem q0n4c33_eq : shortlistM 33 sc0 q0n4 = q0n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n4_ok : split4 33 9 sc0 q0n4=true := by
  unfold split4; rw [q0n4c9_eq,q0n4c33_eq]; decide +kernel
def q0n5 : List Nat := [12,272,544,192]
def q0n5c9 : List (List Nat) := [[34,68,144,768],[66,36,144,768],[130,36,80,768],[130,68,48,768]]
theorem q0n5c9_eq : shortlistM 9 sc0 q0n5 = q0n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n5c33 : List (List Nat) := [[130,20,72,768]]
theorem q0n5c33_eq : shortlistM 33 sc0 q0n5 = q0n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n5_ok : split4 33 9 sc0 q0n5=true := by
  unfold split4; rw [q0n5c9_eq,q0n5c33_eq]; decide +kernel
def q0n6 : List Nat := [12,528,160,320]
def q0n6c9 : List (List Nat) := [[34,68,144,768],[66,36,144,768],[130,36,80,768],[130,68,48,768]]
theorem q0n6c9_eq : shortlistM 9 sc0 q0n6 = q0n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n6c33 : List (List Nat) := []
theorem q0n6c33_eq : shortlistM 33 sc0 q0n6 = q0n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n6_ok : split4 33 9 sc0 q0n6=true := by
  unfold split4; rw [q0n6c9_eq,q0n6c33_eq]; decide +kernel
def q0n7 : List Nat := [20,40,192,768]
def q0n7c9 : List (List Nat) := [[130,260,80,544]]
theorem q0n7c9_eq : shortlistM 9 sc0 q0n7 = q0n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n7c33 : List (List Nat) := []
theorem q0n7c33_eq : shortlistM 33 sc0 q0n7 = q0n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n7_ok : split4 33 9 sc0 q0n7=true := by
  unfold split4; rw [q0n7c9_eq,q0n7c33_eq]; decide +kernel
def q0n8 : List Nat := [20,40,320,640]
def q0n8c9 : List (List Nat) := [[258,36,528,192],[258,516,48,192]]
theorem q0n8c9_eq : shortlistM 9 sc0 q0n8 = q0n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n8c33 : List (List Nat) := [[18,516,264,192],[258,12,528,192]]
theorem q0n8c33_eq : shortlistM 33 sc0 q0n8 = q0n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n8_ok : split4 33 9 sc0 q0n8=true := by
  unfold split4; rw [q0n8c9_eq,q0n8c33_eq]; decide +kernel
def q0n9 : List Nat := [20,72,160,768]
def q0n9c9 : List (List Nat) := [[130,516,48,320]]
theorem q0n9c9_eq : shortlistM 9 sc0 q0n9 = q0n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n9c33 : List (List Nat) := [[18,516,136,320]]
theorem q0n9c33_eq : shortlistM 33 sc0 q0n9 = q0n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n9_ok : split4 33 9 sc0 q0n9=true := by
  unfold split4; rw [q0n9c9_eq,q0n9c33_eq]; decide +kernel
def q0n10 : List Nat := [20,72,544,384]
def q0n10c9 : List (List Nat) := [[514,68,272,160],[514,260,80,160]]
theorem q0n10c9_eq : shortlistM 9 sc0 q0n10 = q0n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n10c33 : List (List Nat) := [[18,132,520,320],[18,260,520,192],[66,132,520,272],[130,68,520,272],[130,260,520,80],[258,132,520,80],[514,12,272,192],[514,68,136,272],[514,132,264,80],[514,260,136,80]]
theorem q0n10c33_eq : shortlistM 33 sc0 q0n10 = q0n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n10_ok : split4 33 9 sc0 q0n10=true := by
  unfold split4; rw [q0n10c9_eq,q0n10c33_eq]; decide +kernel
def q0n11 : List Nat := [20,136,544,320]
def q0n11c9 : List (List Nat) := []
theorem q0n11c9_eq : shortlistM 9 sc0 q0n11 = q0n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n11c33 : List (List Nat) := [[18,260,520,192],[18,516,264,192],[66,260,520,144],[66,516,264,144],[258,68,520,144],[258,516,72,144],[514,68,264,144],[514,260,72,144]]
theorem q0n11c33_eq : shortlistM 33 sc0 q0n11 = q0n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n11_ok : split4 33 9 sc0 q0n11=true := by
  unfold split4; rw [q0n11c9_eq,q0n11c33_eq]; decide +kernel
def q0n12 : List Nat := [20,264,544,192]
def q0n12c9 : List (List Nat) := []
theorem q0n12c9_eq : shortlistM 9 sc0 q0n12 = q0n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n12c33 : List (List Nat) := []
theorem q0n12c33_eq : shortlistM 33 sc0 q0n12 = q0n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n12_ok : split4 33 9 sc0 q0n12=true := by
  unfold split4; rw [q0n12c9_eq,q0n12c33_eq]; decide +kernel
def q0n13 : List Nat := [20,520,160,320]
def q0n13c9 : List (List Nat) := []
theorem q0n13c9_eq : shortlistM 9 sc0 q0n13 = q0n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n13c33 : List (List Nat) := []
theorem q0n13c33_eq : shortlistM 33 sc0 q0n13 = q0n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n13_ok : split4 33 9 sc0 q0n13=true := by
  unfold split4; rw [q0n13c9_eq,q0n13c33_eq]; decide +kernel
def q0n14 : List Nat := [36,72,144,768]
def q0n14c9 : List (List Nat) := [[514,68,272,160]]
theorem q0n14c9_eq : shortlistM 9 sc0 q0n14 = q0n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n14c33 : List (List Nat) := [[514,12,272,192],[514,68,136,272]]
theorem q0n14c33_eq : shortlistM 33 sc0 q0n14 = q0n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n14_ok : split4 33 9 sc0 q0n14=true := by
  unfold split4; rw [q0n14c9_eq,q0n14c33_eq]; decide +kernel
def q0n15 : List Nat := [36,72,272,640]
def q0n15c9 : List (List Nat) := []
theorem q0n15c9_eq : shortlistM 9 sc0 q0n15 = q0n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n15c33 : List (List Nat) := [[18,12,192,768]]
theorem q0n15c33_eq : shortlistM 33 sc0 q0n15 = q0n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n15_ok : split4 33 9 sc0 q0n15=true := by
  unfold split4; rw [q0n15c9_eq,q0n15c33_eq]; decide +kernel
def q0n16 : List Nat := [36,72,528,384]
def q0n16c9 : List (List Nat) := [[18,68,160,768],[514,68,272,160]]
theorem q0n16c9_eq : shortlistM 9 sc0 q0n16 = q0n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n16c33 : List (List Nat) := []
theorem q0n16c33_eq : shortlistM 33 sc0 q0n16 = q0n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n16_ok : split4 33 9 sc0 q0n16=true := by
  unfold split4; rw [q0n16c9_eq,q0n16c33_eq]; decide +kernel
def q0n17 : List Nat := [36,136,80,768]
def q0n17c9 : List (List Nat) := [[18,260,544,192],[18,516,160,320]]
theorem q0n17c9_eq : shortlistM 9 sc0 q0n17 = q0n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n17c33 : List (List Nat) := [[18,516,264,192]]
theorem q0n17c33_eq : shortlistM 33 sc0 q0n17 = q0n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n17_ok : split4 33 9 sc0 q0n17=true := by
  unfold split4; rw [q0n17c9_eq,q0n17c33_eq]; decide +kernel
def q0n18 : List Nat := [36,136,528,320]
def q0n18c9 : List (List Nat) := [[18,68,160,768],[34,68,144,768],[66,20,160,768]]
theorem q0n18c9_eq : shortlistM 9 sc0 q0n18 = q0n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n18c33 : List (List Nat) := [[18,68,264,640],[66,12,144,768],[66,20,264,640],[66,516,264,144],[514,68,264,144]]
theorem q0n18c33_eq : shortlistM 33 sc0 q0n18 = q0n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n18_ok : split4 33 9 sc0 q0n18=true := by
  unfold split4; rw [q0n18c9_eq,q0n18c33_eq]; decide +kernel
def q0n19 : List Nat := [36,264,80,640]
def q0n19c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320]]
theorem q0n19c9_eq : shortlistM 9 sc0 q0n19 = q0n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n19c33 : List (List Nat) := [[18,12,192,768]]
theorem q0n19c33_eq : shortlistM 33 sc0 q0n19 = q0n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n19_ok : split4 33 9 sc0 q0n19=true := by
  unfold split4; rw [q0n19c9_eq,q0n19c33_eq]; decide +kernel
def q0n20 : List Nat := [36,264,528,192]
def q0n20c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640]]
theorem q0n20c9_eq : shortlistM 9 sc0 q0n20 = q0n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n20c33 : List (List Nat) := [[18,12,320,640],[66,12,272,640]]
theorem q0n20c33_eq : shortlistM 33 sc0 q0n20 = q0n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n20_ok : split4 33 9 sc0 q0n20=true := by
  unfold split4; rw [q0n20c9_eq,q0n20c33_eq]; decide +kernel
def q0n21 : List Nat := [36,520,80,384]
def q0n21c9 : List (List Nat) := [[18,68,160,768],[18,132,544,320],[66,132,272,544],[514,68,272,160]]
theorem q0n21c9_eq : shortlistM 9 sc0 q0n21 = q0n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n21c33 : List (List Nat) := [[18,132,72,768],[514,132,72,272]]
theorem q0n21c33_eq : shortlistM 33 sc0 q0n21 = q0n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n21_ok : split4 33 9 sc0 q0n21=true := by
  unfold split4; rw [q0n21c9_eq,q0n21c33_eq]; decide +kernel
def q0n22 : List Nat := [36,520,144,320]
def q0n22c9 : List (List Nat) := [[34,68,272,640],[66,132,272,544],[514,68,272,160]]
theorem q0n22c9_eq : shortlistM 9 sc0 q0n22 = q0n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n22c33 : List (List Nat) := [[66,12,272,640],[514,68,136,272]]
theorem q0n22c33_eq : shortlistM 33 sc0 q0n22 = q0n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n22_ok : split4 33 9 sc0 q0n22=true := by
  unfold split4; rw [q0n22c9_eq,q0n22c33_eq]; decide +kernel
def q0n23 : List Nat := [36,520,272,192]
def q0n23c9 : List (List Nat) := []
theorem q0n23c9_eq : shortlistM 9 sc0 q0n23 = q0n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n23c33 : List (List Nat) := []
theorem q0n23c33_eq : shortlistM 33 sc0 q0n23 = q0n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n23_ok : split4 33 9 sc0 q0n23=true := by
  unfold split4; rw [q0n23c9_eq,q0n23c33_eq]; decide +kernel
def q0n24 : List Nat := [68,40,144,768]
def q0n24c9 : List (List Nat) := [[258,36,528,192]]
theorem q0n24c9_eq : shortlistM 9 sc0 q0n24 = q0n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n24c33 : List (List Nat) := [[258,12,528,192]]
theorem q0n24c33_eq : shortlistM 33 sc0 q0n24 = q0n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n24_ok : split4 33 9 sc0 q0n24=true := by
  unfold split4; rw [q0n24c9_eq,q0n24c33_eq]; decide +kernel
def q0n25 : List Nat := [68,40,272,640]
def q0n25c9 : List (List Nat) := [[18,36,192,768],[258,36,528,192]]
theorem q0n25c9_eq : shortlistM 9 sc0 q0n25 = q0n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n25c33 : List (List Nat) := [[18,12,192,768],[258,12,528,192]]
theorem q0n25c33_eq : shortlistM 33 sc0 q0n25 = q0n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n25_ok : split4 33 9 sc0 q0n25=true := by
  unfold split4; rw [q0n25c9_eq,q0n25c33_eq]; decide +kernel
def q0n26 : List Nat := [68,40,528,384]
def q0n26c9 : List (List Nat) := []
theorem q0n26c9_eq : shortlistM 9 sc0 q0n26 = q0n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n26c33 : List (List Nat) := []
theorem q0n26c33_eq : shortlistM 33 sc0 q0n26 = q0n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n26_ok : split4 33 9 sc0 q0n26=true := by
  unfold split4; rw [q0n26c9_eq,q0n26c33_eq]; decide +kernel
def q0n27 : List Nat := [68,136,48,768]
def q0n27c9 : List (List Nat) := [[18,260,544,192],[18,516,160,320]]
theorem q0n27c9_eq : shortlistM 9 sc0 q0n27 = q0n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n27c33 : List (List Nat) := [[18,260,520,192]]
theorem q0n27c33_eq : shortlistM 33 sc0 q0n27 = q0n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n27_ok : split4 33 9 sc0 q0n27=true := by
  unfold split4; rw [q0n27c9_eq,q0n27c33_eq]; decide +kernel
def q0n28 : List Nat := [68,136,272,544]
def q0n28c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[66,36,144,768]]
theorem q0n28c9_eq : shortlistM 9 sc0 q0n28 = q0n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n28c33 : List (List Nat) := [[18,12,192,768],[18,260,520,192],[66,12,144,768],[66,20,520,384],[66,260,520,144],[258,20,520,192]]
theorem q0n28c33_eq : shortlistM 33 sc0 q0n28 = q0n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n28_ok : split4 33 9 sc0 q0n28=true := by
  unfold split4; rw [q0n28c9_eq,q0n28c33_eq]; decide +kernel
def q0n29 : List Nat := [68,264,48,640]
def q0n29c9 : List (List Nat) := [[18,36,192,768],[18,132,544,320],[34,132,528,320],[258,36,528,192]]
theorem q0n29c9_eq : shortlistM 9 sc0 q0n29 = q0n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n29c33 : List (List Nat) := [[18,12,192,768],[18,132,520,320],[258,12,528,192]]
theorem q0n29c33_eq : shortlistM 33 sc0 q0n29 = q0n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n29_ok : split4 33 9 sc0 q0n29=true := by
  unfold split4; rw [q0n29c9_eq,q0n29c33_eq]; decide +kernel
def q0n30 : List Nat := [68,264,144,544]
def q0n30c9 : List (List Nat) := [[34,132,528,320],[66,36,528,384],[258,36,528,192]]
theorem q0n30c9_eq : shortlistM 9 sc0 q0n30 = q0n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n30c33 : List (List Nat) := [[66,12,528,384],[258,12,528,192]]
theorem q0n30c33_eq : shortlistM 33 sc0 q0n30 = q0n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n30_ok : split4 33 9 sc0 q0n30=true := by
  unfold split4; rw [q0n30c9_eq,q0n30c33_eq]; decide +kernel
def q0n31 : List Nat := [68,264,528,160]
def q0n31c9 : List (List Nat) := []
theorem q0n31c9_eq : shortlistM 9 sc0 q0n31 = q0n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n31c33 : List (List Nat) := []
theorem q0n31c33_eq : shortlistM 33 sc0 q0n31 = q0n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n31_ok : split4 33 9 sc0 q0n31=true := by
  unfold split4; rw [q0n31c9_eq,q0n31c33_eq]; decide +kernel
def q0n32 : List Nat := [68,520,48,384]
def q0n32c9 : List (List Nat) := [[18,132,544,320],[66,132,272,544]]
theorem q0n32c9_eq : shortlistM 9 sc0 q0n32 = q0n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n32c33 : List (List Nat) := [[18,132,72,768]]
theorem q0n32c33_eq : shortlistM 33 sc0 q0n32 = q0n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n32_ok : split4 33 9 sc0 q0n32=true := by
  unfold split4; rw [q0n32c9_eq,q0n32c33_eq]; decide +kernel
def q0n33 : List Nat := [68,520,272,160]
def q0n33c9 : List (List Nat) := [[66,20,544,384],[66,36,528,384]]
theorem q0n33c9_eq : shortlistM 9 sc0 q0n33 = q0n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n33c33 : List (List Nat) := [[66,12,528,384]]
theorem q0n33c33_eq : shortlistM 33 sc0 q0n33 = q0n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n33_ok : split4 33 9 sc0 q0n33=true := by
  unfold split4; rw [q0n33c9_eq,q0n33c33_eq]; decide +kernel
def q0n34 : List Nat := [132,40,80,768]
def q0n34c9 : List (List Nat) := [[18,260,544,192],[18,516,160,320],[130,516,48,320]]
theorem q0n34c9_eq : shortlistM 9 sc0 q0n34 = q0n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n34c33 : List (List Nat) := [[18,516,264,192]]
theorem q0n34c33_eq : shortlistM 33 sc0 q0n34 = q0n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n34_ok : split4 33 9 sc0 q0n34=true := by
  unfold split4; rw [q0n34c9_eq,q0n34c33_eq]; decide +kernel
def q0n35 : List Nat := [132,40,528,320]
def q0n35c9 : List (List Nat) := []
theorem q0n35c9_eq : shortlistM 9 sc0 q0n35 = q0n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n35c33 : List (List Nat) := [[18,68,264,640],[130,516,264,80]]
theorem q0n35c33_eq : shortlistM 33 sc0 q0n35 = q0n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n35_ok : split4 33 9 sc0 q0n35=true := by
  unfold split4; rw [q0n35c9_eq,q0n35c33_eq]; decide +kernel
def q0n36 : List Nat := [132,72,48,768]
def q0n36c9 : List (List Nat) := [[18,260,544,192],[18,516,160,320],[130,260,80,544]]
theorem q0n36c9_eq : shortlistM 9 sc0 q0n36 = q0n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n36c33 : List (List Nat) := [[18,260,520,192],[130,260,520,80]]
theorem q0n36c33_eq : shortlistM 33 sc0 q0n36 = q0n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n36_ok : split4 33 9 sc0 q0n36=true := by
  unfold split4; rw [q0n36c9_eq,q0n36c33_eq]; decide +kernel
def q0n37 : List Nat := [132,72,272,544]
def q0n37c9 : List (List Nat) := []
theorem q0n37c9_eq : shortlistM 9 sc0 q0n37 = q0n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n37c33 : List (List Nat) := [[18,68,520,384],[18,260,520,192],[130,20,520,320],[130,260,520,80]]
theorem q0n37c33_eq : shortlistM 33 sc0 q0n37 = q0n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n37_ok : split4 33 9 sc0 q0n37=true := by
  unfold split4; rw [q0n37c9_eq,q0n37c33_eq]; decide +kernel
def q0n38 : List Nat := [132,264,80,544]
def q0n38c9 : List (List Nat) := []
theorem q0n38c9_eq : shortlistM 9 sc0 q0n38 = q0n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n38c33 : List (List Nat) := [[18,516,72,384]]
theorem q0n38c33_eq : shortlistM 33 sc0 q0n38 = q0n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n38_ok : split4 33 9 sc0 q0n38=true := by
  unfold split4; rw [q0n38c9_eq,q0n38c33_eq]; decide +kernel
def q0n39 : List Nat := [132,520,48,320]
def q0n39c9 : List (List Nat) := []
theorem q0n39c9_eq : shortlistM 9 sc0 q0n39 = q0n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n39c33 : List (List Nat) := [[18,260,72,640]]
theorem q0n39c33_eq : shortlistM 33 sc0 q0n39 = q0n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n39_ok : split4 33 9 sc0 q0n39=true := by
  unfold split4; rw [q0n39c9_eq,q0n39c33_eq]; decide +kernel
def q0n40 : List Nat := [260,40,80,640]
def q0n40c9 : List (List Nat) := [[18,36,192,768],[18,132,544,320],[258,516,48,192],[514,132,48,320]]
theorem q0n40c9_eq : shortlistM 9 sc0 q0n40 = q0n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n40c33 : List (List Nat) := [[18,12,192,768],[18,516,264,192]]
theorem q0n40c33_eq : shortlistM 33 sc0 q0n40 = q0n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n40_ok : split4 33 9 sc0 q0n40=true := by
  unfold split4; rw [q0n40c9_eq,q0n40c33_eq]; decide +kernel
def q0n41 : List Nat := [260,40,528,192]
def q0n41c9 : List (List Nat) := []
theorem q0n41c9_eq : shortlistM 9 sc0 q0n41 = q0n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n41c33 : List (List Nat) := []
theorem q0n41c33_eq : shortlistM 33 sc0 q0n41 = q0n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n41_ok : split4 33 9 sc0 q0n41=true := by
  unfold split4; rw [q0n41c9_eq,q0n41c33_eq]; decide +kernel
def q0n42 : List Nat := [260,72,48,640]
def q0n42c9 : List (List Nat) := [[18,36,192,768],[18,132,544,320]]
theorem q0n42c9_eq : shortlistM 9 sc0 q0n42 = q0n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n42c33 : List (List Nat) := [[18,12,192,768],[18,132,520,320]]
theorem q0n42c33_eq : shortlistM 33 sc0 q0n42 = q0n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n42_ok : split4 33 9 sc0 q0n42=true := by
  unfold split4; rw [q0n42c9_eq,q0n42c33_eq]; decide +kernel
def q0n43 : List Nat := [260,72,144,544]
def q0n43c9 : List (List Nat) := [[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,132,48,320]]
theorem q0n43c9_eq : shortlistM 9 sc0 q0n43 = q0n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n43c33 : List (List Nat) := [[514,12,80,384],[514,12,272,192],[514,20,136,320],[514,68,136,272]]
theorem q0n43c33_eq : shortlistM 33 sc0 q0n43 = q0n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n43_ok : split4 33 9 sc0 q0n43=true := by
  unfold split4; rw [q0n43c9_eq,q0n43c33_eq]; decide +kernel
def q0n44 : List Nat := [260,72,528,160]
def q0n44c9 : List (List Nat) := []
theorem q0n44c9_eq : shortlistM 9 sc0 q0n44 = q0n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n44c33 : List (List Nat) := []
theorem q0n44c33_eq : shortlistM 33 sc0 q0n44 = q0n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n44_ok : split4 33 9 sc0 q0n44=true := by
  unfold split4; rw [q0n44c9_eq,q0n44c33_eq]; decide +kernel
def q0n45 : List Nat := [260,136,80,544]
def q0n45c9 : List (List Nat) := [[18,36,192,768]]
theorem q0n45c9_eq : shortlistM 9 sc0 q0n45 = q0n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n45c33 : List (List Nat) := [[18,12,192,768],[18,132,72,768],[18,516,72,384],[18,516,264,192],[514,20,72,384],[514,20,264,192]]
theorem q0n45c33_eq : shortlistM 33 sc0 q0n45 = q0n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n45_ok : split4 33 9 sc0 q0n45=true := by
  unfold split4; rw [q0n45c9_eq,q0n45c33_eq]; decide +kernel
def q0n46 : List Nat := [260,520,48,192]
def q0n46c9 : List (List Nat) := [[18,132,544,320],[66,132,272,544]]
theorem q0n46c9_eq : shortlistM 9 sc0 q0n46 = q0n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n46c33 : List (List Nat) := [[18,132,72,768]]
theorem q0n46c33_eq : shortlistM 33 sc0 q0n46 = q0n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n46_ok : split4 33 9 sc0 q0n46=true := by
  unfold split4; rw [q0n46c9_eq,q0n46c33_eq]; decide +kernel
def q0n47 : List Nat := [260,520,80,160]
def q0n47c9 : List (List Nat) := [[18,68,544,384],[18,132,544,320],[66,20,544,384],[66,132,48,768],[66,516,48,384],[514,68,48,384],[514,132,48,320]]
theorem q0n47c9_eq : shortlistM 9 sc0 q0n47 = q0n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n47c33 : List (List Nat) := [[18,132,72,768],[18,516,72,384],[514,20,72,384]]
theorem q0n47c33_eq : shortlistM 33 sc0 q0n47 = q0n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n47_ok : split4 33 9 sc0 q0n47=true := by
  unfold split4; rw [q0n47c9_eq,q0n47c33_eq]; decide +kernel
def q0n48 : List Nat := [516,40,80,384]
def q0n48c9 : List (List Nat) := [[18,68,160,768],[18,132,544,320]]
theorem q0n48c9_eq : shortlistM 9 sc0 q0n48 = q0n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n48c33 : List (List Nat) := [[18,132,72,768]]
theorem q0n48c33_eq : shortlistM 33 sc0 q0n48 = q0n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n48_ok : split4 33 9 sc0 q0n48=true := by
  unfold split4; rw [q0n48c9_eq,q0n48c33_eq]; decide +kernel
def q0n49 : List Nat := [516,40,144,320]
def q0n49c9 : List (List Nat) := [[258,36,80,640],[258,68,48,640],[258,68,528,160],[258,132,80,544]]
theorem q0n49c9_eq : shortlistM 9 sc0 q0n49 = q0n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n49c33 : List (List Nat) := [[258,12,80,640],[258,68,136,528]]
theorem q0n49c33_eq : shortlistM 33 sc0 q0n49 = q0n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n49_ok : split4 33 9 sc0 q0n49=true := by
  unfold split4; rw [q0n49c9_eq,q0n49c33_eq]; decide +kernel
def q0n50 : List Nat := [516,40,272,192]
def q0n50c9 : List (List Nat) := []
theorem q0n50c9_eq : shortlistM 9 sc0 q0n50 = q0n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n50c33 : List (List Nat) := []
theorem q0n50c33_eq : shortlistM 33 sc0 q0n50 = q0n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n50_ok : split4 33 9 sc0 q0n50=true := by
  unfold split4; rw [q0n50c9_eq,q0n50c33_eq]; decide +kernel
def q0n51 : List Nat := [516,72,48,384]
def q0n51c9 : List (List Nat) := [[18,68,160,768],[18,132,544,320],[258,132,80,544],[514,260,80,160]]
theorem q0n51c9_eq : shortlistM 9 sc0 q0n51 = q0n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n51c33 : List (List Nat) := [[18,132,520,320],[258,132,520,80]]
theorem q0n51c33_eq : shortlistM 33 sc0 q0n51 = q0n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n51_ok : split4 33 9 sc0 q0n51=true := by
  unfold split4; rw [q0n51c9_eq,q0n51c33_eq]; decide +kernel
def q0n52 : List Nat := [516,72,272,160]
def q0n52c9 : List (List Nat) := []
theorem q0n52c9_eq : shortlistM 9 sc0 q0n52 = q0n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n52c33 : List (List Nat) := []
theorem q0n52c33_eq : shortlistM 33 sc0 q0n52 = q0n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n52_ok : split4 33 9 sc0 q0n52=true := by
  unfold split4; rw [q0n52c9_eq,q0n52c33_eq]; decide +kernel
def q0n53 : List Nat := [516,136,48,320]
def q0n53c9 : List (List Nat) := [[18,68,160,768]]
theorem q0n53c9_eq : shortlistM 9 sc0 q0n53 = q0n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n53c33 : List (List Nat) := [[18,132,72,768],[18,260,72,640],[258,20,72,640]]
theorem q0n53c33_eq : shortlistM 33 sc0 q0n53 = q0n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n53_ok : split4 33 9 sc0 q0n53=true := by
  unfold split4; rw [q0n53c9_eq,q0n53c33_eq]; decide +kernel
def q0n54 : List Nat := [516,264,48,192]
def q0n54c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,20,320,640],[34,132,80,768],[34,260,80,640],[258,36,80,640],[258,132,80,544]]
theorem q0n54c9_eq : shortlistM 9 sc0 q0n54 = q0n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n54c33 : List (List Nat) := [[18,12,320,640],[18,132,72,768],[18,260,72,640],[258,12,80,640],[258,20,72,640]]
theorem q0n54c33_eq : shortlistM 33 sc0 q0n54 = q0n54c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n54_ok : split4 33 9 sc0 q0n54=true := by
  unfold split4; rw [q0n54c9_eq,q0n54c33_eq]; decide +kernel
def q0n55 : List Nat := [516,264,80,160]
def q0n55c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320]]
theorem q0n55c9_eq : shortlistM 9 sc0 q0n55 = q0n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n55c33 : List (List Nat) := [[18,132,72,768]]
theorem q0n55c33_eq : shortlistM 33 sc0 q0n55 = q0n55c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac33_eq]; decide +kernel
theorem q0n55_ok : split4 33 9 sc0 q0n55=true := by
  unfold split4; rw [q0n55c9_eq,q0n55c33_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 3)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19,q0n20,q0n21,q0n22,q0n23,q0n24,q0n25,q0n26,q0n27,q0n28,q0n29,q0n30,q0n31,q0n32,q0n33,q0n34,q0n35,q0n36,q0n37,q0n38,q0n39,q0n40,q0n41,q0n42,q0n43,q0n44,q0n45,q0n46,q0n47,q0n48,q0n49,q0n50,q0n51,q0n52,q0n53,q0n54,q0n55] := by rw [opts3_eq]; decide +kernel
theorem q0ok : checkFirst4 33 3 9 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,q0n20_ok,q0n21_ok,q0n22_ok,q0n23_ok,q0n24_ok,q0n25_ok,q0n26_ok,q0n27_ok,q0n28_ok,q0n29_ok,q0n30_ok,q0n31_ok,q0n32_ok,q0n33_ok,q0n34_ok,q0n35_ok,q0n36_ok,q0n37_ok,q0n38_ok,q0n39_ok,q0n40_ok,q0n41_ok,q0n42_ok,q0n43_ok,q0n44_ok,q0n45_ok,q0n46_ok,q0n47_ok,q0n48_ok,q0n49_ok,q0n50_ok,q0n51_ok,q0n52_ok,q0n53_ok,q0n54_ok,q0n55_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
