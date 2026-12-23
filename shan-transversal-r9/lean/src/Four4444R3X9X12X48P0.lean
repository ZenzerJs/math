import Four4444R3X9X12X48Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X48
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc0 : List Nat := [65,130,12,768]
def q0ac9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,96,640],[18,260,160,576],[18,260,544,192],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[258,20,96,640],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,132,528,96],[258,516,48,192],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,132,272,96],[514,260,48,192],[514,260,80,160],[514,260,144,96]]
theorem q0ac9_eq : (opts9.filter (looseApart sc0)) = q0ac9 := by decide +kernel
def q0ac3 : List (List Nat) := [[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,160,576],[20,264,544,192],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[132,264,528,96],[132,520,48,320],[132,520,80,288],[132,520,272,96],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,136,80,544],[260,136,528,96],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,136,272,96],[516,264,48,192],[516,264,80,160],[516,264,144,96]]
theorem q0ac3_eq : (opts3.filter (looseApart sc0)) = q0ac3 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [33,18,320,640]
def q0n0c9 : List (List Nat) := [[66,132,528,288],[258,68,528,160],[258,132,48,576],[258,132,528,96],[514,68,48,384],[514,68,144,288],[514,132,80,288]]
theorem q0n0c9_eq : shortlistM 9 sc0 q0n0 = q0n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n0c3 : List (List Nat) := [[68,136,528,288],[68,264,528,160],[68,520,48,384],[68,520,144,288],[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,80,288]]
theorem q0n0c3_eq : shortlistM 3 sc0 q0n0 = q0n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n0_ok : split4 9 3 sc0 q0n0=true := by
  unfold split4; rw [q0n0c3_eq,q0n0c9_eq]; decide +kernel
def q0n1 : List Nat := [33,18,576,384]
def q0n1c9 : List (List Nat) := [[66,132,272,544],[258,68,48,640],[258,68,144,544],[258,132,80,544],[514,68,272,160],[514,132,48,320],[514,132,272,96]]
theorem q0n1c9_eq : shortlistM 9 sc0 q0n1 = q0n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n1c3 : List (List Nat) := [[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,272,160],[132,72,272,544],[132,264,80,544],[132,520,48,320],[132,520,272,96]]
theorem q0n1c3_eq : shortlistM 3 sc0 q0n1 = q0n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n1_ok : split4 9 3 sc0 q0n1=true := by
  unfold split4; rw [q0n1c3_eq,q0n1c9_eq]; decide +kernel
def q0n2 : List Nat := [33,66,272,640]
def q0n2c9 : List (List Nat) := [[18,68,544,384],[258,68,144,544],[514,68,48,384],[514,68,144,288]]
theorem q0n2c9_eq : shortlistM 9 sc0 q0n2 = q0n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n2c3 : List (List Nat) := [[68,136,528,288],[68,264,144,544],[68,520,48,384],[68,520,144,288]]
theorem q0n2c3_eq : shortlistM 3 sc0 q0n2 = q0n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n2_ok : split4 9 3 sc0 q0n2=true := by
  unfold split4; rw [q0n2c3_eq,q0n2c9_eq]; decide +kernel
def q0n3 : List Nat := [33,66,528,384]
def q0n3c9 : List (List Nat) := [[18,68,288,640],[258,68,48,640],[258,68,144,544],[514,68,144,288]]
theorem q0n3c9_eq : shortlistM 9 sc0 q0n3 = q0n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n3c3 : List (List Nat) := [[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,144,288]]
theorem q0n3c3_eq : shortlistM 3 sc0 q0n3 = q0n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n3_ok : split4 9 3 sc0 q0n3=true := by
  unfold split4; rw [q0n3c3_eq,q0n3c9_eq]; decide +kernel
def q0n4 : List Nat := [33,258,80,640]
def q0n4c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[18,516,96,384],[18,516,288,192],[66,36,528,384],[66,516,48,384],[66,516,144,288],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q0n4c9_eq : shortlistM 9 sc0 q0n4 = q0n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n4c3 : List (List Nat) := [[36,72,528,384],[36,264,144,576],[36,264,528,192],[36,520,144,320],[68,264,144,544],[68,520,48,384],[68,520,144,288],[516,72,48,384],[516,72,144,288],[516,264,48,192],[516,264,144,96]]
theorem q0n4c3_eq : shortlistM 3 sc0 q0n4 = q0n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n4_ok : split4 9 3 sc0 q0n4=true := by
  unfold split4; rw [q0n4c3_eq,q0n4c9_eq]; decide +kernel
def q0n5 : List Nat := [33,258,144,576]
def q0n5c9 : List (List Nat) := [[18,132,544,320],[66,20,544,384],[66,132,272,544],[514,20,160,320],[514,132,48,320]]
theorem q0n5c9_eq : shortlistM 9 sc0 q0n5 = q0n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n5c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192],[20,520,160,320],[132,264,80,544],[132,520,48,320]]
theorem q0n5c3_eq : shortlistM 3 sc0 q0n5 = q0n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n5_ok : split4 9 3 sc0 q0n5=true := by
  unfold split4; rw [q0n5c3_eq,q0n5c9_eq]; decide +kernel
def q0n6 : List Nat := [33,258,528,192]
def q0n6c9 : List (List Nat) := [[18,68,288,640],[18,516,160,320],[66,516,144,288],[66,516,272,160],[514,68,144,288],[514,68,272,160]]
theorem q0n6c9_eq : shortlistM 9 sc0 q0n6 = q0n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n6c3 : List (List Nat) := [[68,136,272,544],[68,264,144,544],[68,520,144,288],[68,520,272,160],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96],[516,264,80,160],[516,264,144,96]]
theorem q0n6c3_eq : shortlistM 3 sc0 q0n6 = q0n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n6_ok : split4 9 3 sc0 q0n6=true := by
  unfold split4; rw [q0n6c3_eq,q0n6c9_eq]; decide +kernel
def q0n7 : List Nat := [33,514,80,384]
def q0n7c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[18,260,96,640],[18,260,544,192],[66,36,272,640],[66,260,48,640],[66,260,144,544],[258,36,144,576],[258,68,48,640],[258,68,144,544]]
theorem q0n7c9_eq : shortlistM 9 sc0 q0n7 = q0n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n7c3 : List (List Nat) := [[36,72,272,640],[36,264,144,576],[36,520,144,320],[36,520,272,192],[68,264,48,640],[68,264,144,544],[68,520,144,288],[260,72,48,640],[260,72,144,544],[260,520,48,192],[260,520,144,96]]
theorem q0n7c3_eq : shortlistM 3 sc0 q0n7 = q0n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n7_ok : split4 9 3 sc0 q0n7=true := by
  unfold split4; rw [q0n7c3_eq,q0n7c9_eq]; decide +kernel
def q0n8 : List Nat := [33,514,144,320]
def q0n8c9 : List (List Nat) := [[18,132,288,576],[66,20,288,640],[66,132,528,288],[258,20,160,576],[258,132,48,576]]
theorem q0n8c9_eq : shortlistM 9 sc0 q0n8 = q0n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n8c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[20,520,288,192],[132,264,48,576],[132,520,80,288]]
theorem q0n8c3_eq : shortlistM 3 sc0 q0n8 = q0n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n8_ok : split4 9 3 sc0 q0n8=true := by
  unfold split4; rw [q0n8c3_eq,q0n8c9_eq]; decide +kernel
def q0n9 : List Nat := [33,514,272,192]
def q0n9c9 : List (List Nat) := [[18,68,544,384],[18,260,160,576],[66,260,144,544],[66,260,528,160],[258,68,144,544],[258,68,528,160]]
theorem q0n9c9_eq : shortlistM 9 sc0 q0n9 = q0n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n9c3 : List (List Nat) := [[68,136,528,288],[68,264,144,544],[68,264,528,160],[68,520,144,288],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[260,520,80,160],[260,520,144,96]]
theorem q0n9c3_eq : shortlistM 3 sc0 q0n9 = q0n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n9_ok : split4 9 3 sc0 q0n9=true := by
  unfold split4; rw [q0n9c3_eq,q0n9c9_eq]; decide +kernel
def q0n10 : List Nat := [129,18,288,576]
def q0n10c9 : List (List Nat) := [[66,132,272,544],[258,132,528,96],[514,132,48,320],[514,132,272,96]]
theorem q0n10c9_eq : shortlistM 9 sc0 q0n10 = q0n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n10c3 : List (List Nat) := [[132,72,272,544],[132,264,528,96],[132,520,48,320],[132,520,272,96]]
theorem q0n10c3_eq : shortlistM 3 sc0 q0n10 = q0n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n10_ok : split4 9 3 sc0 q0n10=true := by
  unfold split4; rw [q0n10c3_eq,q0n10c9_eq]; decide +kernel
def q0n11 : List Nat := [129,18,544,320]
def q0n11c9 : List (List Nat) := [[66,132,528,288],[258,132,48,576],[258,132,528,96],[514,132,272,96]]
theorem q0n11c9_eq : shortlistM 9 sc0 q0n11 = q0n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n11c3 : List (List Nat) := [[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,272,96]]
theorem q0n11c3_eq : shortlistM 3 sc0 q0n11 = q0n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n11_ok : split4 9 3 sc0 q0n11=true := by
  unfold split4; rw [q0n11c3_eq,q0n11c9_eq]; decide +kernel
def q0n12 : List Nat := [129,66,272,544]
def q0n12c9 : List (List Nat) := []
theorem q0n12c9_eq : shortlistM 9 sc0 q0n12 = q0n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n12c3 : List (List Nat) := []
theorem q0n12c3_eq : shortlistM 3 sc0 q0n12 = q0n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n12_ok : split4 9 3 sc0 q0n12=true := by
  unfold split4; rw [q0n12c3_eq,q0n12c9_eq]; decide +kernel
def q0n13 : List Nat := [129,66,528,288]
def q0n13c9 : List (List Nat) := []
theorem q0n13c9_eq : shortlistM 9 sc0 q0n13 = q0n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n13c3 : List (List Nat) := []
theorem q0n13c3_eq : shortlistM 3 sc0 q0n13 = q0n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n13_ok : split4 9 3 sc0 q0n13=true := by
  unfold split4; rw [q0n13c3_eq,q0n13c9_eq]; decide +kernel
def q0n14 : List Nat := [129,258,48,576]
def q0n14c9 : List (List Nat) := [[18,132,544,320],[18,516,96,384],[18,516,160,320],[66,132,272,544],[66,516,272,160],[514,132,272,96]]
theorem q0n14c9_eq : shortlistM 9 sc0 q0n14 = q0n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n14c3 : List (List Nat) := [[132,264,528,96],[132,520,272,96],[516,264,144,96]]
theorem q0n14c3_eq : shortlistM 3 sc0 q0n14 = q0n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n14_ok : split4 9 3 sc0 q0n14=true := by
  unfold split4; rw [q0n14c3_eq,q0n14c9_eq]; decide +kernel
def q0n15 : List Nat := [129,258,80,544]
def q0n15c9 : List (List Nat) := [[18,36,576,384],[18,516,96,384],[18,516,288,192],[66,36,272,640],[66,36,528,384],[66,516,48,384],[66,516,144,288],[514,36,272,192]]
theorem q0n15c9_eq : shortlistM 9 sc0 q0n15 = q0n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n15c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,144,576],[36,264,528,192],[36,520,272,192],[516,72,48,384],[516,72,144,288],[516,264,48,192],[516,264,144,96]]
theorem q0n15c3_eq : shortlistM 3 sc0 q0n15 = q0n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n15_ok : split4 9 3 sc0 q0n15=true := by
  unfold split4; rw [q0n15c3_eq,q0n15c9_eq]; decide +kernel
def q0n16 : List Nat := [129,258,528,96]
def q0n16c9 : List (List Nat) := [[18,36,320,640],[66,36,272,640],[514,36,272,192]]
theorem q0n16c9_eq : shortlistM 9 sc0 q0n16 = q0n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n16c3 : List (List Nat) := [[36,72,272,640],[36,520,272,192]]
theorem q0n16c3_eq : shortlistM 3 sc0 q0n16 = q0n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n16_ok : split4 9 3 sc0 q0n16=true := by
  unfold split4; rw [q0n16c3_eq,q0n16c9_eq]; decide +kernel
def q0n17 : List Nat := [129,514,48,320]
def q0n17c9 : List (List Nat) := [[18,132,288,576],[18,260,96,640],[18,260,160,576],[66,132,528,288],[66,260,528,160],[258,132,528,96]]
theorem q0n17c9_eq : shortlistM 9 sc0 q0n17 = q0n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n17c3 : List (List Nat) := [[132,264,528,96],[132,520,272,96],[260,520,144,96]]
theorem q0n17c3_eq : shortlistM 3 sc0 q0n17 = q0n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n17_ok : split4 9 3 sc0 q0n17=true := by
  unfold split4; rw [q0n17c3_eq,q0n17c9_eq]; decide +kernel
def q0n18 : List Nat := [129,514,80,288]
def q0n18c9 : List (List Nat) := [[18,36,320,640],[18,260,96,640],[18,260,544,192],[66,36,272,640],[66,36,528,384],[66,260,48,640],[66,260,144,544],[258,36,528,192]]
theorem q0n18c9_eq : shortlistM 9 sc0 q0n18 = q0n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n18c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,528,192],[36,520,144,320],[36,520,272,192],[260,72,48,640],[260,72,144,544],[260,520,48,192],[260,520,144,96]]
theorem q0n18c3_eq : shortlistM 3 sc0 q0n18 = q0n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n18_ok : split4 9 3 sc0 q0n18=true := by
  unfold split4; rw [q0n18c3_eq,q0n18c9_eq]; decide +kernel
def q0n19 : List Nat := [129,514,272,96]
def q0n19c9 : List (List Nat) := [[18,36,576,384],[66,36,528,384],[258,36,528,192]]
theorem q0n19c9_eq : shortlistM 9 sc0 q0n19 = q0n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n19c3 : List (List Nat) := [[36,72,528,384],[36,264,528,192]]
theorem q0n19c3_eq : shortlistM 3 sc0 q0n19 = q0n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n19_ok : split4 9 3 sc0 q0n19=true := by
  unfold split4; rw [q0n19c3_eq,q0n19c9_eq]; decide +kernel
def q0n20 : List Nat := [257,18,96,640]
def q0n20c9 : List (List Nat) := [[66,36,528,384],[258,36,528,192],[258,68,528,160],[514,36,80,384],[514,68,48,384]]
theorem q0n20c9_eq : shortlistM 9 sc0 q0n20 = q0n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n20c3 : List (List Nat) := [[36,72,528,384],[36,264,528,192],[36,520,80,384],[68,264,528,160],[68,520,48,384]]
theorem q0n20c3_eq : shortlistM 3 sc0 q0n20 = q0n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n20_ok : split4 9 3 sc0 q0n20=true := by
  unfold split4; rw [q0n20c3_eq,q0n20c9_eq]; decide +kernel
def q0n21 : List Nat := [257,18,160,576]
def q0n21c9 : List (List Nat) := [[258,20,96,640],[258,20,544,192],[258,132,528,96],[258,516,48,192],[258,516,144,96],[514,20,96,384],[514,132,48,320],[514,132,272,96]]
theorem q0n21c9_eq : shortlistM 9 sc0 q0n21 = q0n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n21c3 : List (List Nat) := [[20,136,544,320],[20,264,96,640],[20,264,544,192],[20,520,96,384],[132,264,528,96],[132,520,48,320],[132,520,272,96],[516,136,48,320],[516,136,272,96],[516,264,48,192],[516,264,144,96]]
theorem q0n21c3_eq : shortlistM 3 sc0 q0n21 = q0n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n21_ok : split4 9 3 sc0 q0n21=true := by
  unfold split4; rw [q0n21c3_eq,q0n21c9_eq]; decide +kernel
def q0n22 : List Nat := [257,18,544,192]
def q0n22c9 : List (List Nat) := [[66,132,528,288],[66,516,144,288],[66,516,272,160],[258,132,528,96],[258,516,80,160],[258,516,144,96],[514,132,80,288],[514,132,272,96]]
theorem q0n22c9_eq : shortlistM 9 sc0 q0n22 = q0n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n22c3 : List (List Nat) := [[132,72,528,288],[132,264,528,96],[132,520,80,288],[132,520,272,96],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96],[516,264,80,160],[516,264,144,96]]
theorem q0n22c3_eq : shortlistM 3 sc0 q0n22 = q0n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n22_ok : split4 9 3 sc0 q0n22=true := by
  unfold split4; rw [q0n22c3_eq,q0n22c9_eq]; decide +kernel
def q0n23 : List Nat := [257,66,48,640]
def q0n23c9 : List (List Nat) := [[18,68,544,384],[18,516,96,384],[258,68,144,544],[258,516,144,96],[514,68,144,288]]
theorem q0n23c9_eq : shortlistM 9 sc0 q0n23 = q0n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n23c3 : List (List Nat) := [[68,264,144,544],[68,520,144,288],[516,264,144,96]]
theorem q0n23c3_eq : shortlistM 3 sc0 q0n23 = q0n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n23_ok : split4 9 3 sc0 q0n23=true := by
  unfold split4; rw [q0n23c3_eq,q0n23c9_eq]; decide +kernel
def q0n24 : List Nat := [257,66,144,544]
def q0n24c9 : List (List Nat) := [[514,20,288,192]]
theorem q0n24c9_eq : shortlistM 9 sc0 q0n24 = q0n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n24c3 : List (List Nat) := [[20,136,288,576],[20,520,288,192]]
theorem q0n24c3_eq : shortlistM 3 sc0 q0n24 = q0n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n24_ok : split4 9 3 sc0 q0n24=true := by
  unfold split4; rw [q0n24c3_eq,q0n24c9_eq]; decide +kernel
def q0n25 : List Nat := [257,66,528,160]
def q0n25c9 : List (List Nat) := [[18,516,288,192],[258,20,96,640],[258,20,544,192],[258,516,48,192],[258,516,144,96],[514,20,288,192]]
theorem q0n25c9_eq : shortlistM 9 sc0 q0n25 = q0n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n25c3 : List (List Nat) := [[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,544,192],[20,520,288,192],[516,136,48,320],[516,136,272,96],[516,264,48,192],[516,264,144,96]]
theorem q0n25c3_eq : shortlistM 3 sc0 q0n25 = q0n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n25_ok : split4 9 3 sc0 q0n25=true := by
  unfold split4; rw [q0n25c3_eq,q0n25c9_eq]; decide +kernel
def q0n26 : List Nat := [257,514,48,192]
def q0n26c9 : List (List Nat) := [[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,96,640],[18,260,160,576],[18,516,96,384],[18,516,160,320],[66,132,272,544],[66,132,528,288],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,132,528,96],[258,516,80,160],[258,516,144,96]]
theorem q0n26c9_eq : shortlistM 9 sc0 q0n26 = q0n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n26c3 : List (List Nat) := [[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,520,80,160],[260,520,144,96],[516,264,80,160],[516,264,144,96]]
theorem q0n26c3_eq : shortlistM 3 sc0 q0n26 = q0n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n26_ok : split4 9 3 sc0 q0n26=true := by
  unfold split4; rw [q0n26c3_eq,q0n26c9_eq]; decide +kernel
def q0n27 : List Nat := [257,514,80,160]
def q0n27c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,260,96,640],[18,260,544,192],[18,516,96,384],[18,516,288,192],[258,20,96,640],[258,20,544,192],[258,36,144,576],[258,36,528,192],[258,516,48,192],[258,516,144,96]]
theorem q0n27c9_eq : shortlistM 9 sc0 q0n27 = q0n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n27c3 : List (List Nat) := [[20,264,96,640],[20,264,544,192],[20,520,96,384],[20,520,288,192],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192],[260,520,48,192],[260,520,144,96],[516,264,48,192],[516,264,144,96]]
theorem q0n27c3_eq : shortlistM 3 sc0 q0n27 = q0n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n27_ok : split4 9 3 sc0 q0n27=true := by
  unfold split4; rw [q0n27c3_eq,q0n27c9_eq]; decide +kernel
def q0n28 : List Nat := [257,514,144,96]
def q0n28c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,528,192]]
theorem q0n28c9_eq : shortlistM 9 sc0 q0n28 = q0n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n28c3 : List (List Nat) := [[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,272,192]]
theorem q0n28c3_eq : shortlistM 3 sc0 q0n28 = q0n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n28_ok : split4 9 3 sc0 q0n28=true := by
  unfold split4; rw [q0n28c3_eq,q0n28c9_eq]; decide +kernel
def q0n29 : List Nat := [513,18,96,384]
def q0n29c9 : List (List Nat) := [[66,36,272,640],[258,36,80,640],[258,68,48,640],[514,36,272,192],[514,68,272,160]]
theorem q0n29c9_eq : shortlistM 9 sc0 q0n29 = q0n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n29c3 : List (List Nat) := [[36,72,272,640],[36,264,80,640],[36,520,272,192],[68,264,48,640],[68,520,272,160]]
theorem q0n29c3_eq : shortlistM 3 sc0 q0n29 = q0n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n29_ok : split4 9 3 sc0 q0n29=true := by
  unfold split4; rw [q0n29c3_eq,q0n29c9_eq]; decide +kernel
def q0n30 : List Nat := [513,18,160,320]
def q0n30c9 : List (List Nat) := [[258,20,96,640],[258,132,48,576],[258,132,528,96],[514,20,96,384],[514,20,288,192],[514,132,272,96],[514,260,48,192],[514,260,144,96]]
theorem q0n30c9_eq : shortlistM 9 sc0 q0n30 = q0n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n30c3 : List (List Nat) := [[20,136,288,576],[20,264,96,640],[20,520,96,384],[20,520,288,192],[132,264,48,576],[132,264,528,96],[132,520,272,96],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,144,96]]
theorem q0n30c3_eq : shortlistM 3 sc0 q0n30 = q0n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n30_ok : split4 9 3 sc0 q0n30=true := by
  unfold split4; rw [q0n30c3_eq,q0n30c9_eq]; decide +kernel
def q0n31 : List Nat := [513,18,288,192]
def q0n31c9 : List (List Nat) := [[66,132,272,544],[66,260,144,544],[66,260,528,160],[258,132,80,544],[258,132,528,96],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q0n31c9_eq : shortlistM 9 sc0 q0n31 = q0n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n31c3 : List (List Nat) := [[132,72,272,544],[132,264,80,544],[132,264,528,96],[132,520,272,96],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[260,520,80,160],[260,520,144,96]]
theorem q0n31c3_eq : shortlistM 3 sc0 q0n31 = q0n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n31_ok : split4 9 3 sc0 q0n31=true := by
  unfold split4; rw [q0n31c3_eq,q0n31c9_eq]; decide +kernel
def q0n32 : List Nat := [513,66,48,384]
def q0n32c9 : List (List Nat) := [[18,68,288,640],[18,260,96,640],[258,68,144,544],[514,68,144,288],[514,260,144,96]]
theorem q0n32c9_eq : shortlistM 9 sc0 q0n32 = q0n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n32c3 : List (List Nat) := [[68,264,144,544],[68,520,144,288],[260,520,144,96]]
theorem q0n32c3_eq : shortlistM 3 sc0 q0n32 = q0n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n32_ok : split4 9 3 sc0 q0n32=true := by
  unfold split4; rw [q0n32c3_eq,q0n32c9_eq]; decide +kernel
def q0n33 : List Nat := [513,66,144,288]
def q0n33c9 : List (List Nat) := [[258,20,544,192]]
theorem q0n33c9_eq : shortlistM 9 sc0 q0n33 = q0n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n33c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192]]
theorem q0n33c3_eq : shortlistM 3 sc0 q0n33 = q0n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n33_ok : split4 9 3 sc0 q0n33=true := by
  unfold split4; rw [q0n33c3_eq,q0n33c9_eq]; decide +kernel
def q0n34 : List Nat := [513,66,272,160]
def q0n34c9 : List (List Nat) := [[18,260,544,192],[258,20,544,192],[514,20,96,384],[514,20,288,192],[514,260,48,192],[514,260,144,96]]
theorem q0n34c9_eq : shortlistM 9 sc0 q0n34 = q0n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n34c3 : List (List Nat) := [[20,136,288,576],[20,136,544,320],[20,264,544,192],[20,520,96,384],[20,520,288,192],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,144,96]]
theorem q0n34c3_eq : shortlistM 3 sc0 q0n34 = q0n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n34_ok : split4 9 3 sc0 q0n34=true := by
  unfold split4; rw [q0n34c3_eq,q0n34c9_eq]; decide +kernel
def q0n35 : List Nat := [513,258,48,192]
def q0n35c9 : List (List Nat) := [[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,96,640],[18,260,160,576],[18,516,96,384],[18,516,160,320],[66,132,272,544],[66,132,528,288],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[514,68,144,288],[514,68,272,160],[514,132,80,288],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q0n35c9_eq : shortlistM 9 sc0 q0n35 = q0n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n35c3 : List (List Nat) := [[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,520,80,160],[260,520,144,96],[516,264,80,160],[516,264,144,96]]
theorem q0n35c3_eq : shortlistM 3 sc0 q0n35 = q0n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n35_ok : split4 9 3 sc0 q0n35=true := by
  unfold split4; rw [q0n35c3_eq,q0n35c9_eq]; decide +kernel
def q0n36 : List Nat := [513,258,80,160]
def q0n36c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,260,96,640],[18,260,544,192],[18,516,96,384],[18,516,288,192],[514,20,96,384],[514,20,288,192],[514,36,144,320],[514,36,272,192],[514,260,48,192],[514,260,144,96]]
theorem q0n36c9_eq : shortlistM 9 sc0 q0n36 = q0n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n36c3 : List (List Nat) := [[20,264,96,640],[20,264,544,192],[20,520,96,384],[20,520,288,192],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192],[260,520,48,192],[260,520,144,96],[516,264,48,192],[516,264,144,96]]
theorem q0n36c3_eq : shortlistM 3 sc0 q0n36 = q0n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n36_ok : split4 9 3 sc0 q0n36=true := by
  unfold split4; rw [q0n36c3_eq,q0n36c9_eq]; decide +kernel
def q0n37 : List Nat := [513,258,144,96]
def q0n37c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,272,192]]
theorem q0n37c9_eq : shortlistM 9 sc0 q0n37 = q0n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac9_eq]; decide +kernel
def q0n37c3 : List (List Nat) := [[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,272,192]]
theorem q0n37c3_eq : shortlistM 3 sc0 q0n37 = q0n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n37_ok : split4 9 3 sc0 q0n37=true := by
  unfold split4; rw [q0n37c3_eq,q0n37c9_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 12)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19,q0n20,q0n21,q0n22,q0n23,q0n24,q0n25,q0n26,q0n27,q0n28,q0n29,q0n30,q0n31,q0n32,q0n33,q0n34,q0n35,q0n36,q0n37] := by rw [opts12_eq]; decide +kernel
theorem q0ok : checkFirst4 9 12 3 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,q0n20_ok,q0n21_ok,q0n22_ok,q0n23_ok,q0n24_ok,q0n25_ok,q0n26_ok,q0n27_ok,q0n28_ok,q0n29_ok,q0n30_ok,q0n31_ok,q0n32_ok,q0n33_ok,q0n34_ok,q0n35_ok,q0n36_ok,q0n37_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X48
