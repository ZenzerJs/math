import Four4444R3X9X12X18Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X18
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc3 : List Nat := [65,130,48,768]
def q3ac9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,96,640],[18,260,160,576],[18,260,544,192],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[66,132,272,544],[66,132,528,288],[66,260,144,544],[66,260,528,160],[66,516,144,288],[66,516,272,160],[258,20,96,640],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,132,528,96],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,144,288],[514,68,272,160],[514,132,80,288],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q3ac9_eq : (opts9.filter (looseApart sc3)) = q3ac9 := by decide +kernel
def q3ac3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,272,544,192],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,160,576],[20,264,544,192],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,272,544],[68,136,528,288],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[260,520,80,160],[260,520,144,96],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96],[516,264,80,160],[516,264,144,96]]
theorem q3ac3_eq : (opts3.filter (looseApart sc3)) = q3ac3 := by decide +kernel
private theorem q3fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q3n0 : List Nat := [33,12,320,640]
def q3n0c9 : List (List Nat) := [[18,132,288,576],[66,132,528,288],[258,68,528,160],[258,132,528,96],[514,68,144,288],[514,132,80,288]]
theorem q3n0c9_eq : shortlistM 9 sc3 q3n0 = q3n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n0c3 : List (List Nat) := []
theorem q3n0c3_eq : shortlistM 3 sc3 q3n0 = q3n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n0_ok : split4 9 3 sc3 q3n0=true := by
  unfold split4; rw [q3n0c3_eq,q3n0c9_eq]; decide +kernel
def q3n1 : List Nat := [33,12,576,384]
def q3n1c9 : List (List Nat) := [[18,132,544,320],[66,132,272,544],[258,68,144,544],[258,132,80,544],[514,68,272,160],[514,132,272,96]]
theorem q3n1c9_eq : shortlistM 9 sc3 q3n1 = q3n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n1c3 : List (List Nat) := []
theorem q3n1c3_eq : shortlistM 3 sc3 q3n1 = q3n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n1_ok : split4 9 3 sc3 q3n1=true := by
  unfold split4; rw [q3n1c3_eq,q3n1c9_eq]; decide +kernel
def q3n2 : List Nat := [33,68,264,640]
def q3n2c9 : List (List Nat) := [[18,516,96,384],[66,36,528,384],[258,132,528,96],[514,36,80,384]]
theorem q3n2c9_eq : shortlistM 9 sc3 q3n2 = q3n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n2c3 : List (List Nat) := [[12,528,96,384],[36,520,80,384]]
theorem q3n2c3_eq : shortlistM 3 sc3 q3n2 = q3n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n2_ok : split4 9 3 sc3 q3n2=true := by
  unfold split4; rw [q3n2c3_eq,q3n2c9_eq]; decide +kernel
def q3n3 : List Nat := [33,68,520,384]
def q3n3c9 : List (List Nat) := [[18,260,96,640],[66,36,272,640],[258,36,80,640],[514,132,272,96]]
theorem q3n3c9_eq : shortlistM 9 sc3 q3n3 = q3n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n3c3 : List (List Nat) := [[12,272,96,640],[36,264,80,640]]
theorem q3n3c3_eq : shortlistM 3 sc3 q3n3 = q3n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n3_ok : split4 9 3 sc3 q3n3=true := by
  unfold split4; rw [q3n3c3_eq,q3n3c9_eq]; decide +kernel
def q3n4 : List Nat := [33,132,264,576]
def q3n4c9 : List (List Nat) := [[18,516,160,320],[258,68,144,544],[514,20,160,320]]
theorem q3n4c9_eq : shortlistM 9 sc3 q3n4 = q3n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n4c3 : List (List Nat) := [[12,144,544,320],[20,520,160,320]]
theorem q3n4c3_eq : shortlistM 3 sc3 q3n4 = q3n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n4_ok : split4 9 3 sc3 q3n4=true := by
  unfold split4; rw [q3n4c3_eq,q3n4c9_eq]; decide +kernel
def q3n5 : List Nat := [33,132,520,320]
def q3n5c9 : List (List Nat) := [[18,260,160,576],[258,20,160,576],[514,68,144,288]]
theorem q3n5c9_eq : shortlistM 9 sc3 q3n5 = q3n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n5c3 : List (List Nat) := [[12,144,288,576],[20,264,160,576]]
theorem q3n5c3_eq : shortlistM 3 sc3 q3n5 = q3n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n5_ok : split4 9 3 sc3 q3n5=true := by
  unfold split4; rw [q3n5c3_eq,q3n5c9_eq]; decide +kernel
def q3n6 : List Nat := [33,260,72,640]
def q3n6c9 : List (List Nat) := [[18,516,288,192],[514,132,80,288]]
theorem q3n6c9_eq : shortlistM 9 sc3 q3n6 = q3n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n6c3 : List (List Nat) := [[132,520,80,288],[516,136,80,288]]
theorem q3n6c3_eq : shortlistM 3 sc3 q3n6 = q3n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n6_ok : split4 9 3 sc3 q3n6=true := by
  unfold split4; rw [q3n6c3_eq,q3n6c9_eq]; decide +kernel
def q3n7 : List Nat := [33,260,136,576]
def q3n7c9 : List (List Nat) := [[66,516,272,160],[514,68,272,160]]
theorem q3n7c9_eq : shortlistM 9 sc3 q3n7 = q3n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n7c3 : List (List Nat) := [[68,520,272,160],[516,72,272,160]]
theorem q3n7c3_eq : shortlistM 3 sc3 q3n7 = q3n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n7_ok : split4 9 3 sc3 q3n7=true := by
  unfold split4; rw [q3n7c3_eq,q3n7c9_eq]; decide +kernel
def q3n8 : List Nat := [33,260,520,192]
def q3n8c9 : List (List Nat) := [[66,516,272,160],[258,516,80,160],[514,68,272,160],[514,132,80,288]]
theorem q3n8c9_eq : shortlistM 9 sc3 q3n8 = q3n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n8c3 : List (List Nat) := [[516,72,272,160],[516,136,80,288]]
theorem q3n8c3_eq : shortlistM 3 sc3 q3n8 = q3n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n8_ok : split4 9 3 sc3 q3n8=true := by
  unfold split4; rw [q3n8c3_eq,q3n8c9_eq]; decide +kernel
def q3n9 : List Nat := [33,516,72,384]
def q3n9c9 : List (List Nat) := [[18,260,544,192],[258,132,80,544]]
theorem q3n9c9_eq : shortlistM 9 sc3 q3n9 = q3n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n9c3 : List (List Nat) := [[132,264,80,544],[260,136,80,544]]
theorem q3n9c3_eq : shortlistM 3 sc3 q3n9 = q3n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n9_ok : split4 9 3 sc3 q3n9=true := by
  unfold split4; rw [q3n9c3_eq,q3n9c9_eq]; decide +kernel
def q3n10 : List Nat := [33,516,136,320]
def q3n10c9 : List (List Nat) := [[66,260,528,160],[258,68,528,160]]
theorem q3n10c9_eq : shortlistM 9 sc3 q3n10 = q3n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n10c3 : List (List Nat) := [[68,264,528,160],[260,72,528,160]]
theorem q3n10c3_eq : shortlistM 3 sc3 q3n10 = q3n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n10_ok : split4 9 3 sc3 q3n10=true := by
  unfold split4; rw [q3n10c3_eq,q3n10c9_eq]; decide +kernel
def q3n11 : List Nat := [33,516,264,192]
def q3n11c9 : List (List Nat) := [[66,260,528,160],[258,68,528,160],[258,132,80,544],[514,260,80,160]]
theorem q3n11c9_eq : shortlistM 9 sc3 q3n11 = q3n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n11c3 : List (List Nat) := [[260,72,528,160],[260,136,80,544]]
theorem q3n11c3_eq : shortlistM 3 sc3 q3n11 = q3n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n11_ok : split4 9 3 sc3 q3n11=true := by
  unfold split4; rw [q3n11c3_eq,q3n11c9_eq]; decide +kernel
def q3n12 : List Nat := [129,12,288,576]
def q3n12c9 : List (List Nat) := [[18,132,544,320],[66,132,272,544],[258,132,528,96],[514,132,272,96]]
theorem q3n12c9_eq : shortlistM 9 sc3 q3n12 = q3n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n12c3 : List (List Nat) := [[132,72,272,544],[132,520,272,96]]
theorem q3n12c3_eq : shortlistM 3 sc3 q3n12 = q3n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n12_ok : split4 9 3 sc3 q3n12=true := by
  unfold split4; rw [q3n12c3_eq,q3n12c9_eq]; decide +kernel
def q3n13 : List Nat := [129,12,544,320]
def q3n13c9 : List (List Nat) := [[18,132,288,576],[66,132,528,288],[258,132,528,96],[514,132,272,96]]
theorem q3n13c9_eq : shortlistM 9 sc3 q3n13 = q3n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n13c3 : List (List Nat) := [[132,72,528,288],[132,264,528,96]]
theorem q3n13c3_eq : shortlistM 3 sc3 q3n13 = q3n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n13_ok : split4 9 3 sc3 q3n13=true := by
  unfold split4; rw [q3n13c3_eq,q3n13c9_eq]; decide +kernel
def q3n14 : List Nat := [129,36,264,576]
def q3n14c9 : List (List Nat) := [[258,132,528,96],[258,516,144,96],[514,132,272,96]]
theorem q3n14c9_eq : shortlistM 9 sc3 q3n14 = q3n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n14c3 : List (List Nat) := [[132,72,272,544],[132,520,272,96],[516,72,272,160]]
theorem q3n14c3_eq : shortlistM 3 sc3 q3n14 = q3n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n14_ok : split4 9 3 sc3 q3n14=true := by
  unfold split4; rw [q3n14c3_eq,q3n14c9_eq]; decide +kernel
def q3n15 : List Nat := [129,36,520,320]
def q3n15c9 : List (List Nat) := [[258,132,528,96],[514,132,272,96],[514,260,144,96]]
theorem q3n15c9_eq : shortlistM 9 sc3 q3n15 = q3n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n15c3 : List (List Nat) := [[132,72,528,288],[132,264,528,96],[260,72,528,160]]
theorem q3n15c3_eq : shortlistM 3 sc3 q3n15 = q3n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n15_ok : split4 9 3 sc3 q3n15=true := by
  unfold split4; rw [q3n15c3_eq,q3n15c9_eq]; decide +kernel
def q3n16 : List Nat := [129,68,264,544]
def q3n16c9 : List (List Nat) := [[18,516,96,384],[66,36,528,384],[258,132,528,96],[514,132,272,96]]
theorem q3n16c9_eq : shortlistM 9 sc3 q3n16 = q3n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n16c3 : List (List Nat) := [[12,528,96,384],[36,72,528,384],[132,520,272,96],[516,136,272,96]]
theorem q3n16c3_eq : shortlistM 3 sc3 q3n16 = q3n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n16_ok : split4 9 3 sc3 q3n16=true := by
  unfold split4; rw [q3n16c3_eq,q3n16c9_eq]; decide +kernel
def q3n17 : List Nat := [129,68,520,288]
def q3n17c9 : List (List Nat) := [[18,260,96,640],[66,36,272,640],[258,132,528,96],[514,132,272,96]]
theorem q3n17c9_eq : shortlistM 9 sc3 q3n17 = q3n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n17c3 : List (List Nat) := [[12,272,96,640],[36,72,272,640],[132,264,528,96],[260,136,528,96]]
theorem q3n17c3_eq : shortlistM 3 sc3 q3n17 = q3n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n17_ok : split4 9 3 sc3 q3n17=true := by
  unfold split4; rw [q3n17c3_eq,q3n17c9_eq]; decide +kernel
def q3n18 : List Nat := [129,260,72,544]
def q3n18c9 : List (List Nat) := [[18,516,288,192],[514,36,272,192]]
theorem q3n18c9_eq : shortlistM 9 sc3 q3n18 = q3n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n18c3 : List (List Nat) := [[36,520,272,192]]
theorem q3n18c3_eq : shortlistM 3 sc3 q3n18 = q3n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n18_ok : split4 9 3 sc3 q3n18=true := by
  unfold split4; rw [q3n18c3_eq,q3n18c9_eq]; decide +kernel
def q3n19 : List Nat := [129,260,520,96]
def q3n19c9 : List (List Nat) := []
theorem q3n19c9_eq : shortlistM 9 sc3 q3n19 = q3n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n19c3 : List (List Nat) := []
theorem q3n19c3_eq : shortlistM 3 sc3 q3n19 = q3n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n19_ok : split4 9 3 sc3 q3n19=true := by
  unfold split4; rw [q3n19c3_eq,q3n19c9_eq]; decide +kernel
def q3n20 : List Nat := [129,516,72,288]
def q3n20c9 : List (List Nat) := [[18,260,544,192],[258,36,528,192]]
theorem q3n20c9_eq : shortlistM 9 sc3 q3n20 = q3n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n20c3 : List (List Nat) := [[36,264,528,192]]
theorem q3n20c3_eq : shortlistM 3 sc3 q3n20 = q3n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n20_ok : split4 9 3 sc3 q3n20=true := by
  unfold split4; rw [q3n20c3_eq,q3n20c9_eq]; decide +kernel
def q3n21 : List Nat := [129,516,264,96]
def q3n21c9 : List (List Nat) := []
theorem q3n21c9_eq : shortlistM 9 sc3 q3n21 = q3n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n21c3 : List (List Nat) := []
theorem q3n21c3_eq : shortlistM 3 sc3 q3n21 = q3n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n21_ok : split4 9 3 sc3 q3n21=true := by
  unfold split4; rw [q3n21c3_eq,q3n21c9_eq]; decide +kernel
def q3n22 : List Nat := [257,12,96,640]
def q3n22c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[66,36,528,384],[258,36,528,192],[258,68,528,160],[514,36,80,384]]
theorem q3n22c9_eq : shortlistM 9 sc3 q3n22 = q3n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n22c3 : List (List Nat) := [[36,520,80,384]]
theorem q3n22c3_eq : shortlistM 3 sc3 q3n22 = q3n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n22_ok : split4 9 3 sc3 q3n22=true := by
  unfold split4; rw [q3n22c3_eq,q3n22c9_eq]; decide +kernel
def q3n23 : List Nat := [257,12,160,576]
def q3n23c9 : List (List Nat) := [[18,132,544,320],[258,20,96,640],[258,20,544,192],[258,132,528,96],[258,516,144,96],[514,132,272,96]]
theorem q3n23c9_eq : shortlistM 9 sc3 q3n23 = q3n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n23c3 : List (List Nat) := [[132,520,272,96]]
theorem q3n23c3_eq : shortlistM 3 sc3 q3n23 = q3n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n23_ok : split4 9 3 sc3 q3n23=true := by
  unfold split4; rw [q3n23c3_eq,q3n23c9_eq]; decide +kernel
def q3n24 : List Nat := [257,12,544,192]
def q3n24c9 : List (List Nat) := [[18,132,288,576],[18,516,96,384],[66,132,528,288],[66,516,144,288],[66,516,272,160],[258,132,528,96],[258,516,80,160],[258,516,144,96],[514,132,80,288],[514,132,272,96]]
theorem q3n24c9_eq : shortlistM 9 sc3 q3n24 = q3n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n24c3 : List (List Nat) := [[132,72,528,288],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96]]
theorem q3n24c3_eq : shortlistM 3 sc3 q3n24 = q3n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n24_ok : split4 9 3 sc3 q3n24=true := by
  unfold split4; rw [q3n24c3_eq,q3n24c9_eq]; decide +kernel
def q3n25 : List Nat := [257,36,72,640]
def q3n25c9 : List (List Nat) := [[258,132,80,544],[258,132,528,96],[514,132,80,288]]
theorem q3n25c9_eq : shortlistM 9 sc3 q3n25 = q3n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n25c3 : List (List Nat) := [[68,136,528,288],[132,520,80,288],[516,136,80,288]]
theorem q3n25c3_eq : shortlistM 3 sc3 q3n25 = q3n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n25_ok : split4 9 3 sc3 q3n25=true := by
  unfold split4; rw [q3n25c3_eq,q3n25c9_eq]; decide +kernel
def q3n26 : List Nat := [257,36,136,576]
def q3n26c9 : List (List Nat) := [[258,68,144,544],[258,68,528,160],[514,68,272,160]]
theorem q3n26c9_eq : shortlistM 9 sc3 q3n26 = q3n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n26c3 : List (List Nat) := [[68,520,272,160],[132,72,272,544],[516,72,272,160]]
theorem q3n26c3_eq : shortlistM 3 sc3 q3n26 = q3n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n26_ok : split4 9 3 sc3 q3n26=true := by
  unfold split4; rw [q3n26c3_eq,q3n26c9_eq]; decide +kernel
def q3n27 : List Nat := [257,36,520,192]
def q3n27c9 : List (List Nat) := [[18,68,288,640],[18,260,96,640],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,132,528,96],[258,516,80,160],[258,516,144,96],[514,68,144,288],[514,68,272,160],[514,132,80,288],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q3n27c9_eq : shortlistM 9 sc3 q3n27 = q3n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n27c3 : List (List Nat) := [[12,80,288,640],[12,272,96,640],[68,136,272,544],[68,136,528,288],[132,72,272,544],[132,72,528,288],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96]]
theorem q3n27c3_eq : shortlistM 3 sc3 q3n27 = q3n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n27_ok : split4 9 3 sc3 q3n27=true := by
  unfold split4; rw [q3n27c3_eq,q3n27c9_eq]; decide +kernel
def q3n28 : List Nat := [257,68,136,544]
def q3n28c9 : List (List Nat) := [[66,36,272,640],[66,36,528,384],[258,36,528,192],[514,36,272,192]]
theorem q3n28c9_eq : shortlistM 9 sc3 q3n28 = q3n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n28c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,528,192],[36,520,272,192]]
theorem q3n28c3_eq : shortlistM 3 sc3 q3n28 = q3n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n28_ok : split4 9 3 sc3 q3n28=true := by
  unfold split4; rw [q3n28c3_eq,q3n28c9_eq]; decide +kernel
def q3n29 : List Nat := [257,68,520,160]
def q3n29c9 : List (List Nat) := [[18,260,96,640],[258,20,96,640],[258,132,528,96],[514,132,272,96]]
theorem q3n29c9_eq : shortlistM 9 sc3 q3n29 = q3n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n29c3 : List (List Nat) := [[12,272,96,640],[20,264,96,640],[36,136,272,576],[132,264,528,96],[260,136,528,96],[516,136,272,96]]
theorem q3n29c3_eq : shortlistM 3 sc3 q3n29 = q3n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n29_ok : split4 9 3 sc3 q3n29=true := by
  unfold split4; rw [q3n29c3_eq,q3n29c9_eq]; decide +kernel
def q3n30 : List Nat := [257,132,72,544]
def q3n30c9 : List (List Nat) := [[18,516,288,192],[514,20,288,192]]
theorem q3n30c9_eq : shortlistM 9 sc3 q3n30 = q3n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n30c3 : List (List Nat) := [[20,136,288,576],[20,520,288,192]]
theorem q3n30c3_eq : shortlistM 3 sc3 q3n30 = q3n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n30_ok : split4 9 3 sc3 q3n30=true := by
  unfold split4; rw [q3n30c3_eq,q3n30c9_eq]; decide +kernel
def q3n31 : List Nat := [257,132,520,96]
def q3n31c9 : List (List Nat) := [[18,68,288,640],[258,20,160,576]]
theorem q3n31c9_eq : shortlistM 9 sc3 q3n31 = q3n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n31c3 : List (List Nat) := [[20,72,288,640],[20,264,160,576]]
theorem q3n31c3_eq : shortlistM 3 sc3 q3n31 = q3n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n31_ok : split4 9 3 sc3 q3n31=true := by
  unfold split4; rw [q3n31c3_eq,q3n31c9_eq]; decide +kernel
def q3n32 : List Nat := [257,516,72,160]
def q3n32c9 : List (List Nat) := [[18,260,544,192],[258,20,544,192],[258,36,528,192]]
theorem q3n32c9_eq : shortlistM 9 sc3 q3n32 = q3n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n32c3 : List (List Nat) := [[20,264,544,192],[36,264,528,192]]
theorem q3n32c3_eq : shortlistM 3 sc3 q3n32 = q3n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n32_ok : split4 9 3 sc3 q3n32=true := by
  unfold split4; rw [q3n32c3_eq,q3n32c9_eq]; decide +kernel
def q3n33 : List Nat := [257,516,136,96]
def q3n33c9 : List (List Nat) := [[258,20,544,192],[258,36,528,192],[258,68,528,160]]
theorem q3n33c9_eq : shortlistM 9 sc3 q3n33 = q3n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n33c3 : List (List Nat) := [[20,264,544,192],[36,264,528,192],[68,264,528,160]]
theorem q3n33c3_eq : shortlistM 3 sc3 q3n33 = q3n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n33_ok : split4 9 3 sc3 q3n33=true := by
  unfold split4; rw [q3n33c3_eq,q3n33c9_eq]; decide +kernel
def q3n34 : List Nat := [513,12,96,384]
def q3n34c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[66,36,272,640],[258,36,80,640],[514,36,272,192],[514,68,272,160]]
theorem q3n34c9_eq : shortlistM 9 sc3 q3n34 = q3n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n34c3 : List (List Nat) := [[36,264,80,640]]
theorem q3n34c3_eq : shortlistM 3 sc3 q3n34 = q3n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n34_ok : split4 9 3 sc3 q3n34=true := by
  unfold split4; rw [q3n34c3_eq,q3n34c9_eq]; decide +kernel
def q3n35 : List Nat := [513,12,160,320]
def q3n35c9 : List (List Nat) := [[18,132,288,576],[258,132,528,96],[514,20,96,384],[514,20,288,192],[514,132,272,96],[514,260,144,96]]
theorem q3n35c9_eq : shortlistM 9 sc3 q3n35 = q3n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n35c3 : List (List Nat) := [[132,264,528,96]]
theorem q3n35c3_eq : shortlistM 3 sc3 q3n35 = q3n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n35_ok : split4 9 3 sc3 q3n35=true := by
  unfold split4; rw [q3n35c3_eq,q3n35c9_eq]; decide +kernel
def q3n36 : List Nat := [513,12,288,192]
def q3n36c9 : List (List Nat) := [[18,132,544,320],[18,260,96,640],[66,132,272,544],[66,260,144,544],[66,260,528,160],[258,132,80,544],[258,132,528,96],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q3n36c9_eq : shortlistM 9 sc3 q3n36 = q3n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n36c3 : List (List Nat) := [[132,72,272,544],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96]]
theorem q3n36c3_eq : shortlistM 3 sc3 q3n36 = q3n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n36_ok : split4 9 3 sc3 q3n36=true := by
  unfold split4; rw [q3n36c3_eq,q3n36c9_eq]; decide +kernel
def q3n37 : List Nat := [513,36,72,384]
def q3n37c9 : List (List Nat) := [[258,132,80,544],[514,132,80,288],[514,132,272,96]]
theorem q3n37c9_eq : shortlistM 9 sc3 q3n37 = q3n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n37c3 : List (List Nat) := [[68,136,272,544],[132,264,80,544],[260,136,80,544]]
theorem q3n37c3_eq : shortlistM 3 sc3 q3n37 = q3n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n37_ok : split4 9 3 sc3 q3n37=true := by
  unfold split4; rw [q3n37c3_eq,q3n37c9_eq]; decide +kernel
def q3n38 : List Nat := [513,36,136,320]
def q3n38c9 : List (List Nat) := [[258,68,528,160],[514,68,144,288],[514,68,272,160]]
theorem q3n38c9_eq : shortlistM 9 sc3 q3n38 = q3n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n38c3 : List (List Nat) := [[68,264,528,160],[132,72,528,288],[260,72,528,160]]
theorem q3n38c3_eq : shortlistM 3 sc3 q3n38 = q3n38c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n38_ok : split4 9 3 sc3 q3n38=true := by
  unfold split4; rw [q3n38c3_eq,q3n38c9_eq]; decide +kernel
def q3n39 : List Nat := [513,36,264,192]
def q3n39c9 : List (List Nat) := [[18,68,544,384],[18,516,96,384],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,132,528,96],[258,516,80,160],[258,516,144,96],[514,68,144,288],[514,68,272,160],[514,132,80,288],[514,132,272,96],[514,260,80,160],[514,260,144,96]]
theorem q3n39c9_eq : shortlistM 9 sc3 q3n39 = q3n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n39c3 : List (List Nat) := [[12,80,544,384],[12,528,96,384],[68,136,272,544],[68,136,528,288],[132,72,272,544],[132,72,528,288],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96]]
theorem q3n39c3_eq : shortlistM 3 sc3 q3n39 = q3n39c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n39_ok : split4 9 3 sc3 q3n39=true := by
  unfold split4; rw [q3n39c3_eq,q3n39c9_eq]; decide +kernel
def q3n40 : List Nat := [513,68,136,288]
def q3n40c9 : List (List Nat) := [[66,36,272,640],[66,36,528,384],[258,36,528,192],[514,36,272,192]]
theorem q3n40c9_eq : shortlistM 9 sc3 q3n40 = q3n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n40c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,528,192],[36,520,272,192]]
theorem q3n40c3_eq : shortlistM 3 sc3 q3n40 = q3n40c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n40_ok : split4 9 3 sc3 q3n40=true := by
  unfold split4; rw [q3n40c3_eq,q3n40c9_eq]; decide +kernel
def q3n41 : List Nat := [513,68,264,160]
def q3n41c9 : List (List Nat) := [[18,516,96,384],[258,132,528,96],[514,20,96,384],[514,132,272,96]]
theorem q3n41c9_eq : shortlistM 9 sc3 q3n41 = q3n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n41c3 : List (List Nat) := [[12,528,96,384],[20,520,96,384],[36,136,528,320],[132,520,272,96],[260,136,528,96],[516,136,272,96]]
theorem q3n41c3_eq : shortlistM 3 sc3 q3n41 = q3n41c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n41_ok : split4 9 3 sc3 q3n41=true := by
  unfold split4; rw [q3n41c3_eq,q3n41c9_eq]; decide +kernel
def q3n42 : List Nat := [513,132,72,288]
def q3n42c9 : List (List Nat) := [[18,260,544,192],[258,20,544,192]]
theorem q3n42c9_eq : shortlistM 9 sc3 q3n42 = q3n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n42c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192]]
theorem q3n42c3_eq : shortlistM 3 sc3 q3n42 = q3n42c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n42_ok : split4 9 3 sc3 q3n42=true := by
  unfold split4; rw [q3n42c3_eq,q3n42c9_eq]; decide +kernel
def q3n43 : List Nat := [513,132,264,96]
def q3n43c9 : List (List Nat) := [[18,68,544,384],[514,20,160,320]]
theorem q3n43c9_eq : shortlistM 9 sc3 q3n43 = q3n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n43c3 : List (List Nat) := [[20,72,544,384],[20,520,160,320]]
theorem q3n43c3_eq : shortlistM 3 sc3 q3n43 = q3n43c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n43_ok : split4 9 3 sc3 q3n43=true := by
  unfold split4; rw [q3n43c3_eq,q3n43c9_eq]; decide +kernel
def q3n44 : List Nat := [513,260,72,160]
def q3n44c9 : List (List Nat) := [[18,516,288,192],[514,20,288,192],[514,36,272,192]]
theorem q3n44c9_eq : shortlistM 9 sc3 q3n44 = q3n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n44c3 : List (List Nat) := [[20,520,288,192],[36,520,272,192]]
theorem q3n44c3_eq : shortlistM 3 sc3 q3n44 = q3n44c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n44_ok : split4 9 3 sc3 q3n44=true := by
  unfold split4; rw [q3n44c3_eq,q3n44c9_eq]; decide +kernel
def q3n45 : List Nat := [513,260,136,96]
def q3n45c9 : List (List Nat) := [[514,20,288,192],[514,36,272,192],[514,68,272,160]]
theorem q3n45c9_eq : shortlistM 9 sc3 q3n45 = q3n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n45c3 : List (List Nat) := [[20,520,288,192],[36,520,272,192],[68,520,272,160]]
theorem q3n45c3_eq : shortlistM 3 sc3 q3n45 = q3n45c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
theorem q3n45_ok : split4 9 3 sc3 q3n45=true := by
  unfold split4; rw [q3n45c3_eq,q3n45c9_eq]; decide +kernel
theorem q3neighbors : (okMatch 4 (domain 18)).filter (looseApart sc3) = [q3n0,q3n1,q3n2,q3n3,q3n4,q3n5,q3n6,q3n7,q3n8,q3n9,q3n10,q3n11,q3n12,q3n13,q3n14,q3n15,q3n16,q3n17,q3n18,q3n19,q3n20,q3n21,q3n22,q3n23,q3n24,q3n25,q3n26,q3n27,q3n28,q3n29,q3n30,q3n31,q3n32,q3n33,q3n34,q3n35,q3n36,q3n37,q3n38,q3n39,q3n40,q3n41,q3n42,q3n43,q3n44,q3n45] := by rw [opts18_eq]; decide +kernel
theorem q3ok : checkFirst4 9 18 3 sc3=true := by
  unfold checkFirst4; rw [q3neighbors]; simp only [List.all_cons,List.all_nil,q3n0_ok,q3n1_ok,q3n2_ok,q3n3_ok,q3n4_ok,q3n5_ok,q3n6_ok,q3n7_ok,q3n8_ok,q3n9_ok,q3n10_ok,q3n11_ok,q3n12_ok,q3n13_ok,q3n14_ok,q3n15_ok,q3n16_ok,q3n17_ok,q3n18_ok,q3n19_ok,q3n20_ok,q3n21_ok,q3n22_ok,q3n23_ok,q3n24_ok,q3n25_ok,q3n26_ok,q3n27_ok,q3n28_ok,q3n29_ok,q3n30_ok,q3n31_ok,q3n32_ok,q3n33_ok,q3n34_ok,q3n35_ok,q3n36_ok,q3n37_ok,q3n38_ok,q3n39_ok,q3n40_ok,q3n41_ok,q3n42_ok,q3n43_ok,q3n44_ok,q3n45_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X18
