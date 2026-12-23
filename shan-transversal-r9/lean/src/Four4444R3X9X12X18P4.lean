import Four4444R3X9X12X18Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X18
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc4 : List Nat := [65,130,272,544]
def q4ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,132,96,768],[18,132,288,576],[18,260,96,640],[18,260,160,576],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,528,384],[66,132,48,768],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,144,288],[258,20,96,640],[258,20,160,576],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,48,576],[258,132,528,96],[258,516,48,192],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160],[514,260,144,96]]
theorem q4ac9_eq : (opts9.filter (looseApart sc4)) = q4ac9 := by decide +kernel
def q4ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,136,96,768],[20,136,288,576],[20,264,96,640],[20,264,160,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[68,136,48,768],[68,136,528,288],[68,264,48,640],[68,264,528,160],[68,520,48,384],[68,520,144,288],[132,72,48,768],[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,48,320],[132,520,80,288],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160],[516,264,144,96]]
theorem q4ac3_eq : (opts3.filter (looseApart sc4)) = q4ac3 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [33,12,192,768]
def q4n0c9 : List (List Nat) := []
theorem q4n0c9_eq : shortlistM 9 sc4 q4n0 = q4n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n0c3 : List (List Nat) := []
theorem q4n0c3_eq : shortlistM 3 sc4 q4n0 = q4n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n0_ok : split4 9 3 sc4 q4n0=true := by
  unfold split4; rw [q4n0c3_eq,q4n0c9_eq]; decide +kernel
def q4n1 : List Nat := [33,12,320,640]
def q4n1c9 : List (List Nat) := []
theorem q4n1c9_eq : shortlistM 9 sc4 q4n1 = q4n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n1c3 : List (List Nat) := []
theorem q4n1c3_eq : shortlistM 3 sc4 q4n1 = q4n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n1_ok : split4 9 3 sc4 q4n1=true := by
  unfold split4; rw [q4n1c3_eq,q4n1c9_eq]; decide +kernel
def q4n2 : List Nat := [33,12,576,384]
def q4n2c9 : List (List Nat) := []
theorem q4n2c9_eq : shortlistM 9 sc4 q4n2 = q4n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n2c3 : List (List Nat) := []
theorem q4n2c3_eq : shortlistM 3 sc4 q4n2 = q4n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n2_ok : split4 9 3 sc4 q4n2=true := by
  unfold split4; rw [q4n2c3_eq,q4n2c9_eq]; decide +kernel
def q4n3 : List Nat := [33,68,136,768]
def q4n3c9 : List (List Nat) := [[66,260,528,160],[514,260,48,192]]
theorem q4n3c9_eq : shortlistM 9 sc4 q4n3 = q4n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n3c3 : List (List Nat) := [[260,72,528,160],[260,520,48,192],[516,264,48,192]]
theorem q4n3c3_eq : shortlistM 3 sc4 q4n3 = q4n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n3_ok : split4 9 3 sc4 q4n3=true := by
  unfold split4; rw [q4n3c3_eq,q4n3c9_eq]; decide +kernel
def q4n4 : List Nat := [33,68,264,640]
def q4n4c9 : List (List Nat) := [[18,516,160,320],[514,132,48,320]]
theorem q4n4c9_eq : shortlistM 9 sc4 q4n4 = q4n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n4c3 : List (List Nat) := [[12,528,160,320],[36,136,528,320],[132,520,48,320],[516,136,48,320]]
theorem q4n4c3_eq : shortlistM 3 sc4 q4n4 = q4n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n4_ok : split4 9 3 sc4 q4n4=true := by
  unfold split4; rw [q4n4c3_eq,q4n4c9_eq]; decide +kernel
def q4n5 : List Nat := [33,68,520,384]
def q4n5c9 : List (List Nat) := [[514,36,144,320],[514,132,48,320]]
theorem q4n5c9_eq : shortlistM 9 sc4 q4n5 = q4n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n5c3 : List (List Nat) := [[36,264,144,576],[132,264,48,576],[260,136,48,576]]
theorem q4n5c3_eq : shortlistM 3 sc4 q4n5 = q4n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n5_ok : split4 9 3 sc4 q4n5=true := by
  unfold split4; rw [q4n5c3_eq,q4n5c9_eq]; decide +kernel
def q4n6 : List Nat := [33,132,72,768]
def q4n6c9 : List (List Nat) := [[18,516,288,192],[514,260,48,192]]
theorem q4n6c9_eq : shortlistM 9 sc4 q4n6 = q4n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n6c3 : List (List Nat) := [[260,520,48,192],[516,136,80,288],[516,264,48,192]]
theorem q4n6c3_eq : shortlistM 3 sc4 q4n6 = q4n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n6_ok : split4 9 3 sc4 q4n6=true := by
  unfold split4; rw [q4n6c3_eq,q4n6c9_eq]; decide +kernel
def q4n7 : List Nat := [33,132,264,576]
def q4n7c9 : List (List Nat) := [[18,516,96,384],[514,20,96,384],[514,68,48,384]]
theorem q4n7c9_eq : shortlistM 9 sc4 q4n7 = q4n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n7c3 : List (List Nat) := [[20,520,96,384],[68,520,48,384],[516,72,48,384]]
theorem q4n7c3_eq : shortlistM 3 sc4 q4n7 = q4n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n7_ok : split4 9 3 sc4 q4n7=true := by
  unfold split4; rw [q4n7c3_eq,q4n7c9_eq]; decide +kernel
def q4n8 : List Nat := [33,132,520,320]
def q4n8c9 : List (List Nat) := [[18,68,288,640],[514,68,48,384]]
theorem q4n8c9_eq : shortlistM 9 sc4 q4n8 = q4n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n8c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[68,264,48,640],[260,72,48,640]]
theorem q4n8c3_eq : shortlistM 3 sc4 q4n8 = q4n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n8_ok : split4 9 3 sc4 q4n8=true := by
  unfold split4; rw [q4n8c3_eq,q4n8c9_eq]; decide +kernel
def q4n9 : List Nat := [33,260,72,640]
def q4n9c9 : List (List Nat) := [[514,132,48,320],[514,132,80,288]]
theorem q4n9c9_eq : shortlistM 9 sc4 q4n9 = q4n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n9c3 : List (List Nat) := [[36,136,80,768],[132,520,48,320],[132,520,80,288],[516,136,48,320],[516,136,80,288]]
theorem q4n9c3_eq : shortlistM 3 sc4 q4n9 = q4n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n9_ok : split4 9 3 sc4 q4n9=true := by
  unfold split4; rw [q4n9c3_eq,q4n9c9_eq]; decide +kernel
def q4n10 : List Nat := [33,260,136,576]
def q4n10c9 : List (List Nat) := [[514,68,48,384]]
theorem q4n10c9_eq : shortlistM 9 sc4 q4n10 = q4n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n10c3 : List (List Nat) := [[68,520,48,384],[516,72,48,384]]
theorem q4n10c3_eq : shortlistM 3 sc4 q4n10 = q4n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n10_ok : split4 9 3 sc4 q4n10=true := by
  unfold split4; rw [q4n10c3_eq,q4n10c9_eq]; decide +kernel
def q4n11 : List Nat := [33,260,520,192]
def q4n11c9 : List (List Nat) := [[514,36,80,384],[514,68,48,384],[514,132,48,320],[514,132,80,288]]
theorem q4n11c9_eq : shortlistM 9 sc4 q4n11 = q4n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n11c3 : List (List Nat) := [[36,136,80,768],[68,136,48,768],[132,72,48,768]]
theorem q4n11c3_eq : shortlistM 3 sc4 q4n11 = q4n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n11_ok : split4 9 3 sc4 q4n11=true := by
  unfold split4; rw [q4n11c3_eq,q4n11c9_eq]; decide +kernel
def q4n12 : List Nat := [33,516,72,384]
def q4n12c9 : List (List Nat) := [[258,132,48,576]]
theorem q4n12c9_eq : shortlistM 9 sc4 q4n12 = q4n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n12c3 : List (List Nat) := [[132,264,48,576],[260,136,48,576]]
theorem q4n12c3_eq : shortlistM 3 sc4 q4n12 = q4n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n12_ok : split4 9 3 sc4 q4n12=true := by
  unfold split4; rw [q4n12c3_eq,q4n12c9_eq]; decide +kernel
def q4n13 : List Nat := [33,516,136,320]
def q4n13c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,260,48,640],[66,260,528,160],[258,68,48,640],[258,68,528,160]]
theorem q4n13c9_eq : shortlistM 9 sc4 q4n13 = q4n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n13c3 : List (List Nat) := [[20,72,160,768],[68,264,48,640],[68,264,528,160],[260,72,48,640],[260,72,528,160]]
theorem q4n13c3_eq : shortlistM 3 sc4 q4n13 = q4n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n13_ok : split4 9 3 sc4 q4n13=true := by
  unfold split4; rw [q4n13c3_eq,q4n13c9_eq]; decide +kernel
def q4n14 : List Nat := [33,516,264,192]
def q4n14c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,132,48,768]]
theorem q4n14c9_eq : shortlistM 9 sc4 q4n14 = q4n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n14c3 : List (List Nat) := [[20,72,160,768],[68,136,48,768],[132,72,48,768]]
theorem q4n14c3_eq : shortlistM 3 sc4 q4n14 = q4n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n14_ok : split4 9 3 sc4 q4n14=true := by
  unfold split4; rw [q4n14c3_eq,q4n14c9_eq]; decide +kernel
def q4n15 : List Nat := [129,12,96,768]
def q4n15c9 : List (List Nat) := []
theorem q4n15c9_eq : shortlistM 9 sc4 q4n15 = q4n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n15c3 : List (List Nat) := []
theorem q4n15c3_eq : shortlistM 3 sc4 q4n15 = q4n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n15_ok : split4 9 3 sc4 q4n15=true := by
  unfold split4; rw [q4n15c3_eq,q4n15c9_eq]; decide +kernel
def q4n16 : List Nat := [129,12,288,576]
def q4n16c9 : List (List Nat) := [[258,20,96,640],[514,20,96,384]]
theorem q4n16c9_eq : shortlistM 9 sc4 q4n16 = q4n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n16c3 : List (List Nat) := [[20,264,96,640],[20,520,96,384]]
theorem q4n16c3_eq : shortlistM 3 sc4 q4n16 = q4n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n16_ok : split4 9 3 sc4 q4n16=true := by
  unfold split4; rw [q4n16c3_eq,q4n16c9_eq]; decide +kernel
def q4n17 : List Nat := [129,36,72,768]
def q4n17c9 : List (List Nat) := [[514,260,48,192]]
theorem q4n17c9_eq : shortlistM 9 sc4 q4n17 = q4n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n17c3 : List (List Nat) := [[12,528,288,192],[260,520,48,192]]
theorem q4n17c3_eq : shortlistM 3 sc4 q4n17 = q4n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n17_ok : split4 9 3 sc4 q4n17=true := by
  unfold split4; rw [q4n17c3_eq,q4n17c9_eq]; decide +kernel
def q4n18 : List Nat := [129,36,264,576]
def q4n18c9 : List (List Nat) := [[258,20,96,640],[514,20,96,384]]
theorem q4n18c9_eq : shortlistM 9 sc4 q4n18 = q4n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n18c3 : List (List Nat) := [[12,528,96,384],[20,520,96,384]]
theorem q4n18c3_eq : shortlistM 3 sc4 q4n18 = q4n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n18_ok : split4 9 3 sc4 q4n18=true := by
  unfold split4; rw [q4n18c3_eq,q4n18c9_eq]; decide +kernel
def q4n19 : List Nat := [129,36,520,320]
def q4n19c9 : List (List Nat) := [[66,20,288,640],[66,260,48,640]]
theorem q4n19c9_eq : shortlistM 9 sc4 q4n19 = q4n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n19c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[260,72,48,640]]
theorem q4n19c3_eq : shortlistM 3 sc4 q4n19 = q4n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n19_ok : split4 9 3 sc4 q4n19=true := by
  unfold split4; rw [q4n19c3_eq,q4n19c9_eq]; decide +kernel
def q4n20 : List Nat := [129,68,520,288]
def q4n20c9 : List (List Nat) := [[514,36,144,320],[514,132,48,320]]
theorem q4n20c9_eq : shortlistM 9 sc4 q4n20 = q4n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n20c3 : List (List Nat) := [[36,136,528,320]]
theorem q4n20c3_eq : shortlistM 3 sc4 q4n20 = q4n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n20_ok : split4 9 3 sc4 q4n20=true := by
  unfold split4; rw [q4n20c3_eq,q4n20c9_eq]; decide +kernel
def q4n21 : List Nat := [129,260,520,96]
def q4n21c9 : List (List Nat) := [[514,36,80,384],[514,132,48,320],[514,132,80,288]]
theorem q4n21c9_eq : shortlistM 9 sc4 q4n21 = q4n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n21c3 : List (List Nat) := []
theorem q4n21c3_eq : shortlistM 3 sc4 q4n21 = q4n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n21_ok : split4 9 3 sc4 q4n21=true := by
  unfold split4; rw [q4n21c3_eq,q4n21c9_eq]; decide +kernel
def q4n22 : List Nat := [129,516,72,288]
def q4n22c9 : List (List Nat) := [[66,132,48,768]]
theorem q4n22c9_eq : shortlistM 9 sc4 q4n22 = q4n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n22c3 : List (List Nat) := [[36,136,80,768]]
theorem q4n22c3_eq : shortlistM 3 sc4 q4n22 = q4n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n22_ok : split4 9 3 sc4 q4n22=true := by
  unfold split4; rw [q4n22c3_eq,q4n22c9_eq]; decide +kernel
def q4n23 : List Nat := [129,516,264,96]
def q4n23c9 : List (List Nat) := []
theorem q4n23c9_eq : shortlistM 9 sc4 q4n23 = q4n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n23c3 : List (List Nat) := []
theorem q4n23c3_eq : shortlistM 3 sc4 q4n23 = q4n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n23_ok : split4 9 3 sc4 q4n23=true := by
  unfold split4; rw [q4n23c3_eq,q4n23c9_eq]; decide +kernel
def q4n24 : List Nat := [257,12,96,640]
def q4n24c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[66,36,528,384],[66,132,528,288],[258,36,144,576],[258,36,528,192],[258,132,48,576],[514,36,80,384],[514,36,144,320],[514,132,48,320],[514,132,80,288]]
theorem q4n24c9_eq : shortlistM 9 sc4 q4n24 = q4n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n24c3 : List (List Nat) := [[36,264,144,576],[36,264,528,192],[132,264,48,576]]
theorem q4n24c3_eq : shortlistM 3 sc4 q4n24 = q4n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n24_ok : split4 9 3 sc4 q4n24=true := by
  unfold split4; rw [q4n24c3_eq,q4n24c9_eq]; decide +kernel
def q4n25 : List Nat := [257,12,160,576]
def q4n25c9 : List (List Nat) := [[18,516,96,384],[66,516,48,384],[258,20,96,640],[258,68,48,640],[258,516,48,192],[258,516,144,96],[514,20,96,384],[514,68,48,384]]
theorem q4n25c9_eq : shortlistM 9 sc4 q4n25 = q4n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n25c3 : List (List Nat) := [[20,264,96,640],[68,264,48,640],[516,264,48,192],[516,264,144,96]]
theorem q4n25c3_eq : shortlistM 3 sc4 q4n25 = q4n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n25_ok : split4 9 3 sc4 q4n25=true := by
  unfold split4; rw [q4n25c3_eq,q4n25c9_eq]; decide +kernel
def q4n26 : List Nat := [257,36,72,640]
def q4n26c9 : List (List Nat) := [[18,516,288,192],[66,132,528,288],[258,516,48,192],[514,132,80,288]]
theorem q4n26c9_eq : shortlistM 9 sc4 q4n26 = q4n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n26c3 : List (List Nat) := [[12,528,288,192],[132,520,80,288],[516,136,80,288],[516,264,48,192]]
theorem q4n26c3_eq : shortlistM 3 sc4 q4n26 = q4n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n26_ok : split4 9 3 sc4 q4n26=true := by
  unfold split4; rw [q4n26c3_eq,q4n26c9_eq]; decide +kernel
def q4n27 : List Nat := [257,36,136,576]
def q4n27c9 : List (List Nat) := [[66,516,48,384],[258,68,48,640],[258,516,48,192],[514,68,48,384]]
theorem q4n27c9_eq : shortlistM 9 sc4 q4n27 = q4n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n27c3 : List (List Nat) := [[68,264,48,640],[68,520,48,384],[516,72,48,384],[516,264,48,192]]
theorem q4n27c3_eq : shortlistM 3 sc4 q4n27 = q4n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n27_ok : split4 9 3 sc4 q4n27=true := by
  unfold split4; rw [q4n27c3_eq,q4n27c9_eq]; decide +kernel
def q4n28 : List Nat := [257,36,520,192]
def q4n28c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[66,132,528,288],[514,68,48,384],[514,68,144,288],[514,132,80,288]]
theorem q4n28c9_eq : shortlistM 9 sc4 q4n28 = q4n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n28c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[68,136,528,288],[132,72,528,288]]
theorem q4n28c3_eq : shortlistM 3 sc4 q4n28 = q4n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n28_ok : split4 9 3 sc4 q4n28=true := by
  unfold split4; rw [q4n28c3_eq,q4n28c9_eq]; decide +kernel
def q4n29 : List Nat := [257,68,520,160]
def q4n29c9 : List (List Nat) := [[514,36,144,320],[514,132,48,320]]
theorem q4n29c9_eq : shortlistM 9 sc4 q4n29 = q4n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n29c3 : List (List Nat) := [[36,136,528,320],[516,136,48,320]]
theorem q4n29c3_eq : shortlistM 3 sc4 q4n29 = q4n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n29_ok : split4 9 3 sc4 q4n29=true := by
  unfold split4; rw [q4n29c3_eq,q4n29c9_eq]; decide +kernel
def q4n30 : List Nat := [257,132,520,96]
def q4n30c9 : List (List Nat) := [[514,36,80,384],[514,68,48,384],[514,68,144,288]]
theorem q4n30c9_eq : shortlistM 9 sc4 q4n30 = q4n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n30c3 : List (List Nat) := []
theorem q4n30c3_eq : shortlistM 3 sc4 q4n30 = q4n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n30_ok : split4 9 3 sc4 q4n30=true := by
  unfold split4; rw [q4n30c3_eq,q4n30c9_eq]; decide +kernel
def q4n31 : List Nat := [257,516,72,160]
def q4n31c9 : List (List Nat) := [[66,132,48,768]]
theorem q4n31c9_eq : shortlistM 9 sc4 q4n31 = q4n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n31c3 : List (List Nat) := [[36,136,80,768],[68,136,48,768]]
theorem q4n31c3_eq : shortlistM 3 sc4 q4n31 = q4n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n31_ok : split4 9 3 sc4 q4n31=true := by
  unfold split4; rw [q4n31c3_eq,q4n31c9_eq]; decide +kernel
def q4n32 : List Nat := [257,516,136,96]
def q4n32c9 : List (List Nat) := [[258,68,528,160]]
theorem q4n32c9_eq : shortlistM 9 sc4 q4n32 = q4n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n32c3 : List (List Nat) := [[68,264,528,160]]
theorem q4n32c3_eq : shortlistM 3 sc4 q4n32 = q4n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n32_ok : split4 9 3 sc4 q4n32=true := by
  unfold split4; rw [q4n32c3_eq,q4n32c9_eq]; decide +kernel
def q4n33 : List Nat := [513,12,96,384]
def q4n33c9 : List (List Nat) := [[258,36,144,576],[514,36,144,320]]
theorem q4n33c9_eq : shortlistM 9 sc4 q4n33 = q4n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n33c3 : List (List Nat) := [[36,264,144,576]]
theorem q4n33c3_eq : shortlistM 3 sc4 q4n33 = q4n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n33_ok : split4 9 3 sc4 q4n33=true := by
  unfold split4; rw [q4n33c3_eq,q4n33c9_eq]; decide +kernel
def q4n34 : List Nat := [513,12,160,320]
def q4n34c9 : List (List Nat) := [[18,260,96,640],[66,20,288,640],[66,260,48,640],[258,20,96,640],[514,20,96,384]]
theorem q4n34c9_eq : shortlistM 9 sc4 q4n34 = q4n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n34c3 : List (List Nat) := [[20,264,96,640]]
theorem q4n34c3_eq : shortlistM 3 sc4 q4n34 = q4n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n34_ok : split4 9 3 sc4 q4n34=true := by
  unfold split4; rw [q4n34c3_eq,q4n34c9_eq]; decide +kernel
def q4n35 : List Nat := [513,12,288,192]
def q4n35c9 : List (List Nat) := [[18,36,320,640],[66,20,160,768],[66,36,144,768],[66,36,528,384],[514,20,96,384],[514,20,160,320],[514,36,80,384],[514,36,144,320]]
theorem q4n35c9_eq : shortlistM 9 sc4 q4n35 = q4n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n35c3 : List (List Nat) := [[20,72,160,768],[20,136,96,768],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,528,320]]
theorem q4n35c3_eq : shortlistM 3 sc4 q4n35 = q4n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n35_ok : split4 9 3 sc4 q4n35=true := by
  unfold split4; rw [q4n35c3_eq,q4n35c9_eq]; decide +kernel
def q4n36 : List Nat := [513,36,72,384]
def q4n36c9 : List (List Nat) := []
theorem q4n36c9_eq : shortlistM 9 sc4 q4n36 = q4n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n36c3 : List (List Nat) := []
theorem q4n36c3_eq : shortlistM 3 sc4 q4n36 = q4n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n36_ok : split4 9 3 sc4 q4n36=true := by
  unfold split4; rw [q4n36c3_eq,q4n36c9_eq]; decide +kernel
def q4n37 : List Nat := [513,36,136,320]
def q4n37c9 : List (List Nat) := [[66,20,288,640],[66,260,48,640],[66,260,528,160]]
theorem q4n37c9_eq : shortlistM 9 sc4 q4n37 = q4n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n37c3 : List (List Nat) := [[20,72,288,640],[260,72,48,640],[260,72,528,160]]
theorem q4n37c3_eq : shortlistM 3 sc4 q4n37 = q4n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n37_ok : split4 9 3 sc4 q4n37=true := by
  unfold split4; rw [q4n37c3_eq,q4n37c9_eq]; decide +kernel
def q4n38 : List Nat := [513,36,264,192]
def q4n38c9 : List (List Nat) := [[66,20,288,640],[514,20,96,384]]
theorem q4n38c9_eq : shortlistM 9 sc4 q4n38 = q4n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n38c3 : List (List Nat) := [[12,528,96,384],[20,72,288,640]]
theorem q4n38c3_eq : shortlistM 3 sc4 q4n38 = q4n38c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n38_ok : split4 9 3 sc4 q4n38=true := by
  unfold split4; rw [q4n38c3_eq,q4n38c9_eq]; decide +kernel
def q4n39 : List Nat := [513,68,136,288]
def q4n39c9 : List (List Nat) := [[66,260,528,160]]
theorem q4n39c9_eq : shortlistM 9 sc4 q4n39 = q4n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n39c3 : List (List Nat) := [[260,72,528,160]]
theorem q4n39c3_eq : shortlistM 3 sc4 q4n39 = q4n39c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n39_ok : split4 9 3 sc4 q4n39=true := by
  unfold split4; rw [q4n39c3_eq,q4n39c9_eq]; decide +kernel
def q4n40 : List Nat := [513,68,264,160]
def q4n40c9 : List (List Nat) := []
theorem q4n40c9_eq : shortlistM 9 sc4 q4n40 = q4n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n40c3 : List (List Nat) := [[36,136,528,320],[260,136,528,96],[516,136,48,320]]
theorem q4n40c3_eq : shortlistM 3 sc4 q4n40 = q4n40c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n40_ok : split4 9 3 sc4 q4n40=true := by
  unfold split4; rw [q4n40c3_eq,q4n40c9_eq]; decide +kernel
def q4n41 : List Nat := [513,132,72,288]
def q4n41c9 : List (List Nat) := []
theorem q4n41c9_eq : shortlistM 9 sc4 q4n41 = q4n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n41c3 : List (List Nat) := []
theorem q4n41c3_eq : shortlistM 3 sc4 q4n41 = q4n41c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n41_ok : split4 9 3 sc4 q4n41=true := by
  unfold split4; rw [q4n41c3_eq,q4n41c9_eq]; decide +kernel
def q4n42 : List Nat := [513,132,264,96]
def q4n42c9 : List (List Nat) := []
theorem q4n42c9_eq : shortlistM 9 sc4 q4n42 = q4n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n42c3 : List (List Nat) := []
theorem q4n42c3_eq : shortlistM 3 sc4 q4n42 = q4n42c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n42_ok : split4 9 3 sc4 q4n42=true := by
  unfold split4; rw [q4n42c3_eq,q4n42c9_eq]; decide +kernel
def q4n43 : List Nat := [513,260,72,160]
def q4n43c9 : List (List Nat) := []
theorem q4n43c9_eq : shortlistM 9 sc4 q4n43 = q4n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n43c3 : List (List Nat) := [[36,136,80,768],[516,136,48,320],[516,136,80,288]]
theorem q4n43c3_eq : shortlistM 3 sc4 q4n43 = q4n43c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n43_ok : split4 9 3 sc4 q4n43=true := by
  unfold split4; rw [q4n43c3_eq,q4n43c9_eq]; decide +kernel
def q4n44 : List Nat := [513,260,136,96]
def q4n44c9 : List (List Nat) := []
theorem q4n44c9_eq : shortlistM 9 sc4 q4n44 = q4n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n44c3 : List (List Nat) := []
theorem q4n44c3_eq : shortlistM 3 sc4 q4n44 = q4n44c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n44_ok : split4 9 3 sc4 q4n44=true := by
  unfold split4; rw [q4n44c3_eq,q4n44c9_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 18)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20,q4n21,q4n22,q4n23,q4n24,q4n25,q4n26,q4n27,q4n28,q4n29,q4n30,q4n31,q4n32,q4n33,q4n34,q4n35,q4n36,q4n37,q4n38,q4n39,q4n40,q4n41,q4n42,q4n43,q4n44] := by rw [opts18_eq]; decide +kernel
theorem q4ok : checkFirst4 9 18 3 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,q4n21_ok,q4n22_ok,q4n23_ok,q4n24_ok,q4n25_ok,q4n26_ok,q4n27_ok,q4n28_ok,q4n29_ok,q4n30_ok,q4n31_ok,q4n32_ok,q4n33_ok,q4n34_ok,q4n35_ok,q4n36_ok,q4n37_ok,q4n38_ok,q4n39_ok,q4n40_ok,q4n41_ok,q4n42_ok,q4n43_ok,q4n44_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X18
