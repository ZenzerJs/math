import Four4444R3X9X20X34Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X20X34
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc1 : List Nat := [65,130,264,544]
def q1ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,132,96,768],[18,132,288,576],[18,260,96,640],[18,260,160,576],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[258,20,96,640],[258,20,160,576],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,48,576],[258,132,528,96],[258,516,48,192],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,132,272,96],[514,260,48,192],[514,260,80,160],[514,260,144,96]]
theorem q1ac9_eq : (opts9.filter (looseApart sc1)) = q1ac9 := by decide +kernel
def q1ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,136,96,768],[20,136,288,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,48,768],[68,136,528,288],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,72,48,768],[132,72,528,288],[132,520,48,320],[132,520,80,288],[132,520,272,96],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,136,272,96]]
theorem q1ac3_eq : (opts3.filter (looseApart sc1)) = q1ac3 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [129,12,80,768]
def q1n0c9 : List (List Nat) := [[18,516,288,192],[258,516,48,192],[514,260,48,192]]
theorem q1n0c9_eq : shortlistM 9 sc1 q1n0 = q1n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n0c3 : List (List Nat) := [[260,520,48,192]]
theorem q1n0c3_eq : shortlistM 3 sc1 q1n0 = q1n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n0_ok : split4 9 3 sc1 q1n0=true := by
  unfold split4; rw [q1n0c3_eq,q1n0c9_eq]; decide +kernel
def q1n1 : List Nat := [129,12,272,576]
def q1n1c9 : List (List Nat) := [[514,20,96,384]]
theorem q1n1c9_eq : shortlistM 9 sc1 q1n1 = q1n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n1c3 : List (List Nat) := [[20,520,96,384]]
theorem q1n1c3_eq : shortlistM 3 sc1 q1n1 = q1n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n1_ok : split4 9 3 sc1 q1n1=true := by
  unfold split4; rw [q1n1c3_eq,q1n1c9_eq]; decide +kernel
def q1n2 : List Nat := [129,12,528,320]
def q1n2c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[258,68,48,640]]
theorem q1n2c9_eq : shortlistM 9 sc1 q1n2 = q1n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n2c3 : List (List Nat) := [[20,72,288,640]]
theorem q1n2c3_eq : shortlistM 3 sc1 q1n2 = q1n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n2_ok : split4 9 3 sc1 q1n2=true := by
  unfold split4; rw [q1n2c3_eq,q1n2c9_eq]; decide +kernel
def q1n3 : List Nat := [129,20,72,768]
def q1n3c9 : List (List Nat) := [[18,260,160,576],[18,516,160,320],[18,516,288,192],[66,260,528,160],[258,516,48,192],[258,516,80,160],[514,260,48,192],[514,260,80,160]]
theorem q1n3c9_eq : shortlistM 9 sc1 q1n3 = q1n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n3c3 : List (List Nat) := [[12,528,160,320],[12,528,288,192],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,136,48,320],[516,136,80,288]]
theorem q1n3c3_eq : shortlistM 3 sc1 q1n3 = q1n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n3_ok : split4 9 3 sc1 q1n3=true := by
  unfold split4; rw [q1n3c3_eq,q1n3c9_eq]; decide +kernel
def q1n4 : List Nat := [129,20,520,320]
def q1n4c9 : List (List Nat) := [[18,260,160,576],[66,260,528,160],[258,68,528,160],[514,68,272,160],[514,260,48,192],[514,260,80,160]]
theorem q1n4c9_eq : shortlistM 9 sc1 q1n4 = q1n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n4c3 : List (List Nat) := [[12,272,160,576],[12,528,288,192],[260,72,528,160]]
theorem q1n4c3_eq : shortlistM 3 sc1 q1n4 = q1n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n4_ok : split4 9 3 sc1 q1n4=true := by
  unfold split4; rw [q1n4c3_eq,q1n4c9_eq]; decide +kernel
def q1n5 : List Nat := [129,68,520,272]
def q1n5c9 : List (List Nat) := [[18,260,160,576],[66,260,528,160],[514,20,160,320],[514,36,144,320],[514,260,80,160],[514,260,144,96]]
theorem q1n5c9_eq : shortlistM 9 sc1 q1n5 = q1n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n5c3 : List (List Nat) := [[12,528,160,320]]
theorem q1n5c3_eq : shortlistM 3 sc1 q1n5 = q1n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n5_ok : split4 9 3 sc1 q1n5=true := by
  unfold split4; rw [q1n5c3_eq,q1n5c9_eq]; decide +kernel
def q1n6 : List Nat := [129,260,72,528]
def q1n6c9 : List (List Nat) := []
theorem q1n6c9_eq : shortlistM 9 sc1 q1n6 = q1n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n6c3 : List (List Nat) := [[36,136,80,768],[68,136,48,768],[516,136,48,320],[516,136,80,288]]
theorem q1n6c3_eq : shortlistM 3 sc1 q1n6 = q1n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n6_ok : split4 9 3 sc1 q1n6=true := by
  unfold split4; rw [q1n6c3_eq,q1n6c9_eq]; decide +kernel
def q1n7 : List Nat := [129,260,520,80]
def q1n7c9 : List (List Nat) := [[514,132,48,320]]
theorem q1n7c9_eq : shortlistM 9 sc1 q1n7 = q1n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n7c3 : List (List Nat) := [[132,72,48,768]]
theorem q1n7c3_eq : shortlistM 3 sc1 q1n7 = q1n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n7_ok : split4 9 3 sc1 q1n7=true := by
  unfold split4; rw [q1n7c3_eq,q1n7c9_eq]; decide +kernel
def q1n8 : List Nat := [129,516,72,272]
def q1n8c9 : List (List Nat) := [[18,68,160,768],[18,260,160,576],[66,20,160,768],[66,260,528,160],[258,20,160,576],[258,68,528,160],[514,260,80,160]]
theorem q1n8c9_eq : shortlistM 9 sc1 q1n8 = q1n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n8c3 : List (List Nat) := [[12,80,160,768],[260,520,80,160]]
theorem q1n8c3_eq : shortlistM 3 sc1 q1n8 = q1n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n8_ok : split4 9 3 sc1 q1n8=true := by
  unfold split4; rw [q1n8c3_eq,q1n8c9_eq]; decide +kernel
def q1n9 : List Nat := [257,12,80,640]
def q1n9c9 : List (List Nat) := [[18,36,192,768],[18,132,288,576],[18,516,288,192],[66,36,144,768],[66,132,528,288],[66,516,144,288],[258,36,144,576],[258,36,528,192],[514,36,144,320],[514,68,144,288]]
theorem q1n9c9_eq : shortlistM 9 sc1 q1n9 = q1n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n9c3 : List (List Nat) := [[36,72,144,768],[36,520,144,320],[68,520,144,288],[132,72,528,288],[516,72,144,288]]
theorem q1n9c3_eq : shortlistM 3 sc1 q1n9 = q1n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n9_ok : split4 9 3 sc1 q1n9=true := by
  unfold split4; rw [q1n9c3_eq,q1n9c9_eq]; decide +kernel
def q1n10 : List Nat := [257,12,144,576]
def q1n10c9 : List (List Nat) := []
theorem q1n10c9_eq : shortlistM 9 sc1 q1n10 = q1n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n10c3 : List (List Nat) := []
theorem q1n10c3_eq : shortlistM 3 sc1 q1n10 = q1n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n10_ok : split4 9 3 sc1 q1n10=true := by
  unfold split4; rw [q1n10c3_eq,q1n10c9_eq]; decide +kernel
def q1n11 : List Nat := [257,12,528,192]
def q1n11c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[66,20,288,640],[66,36,144,768],[66,516,144,288],[514,36,144,320],[514,68,144,288]]
theorem q1n11c9_eq : shortlistM 9 sc1 q1n11 = q1n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n11c3 : List (List Nat) := [[20,72,288,640],[20,136,288,576],[36,72,144,768],[36,136,80,768],[36,520,144,320],[68,520,144,288],[516,72,144,288],[516,136,80,288]]
theorem q1n11c3_eq : shortlistM 3 sc1 q1n11 = q1n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n11_ok : split4 9 3 sc1 q1n11=true := by
  unfold split4; rw [q1n11c3_eq,q1n11c9_eq]; decide +kernel
def q1n12 : List Nat := [257,20,72,640]
def q1n12c9 : List (List Nat) := [[18,132,288,576],[18,516,160,320],[18,516,288,192],[66,132,528,288],[258,36,528,192],[258,68,528,160]]
theorem q1n12c9_eq : shortlistM 9 sc1 q1n12 = q1n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n12c3 : List (List Nat) := [[12,528,160,320],[12,528,288,192],[36,136,528,320],[68,136,528,288]]
theorem q1n12c3_eq : shortlistM 3 sc1 q1n12 = q1n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n12_ok : split4 9 3 sc1 q1n12=true := by
  unfold split4; rw [q1n12c3_eq,q1n12c9_eq]; decide +kernel
def q1n13 : List Nat := [257,20,136,576]
def q1n13c9 : List (List Nat) := [[258,132,528,96]]
theorem q1n13c9_eq : shortlistM 9 sc1 q1n13 = q1n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n13c3 : List (List Nat) := []
theorem q1n13c3_eq : shortlistM 3 sc1 q1n13 = q1n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n13_ok : split4 9 3 sc1 q1n13=true := by
  unfold split4; rw [q1n13c3_eq,q1n13c9_eq]; decide +kernel
def q1n14 : List Nat := [257,20,520,192]
def q1n14c9 : List (List Nat) := [[18,132,288,576],[18,516,160,320],[66,516,144,288],[514,36,144,320],[514,68,144,288],[514,132,80,288]]
theorem q1n14c9_eq : shortlistM 9 sc1 q1n14 = q1n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n14c3 : List (List Nat) := [[12,144,288,576],[516,72,144,288],[516,136,80,288]]
theorem q1n14c3_eq : shortlistM 3 sc1 q1n14 = q1n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n14_ok : split4 9 3 sc1 q1n14=true := by
  unfold split4; rw [q1n14c3_eq,q1n14c9_eq]; decide +kernel
def q1n15 : List Nat := [257,68,136,528]
def q1n15c9 : List (List Nat) := []
theorem q1n15c9_eq : shortlistM 9 sc1 q1n15 = q1n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n15c3 : List (List Nat) := []
theorem q1n15c3_eq : shortlistM 3 sc1 q1n15 = q1n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n15_ok : split4 9 3 sc1 q1n15=true := by
  unfold split4; rw [q1n15c3_eq,q1n15c9_eq]; decide +kernel
def q1n16 : List Nat := [257,68,520,144]
def q1n16c9 : List (List Nat) := [[66,36,272,640],[514,36,272,192]]
theorem q1n16c9_eq : shortlistM 9 sc1 q1n16 = q1n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n16c3 : List (List Nat) := []
theorem q1n16c3_eq : shortlistM 3 sc1 q1n16 = q1n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n16_ok : split4 9 3 sc1 q1n16=true := by
  unfold split4; rw [q1n16c3_eq,q1n16c9_eq]; decide +kernel
def q1n17 : List Nat := [257,132,72,528]
def q1n17c9 : List (List Nat) := [[18,68,288,640]]
theorem q1n17c9_eq : shortlistM 9 sc1 q1n17 = q1n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n17c3 : List (List Nat) := [[12,80,288,640],[20,136,288,576],[516,136,80,288]]
theorem q1n17c3_eq : shortlistM 3 sc1 q1n17 = q1n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n17_ok : split4 9 3 sc1 q1n17=true := by
  unfold split4; rw [q1n17c3_eq,q1n17c9_eq]; decide +kernel
def q1n18 : List Nat := [257,132,520,80]
def q1n18c9 : List (List Nat) := [[18,516,288,192],[514,20,288,192],[514,68,144,288],[514,260,48,192],[514,260,144,96]]
theorem q1n18c9_eq : shortlistM 9 sc1 q1n18 = q1n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n18c3 : List (List Nat) := [[12,144,288,576],[516,72,144,288]]
theorem q1n18c3_eq : shortlistM 3 sc1 q1n18 = q1n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n18_ok : split4 9 3 sc1 q1n18=true := by
  unfold split4; rw [q1n18c3_eq,q1n18c9_eq]; decide +kernel
def q1n19 : List Nat := [257,516,72,144]
def q1n19c9 : List (List Nat) := [[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,528,160]]
theorem q1n19c9_eq : shortlistM 9 sc1 q1n19 = q1n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n19c3 : List (List Nat) := []
theorem q1n19c3_eq : shortlistM 3 sc1 q1n19 = q1n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n19_ok : split4 9 3 sc1 q1n19=true := by
  unfold split4; rw [q1n19c3_eq,q1n19c9_eq]; decide +kernel
def q1n20 : List Nat := [257,516,136,80]
def q1n20c9 : List (List Nat) := [[18,36,192,768],[66,132,48,768],[258,36,528,192],[258,132,48,576],[514,260,48,192]]
theorem q1n20c9_eq : shortlistM 9 sc1 q1n20 = q1n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n20c3 : List (List Nat) := [[12,48,192,768],[132,72,48,768],[260,520,48,192]]
theorem q1n20c3_eq : shortlistM 3 sc1 q1n20 = q1n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n20_ok : split4 9 3 sc1 q1n20=true := by
  unfold split4; rw [q1n20c3_eq,q1n20c9_eq]; decide +kernel
def q1n21 : List Nat := [513,12,80,384]
def q1n21c9 : List (List Nat) := [[18,36,192,768],[18,132,96,768],[18,132,288,576],[258,36,144,576],[258,132,48,576],[514,36,144,320],[514,36,272,192],[514,132,48,320],[514,132,272,96],[514,260,48,192],[514,260,144,96]]
theorem q1n21c9_eq : shortlistM 9 sc1 q1n21 = q1n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n21c3 : List (List Nat) := [[36,520,144,320],[36,520,272,192],[132,520,48,320],[132,520,272,96],[260,520,48,192],[260,520,144,96]]
theorem q1n21c3_eq : shortlistM 3 sc1 q1n21 = q1n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n21_ok : split4 9 3 sc1 q1n21=true := by
  unfold split4; rw [q1n21c3_eq,q1n21c9_eq]; decide +kernel
def q1n22 : List Nat := [513,12,144,320]
def q1n22c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[258,68,48,640],[258,68,528,160],[514,20,288,192],[514,68,48,384],[514,68,272,160]]
theorem q1n22c9_eq : shortlistM 9 sc1 q1n22 = q1n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n22c3 : List (List Nat) := [[20,520,288,192],[68,520,48,384],[68,520,272,160]]
theorem q1n22c3_eq : shortlistM 3 sc1 q1n22 = q1n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n22_ok : split4 9 3 sc1 q1n22=true := by
  unfold split4; rw [q1n22c3_eq,q1n22c9_eq]; decide +kernel
def q1n23 : List Nat := [513,12,272,192]
def q1n23c9 : List (List Nat) := [[18,36,576,384],[18,68,160,768],[66,20,160,768],[66,36,144,768],[514,20,96,384],[514,20,160,320],[514,36,80,384],[514,36,144,320],[514,68,144,288]]
theorem q1n23c9_eq : shortlistM 9 sc1 q1n23 = q1n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n23c3 : List (List Nat) := [[20,520,96,384],[20,520,160,320],[36,520,80,384],[36,520,144,320],[68,520,144,288]]
theorem q1n23c3_eq : shortlistM 3 sc1 q1n23 = q1n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n23_ok : split4 9 3 sc1 q1n23=true := by
  unfold split4; rw [q1n23c3_eq,q1n23c9_eq]; decide +kernel
def q1n24 : List Nat := [513,20,72,384]
def q1n24c9 : List (List Nat) := [[18,132,288,576],[18,260,160,576],[258,132,48,576],[514,132,48,320],[514,260,48,192]]
theorem q1n24c9_eq : shortlistM 9 sc1 q1n24 = q1n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n24c3 : List (List Nat) := [[132,520,48,320],[260,136,48,576],[260,520,48,192]]
theorem q1n24c3_eq : shortlistM 3 sc1 q1n24 = q1n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n24_ok : split4 9 3 sc1 q1n24=true := by
  unfold split4; rw [q1n24c3_eq,q1n24c9_eq]; decide +kernel
def q1n25 : List Nat := [513,20,136,320]
def q1n25c9 : List (List Nat) := [[18,260,160,576],[66,260,528,160],[258,68,528,160],[514,260,48,192]]
theorem q1n25c9_eq : shortlistM 9 sc1 q1n25 = q1n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n25c3 : List (List Nat) := [[12,528,288,192],[260,72,528,160],[260,520,48,192]]
theorem q1n25c3_eq : shortlistM 3 sc1 q1n25 = q1n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n25_ok : split4 9 3 sc1 q1n25=true := by
  unfold split4; rw [q1n25c3_eq,q1n25c9_eq]; decide +kernel
def q1n26 : List Nat := [513,68,136,272]
def q1n26c9 : List (List Nat) := [[18,260,160,576],[66,260,528,160],[514,260,144,96]]
theorem q1n26c9_eq : shortlistM 9 sc1 q1n26 = q1n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n26c3 : List (List Nat) := [[260,520,144,96]]
theorem q1n26c3_eq : shortlistM 3 sc1 q1n26 = q1n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n26_ok : split4 9 3 sc1 q1n26=true := by
  unfold split4; rw [q1n26c3_eq,q1n26c9_eq]; decide +kernel
def q1n27 : List Nat := [513,132,72,272]
def q1n27c9 : List (List Nat) := [[18,260,160,576],[514,260,80,160]]
theorem q1n27c9_eq : shortlistM 9 sc1 q1n27 = q1n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n27c3 : List (List Nat) := [[260,520,80,160]]
theorem q1n27c3_eq : shortlistM 3 sc1 q1n27 = q1n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n27_ok : split4 9 3 sc1 q1n27=true := by
  unfold split4; rw [q1n27c3_eq,q1n27c9_eq]; decide +kernel
def q1n28 : List Nat := [513,260,72,144]
def q1n28c9 : List (List Nat) := [[514,132,80,288]]
theorem q1n28c9_eq : shortlistM 9 sc1 q1n28 = q1n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n28c3 : List (List Nat) := [[132,520,80,288]]
theorem q1n28c3_eq : shortlistM 3 sc1 q1n28 = q1n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n28_ok : split4 9 3 sc1 q1n28=true := by
  unfold split4; rw [q1n28c3_eq,q1n28c9_eq]; decide +kernel
def q1n29 : List Nat := [513,260,136,80]
def q1n29c9 : List (List Nat) := []
theorem q1n29c9_eq : shortlistM 9 sc1 q1n29 = q1n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n29c3 : List (List Nat) := [[132,72,48,768]]
theorem q1n29c3_eq : shortlistM 3 sc1 q1n29 = q1n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n29_ok : split4 9 3 sc1 q1n29=true := by
  unfold split4; rw [q1n29c3_eq,q1n29c9_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 34)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17,q1n18,q1n19,q1n20,q1n21,q1n22,q1n23,q1n24,q1n25,q1n26,q1n27,q1n28,q1n29] := by rw [opts34_eq]; decide +kernel
theorem q1ok : checkFirst4 9 34 3 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,q1n18_ok,q1n19_ok,q1n20_ok,q1n21_ok,q1n22_ok,q1n23_ok,q1n24_ok,q1n25_ok,q1n26_ok,q1n27_ok,q1n28_ok,q1n29_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X20X34
