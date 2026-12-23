import Four4444R3X9X10X20Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X10X20
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc1 : List Nat := [65,130,264,544]
def q1ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,132,96,768],[18,132,288,576],[18,260,96,640],[18,260,160,576],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,528,288],[66,260,48,640],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[258,20,96,640],[258,20,160,576],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,48,576],[258,132,528,96],[258,516,48,192],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,132,272,96],[514,260,48,192],[514,260,80,160],[514,260,144,96]]
theorem q1ac9_eq : (opts9.filter (looseApart sc1)) = q1ac9 := by decide +kernel
def q1ac10 : List (List Nat) := [[33,20,192,768],[33,20,320,640],[33,20,576,384],[33,68,144,768],[33,68,272,640],[33,68,528,384],[33,132,80,768],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[129,20,96,768],[129,20,288,576],[129,36,80,768],[129,36,272,576],[129,36,528,320],[129,68,48,768],[129,68,528,288],[129,260,48,576],[129,260,528,96],[129,516,48,320],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,160,576],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,48,640],[257,68,528,160],[257,132,48,576],[257,132,528,96],[257,516,48,192],[257,516,80,160],[257,516,144,96],[513,20,96,384],[513,20,160,320],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,48,384],[513,68,144,288],[513,68,272,160],[513,132,48,320],[513,132,80,288],[513,132,272,96],[513,260,48,192],[513,260,80,160],[513,260,144,96]]
theorem q1ac10_eq : (opts10.filter (looseApart sc1)) = q1ac10 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [12,48,192,768]
def q1n0c9 : List (List Nat) := [[18,516,160,320]]
theorem q1n0c9_eq : shortlistM 9 sc1 q1n0 = q1n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n0c10 : List (List Nat) := [[33,516,80,384],[129,516,80,288],[257,516,80,160]]
theorem q1n0c10_eq : shortlistM 10 sc1 q1n0 = q1n0c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n0_ok : split4 10 9 sc1 q1n0=true := by
  unfold split4; rw [q1n0c9_eq,q1n0c10_eq]; decide +kernel
def q1n1 : List Nat := [12,48,320,640]
def q1n1c9 : List (List Nat) := [[18,68,160,768],[258,68,528,160]]
theorem q1n1c9_eq : shortlistM 9 sc1 q1n1 = q1n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n1c10 : List (List Nat) := [[33,68,528,384],[129,68,528,288],[257,68,528,160]]
theorem q1n1c10_eq : shortlistM 10 sc1 q1n1 = q1n1c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n1_ok : split4 10 9 sc1 q1n1=true := by
  unfold split4; rw [q1n1c9_eq,q1n1c10_eq]; decide +kernel
def q1n2 : List Nat := [12,48,576,384]
def q1n2c9 : List (List Nat) := [[18,132,96,768],[514,132,272,96]]
theorem q1n2c9_eq : shortlistM 9 sc1 q1n2 = q1n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n2c10 : List (List Nat) := [[513,132,272,96]]
theorem q1n2c10_eq : shortlistM 10 sc1 q1n2 = q1n2c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n2_ok : split4 10 9 sc1 q1n2=true := by
  unfold split4; rw [q1n2c9_eq,q1n2c10_eq]; decide +kernel
def q1n3 : List Nat := [12,80,160,768]
def q1n3c9 : List (List Nat) := [[18,516,288,192],[258,516,48,192],[514,260,48,192]]
theorem q1n3c9_eq : shortlistM 9 sc1 q1n3 = q1n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n3c10 : List (List Nat) := [[33,516,272,192],[129,516,48,320],[257,516,48,192],[513,260,48,192]]
theorem q1n3c10_eq : shortlistM 10 sc1 q1n3 = q1n3c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n3_ok : split4 10 9 sc1 q1n3=true := by
  unfold split4; rw [q1n3c9_eq,q1n3c10_eq]; decide +kernel
def q1n4 : List Nat := [12,80,288,640]
def q1n4c9 : List (List Nat) := [[18,36,192,768],[66,36,144,768],[258,36,528,192],[514,36,144,320]]
theorem q1n4c9_eq : shortlistM 9 sc1 q1n4 = q1n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n4c10 : List (List Nat) := [[33,132,528,320],[129,36,528,320],[257,36,528,192],[513,36,144,320]]
theorem q1n4c10_eq : shortlistM 10 sc1 q1n4 = q1n4c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n4_ok : split4 10 9 sc1 q1n4=true := by
  unfold split4; rw [q1n4c9_eq,q1n4c10_eq]; decide +kernel
def q1n5 : List Nat := [12,144,96,768]
def q1n5c9 : List (List Nat) := []
theorem q1n5c9_eq : shortlistM 9 sc1 q1n5 = q1n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n5c10 : List (List Nat) := []
theorem q1n5c10_eq : shortlistM 10 sc1 q1n5 = q1n5c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n5_ok : split4 10 9 sc1 q1n5=true := by
  unfold split4; rw [q1n5c9_eq,q1n5c10_eq]; decide +kernel
def q1n6 : List Nat := [12,144,288,576]
def q1n6c9 : List (List Nat) := []
theorem q1n6c9_eq : shortlistM 9 sc1 q1n6 = q1n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n6c10 : List (List Nat) := []
theorem q1n6c10_eq : shortlistM 10 sc1 q1n6 = q1n6c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n6_ok : split4 10 9 sc1 q1n6=true := by
  unfold split4; rw [q1n6c9_eq,q1n6c10_eq]; decide +kernel
def q1n7 : List Nat := [12,272,96,640]
def q1n7c9 : List (List Nat) := [[18,36,576,384]]
theorem q1n7c9_eq : shortlistM 9 sc1 q1n7 = q1n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n7c10 : List (List Nat) := []
theorem q1n7c10_eq : shortlistM 10 sc1 q1n7 = q1n7c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n7_ok : split4 10 9 sc1 q1n7=true := by
  unfold split4; rw [q1n7c9_eq,q1n7c10_eq]; decide +kernel
def q1n8 : List Nat := [12,272,160,576]
def q1n8c9 : List (List Nat) := [[514,20,96,384]]
theorem q1n8c9_eq : shortlistM 9 sc1 q1n8 = q1n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n8c10 : List (List Nat) := [[129,20,96,768],[513,20,96,384]]
theorem q1n8c10_eq : shortlistM 10 sc1 q1n8 = q1n8c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n8_ok : split4 10 9 sc1 q1n8=true := by
  unfold split4; rw [q1n8c9_eq,q1n8c10_eq]; decide +kernel
def q1n9 : List Nat := [12,528,96,384]
def q1n9c9 : List (List Nat) := []
theorem q1n9c9_eq : shortlistM 9 sc1 q1n9 = q1n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n9c10 : List (List Nat) := [[129,36,272,576]]
theorem q1n9c10_eq : shortlistM 10 sc1 q1n9 = q1n9c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n9_ok : split4 10 9 sc1 q1n9=true := by
  unfold split4; rw [q1n9c9_eq,q1n9c10_eq]; decide +kernel
def q1n10 : List Nat := [12,528,160,320]
def q1n10c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[258,68,48,640]]
theorem q1n10c9_eq : shortlistM 9 sc1 q1n10 = q1n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n10c10 : List (List Nat) := [[33,68,272,640],[129,68,48,768],[257,68,48,640]]
theorem q1n10c10_eq : shortlistM 10 sc1 q1n10 = q1n10c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n10_ok : split4 10 9 sc1 q1n10=true := by
  unfold split4; rw [q1n10c9_eq,q1n10c10_eq]; decide +kernel
def q1n11 : List Nat := [12,528,288,192]
def q1n11c9 : List (List Nat) := [[18,36,320,640],[66,36,144,768],[514,36,144,320]]
theorem q1n11c9_eq : shortlistM 9 sc1 q1n11 = q1n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n11c10 : List (List Nat) := [[33,20,320,640],[129,36,80,768],[257,36,80,640],[513,36,144,320]]
theorem q1n11c10_eq : shortlistM 10 sc1 q1n11 = q1n11c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n11_ok : split4 10 9 sc1 q1n11=true := by
  unfold split4; rw [q1n11c9_eq,q1n11c10_eq]; decide +kernel
def q1n12 : List Nat := [20,72,160,768]
def q1n12c9 : List (List Nat) := [[18,516,288,192],[258,516,48,192],[514,260,48,192]]
theorem q1n12c9_eq : shortlistM 9 sc1 q1n12 = q1n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n12c10 : List (List Nat) := [[129,516,48,320],[257,516,48,192],[513,260,48,192]]
theorem q1n12c10_eq : shortlistM 10 sc1 q1n12 = q1n12c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n12_ok : split4 10 9 sc1 q1n12=true := by
  unfold split4; rw [q1n12c9_eq,q1n12c10_eq]; decide +kernel
def q1n13 : List Nat := [20,72,288,640]
def q1n13c9 : List (List Nat) := [[258,36,528,192]]
theorem q1n13c9_eq : shortlistM 9 sc1 q1n13 = q1n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n13c10 : List (List Nat) := [[33,132,528,320],[129,36,528,320],[257,36,528,192]]
theorem q1n13c10_eq : shortlistM 10 sc1 q1n13 = q1n13c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n13_ok : split4 10 9 sc1 q1n13=true := by
  unfold split4; rw [q1n13c9_eq,q1n13c10_eq]; decide +kernel
def q1n14 : List Nat := [20,136,96,768]
def q1n14c9 : List (List Nat) := []
theorem q1n14c9_eq : shortlistM 9 sc1 q1n14 = q1n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n14c10 : List (List Nat) := []
theorem q1n14c10_eq : shortlistM 10 sc1 q1n14 = q1n14c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n14_ok : split4 10 9 sc1 q1n14=true := by
  unfold split4; rw [q1n14c9_eq,q1n14c10_eq]; decide +kernel
def q1n15 : List Nat := [20,136,288,576]
def q1n15c9 : List (List Nat) := [[258,132,528,96]]
theorem q1n15c9_eq : shortlistM 9 sc1 q1n15 = q1n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n15c10 : List (List Nat) := [[257,132,528,96]]
theorem q1n15c10_eq : shortlistM 10 sc1 q1n15 = q1n15c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n15_ok : split4 10 9 sc1 q1n15=true := by
  unfold split4; rw [q1n15c9_eq,q1n15c10_eq]; decide +kernel
def q1n16 : List Nat := [20,520,96,384]
def q1n16c9 : List (List Nat) := [[18,132,288,576],[258,132,48,576],[514,36,272,192],[514,132,48,320]]
theorem q1n16c9_eq : shortlistM 9 sc1 q1n16 = q1n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n16c10 : List (List Nat) := [[33,132,272,576],[129,36,272,576],[257,132,48,576],[513,36,272,192],[513,132,48,320]]
theorem q1n16c10_eq : shortlistM 10 sc1 q1n16 = q1n16c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n16_ok : split4 10 9 sc1 q1n16=true := by
  unfold split4; rw [q1n16c9_eq,q1n16c10_eq]; decide +kernel
def q1n17 : List Nat := [20,520,160,320]
def q1n17c9 : List (List Nat) := [[514,260,48,192]]
theorem q1n17c9_eq : shortlistM 9 sc1 q1n17 = q1n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n17c10 : List (List Nat) := [[513,260,48,192]]
theorem q1n17c10_eq : shortlistM 10 sc1 q1n17 = q1n17c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n17_ok : split4 10 9 sc1 q1n17=true := by
  unfold split4; rw [q1n17c9_eq,q1n17c10_eq]; decide +kernel
def q1n18 : List Nat := [20,520,288,192]
def q1n18c9 : List (List Nat) := [[514,36,144,320]]
theorem q1n18c9_eq : shortlistM 9 sc1 q1n18 = q1n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n18c10 : List (List Nat) := [[513,36,144,320]]
theorem q1n18c10_eq : shortlistM 10 sc1 q1n18 = q1n18c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n18_ok : split4 10 9 sc1 q1n18=true := by
  unfold split4; rw [q1n18c9_eq,q1n18c10_eq]; decide +kernel
def q1n19 : List Nat := [36,72,144,768]
def q1n19c9 : List (List Nat) := []
theorem q1n19c9_eq : shortlistM 9 sc1 q1n19 = q1n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n19c10 : List (List Nat) := []
theorem q1n19c10_eq : shortlistM 10 sc1 q1n19 = q1n19c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n19_ok : split4 10 9 sc1 q1n19=true := by
  unfold split4; rw [q1n19c9_eq,q1n19c10_eq]; decide +kernel
def q1n20 : List Nat := [36,72,272,640]
def q1n20c9 : List (List Nat) := [[258,68,528,160]]
theorem q1n20c9_eq : shortlistM 9 sc1 q1n20 = q1n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n20c10 : List (List Nat) := [[129,68,528,288],[257,68,528,160]]
theorem q1n20c10_eq : shortlistM 10 sc1 q1n20 = q1n20c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n20_ok : split4 10 9 sc1 q1n20=true := by
  unfold split4; rw [q1n20c9_eq,q1n20c10_eq]; decide +kernel
def q1n21 : List Nat := [36,72,528,384]
def q1n21c9 : List (List Nat) := []
theorem q1n21c9_eq : shortlistM 9 sc1 q1n21 = q1n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n21c10 : List (List Nat) := []
theorem q1n21c10_eq : shortlistM 10 sc1 q1n21 = q1n21c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n21_ok : split4 10 9 sc1 q1n21=true := by
  unfold split4; rw [q1n21c9_eq,q1n21c10_eq]; decide +kernel
def q1n22 : List Nat := [36,136,80,768]
def q1n22c9 : List (List Nat) := [[18,516,288,192],[258,516,48,192],[514,260,48,192]]
theorem q1n22c9_eq : shortlistM 9 sc1 q1n22 = q1n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n22c10 : List (List Nat) := [[33,260,528,192],[257,516,48,192],[513,260,48,192]]
theorem q1n22c10_eq : shortlistM 10 sc1 q1n22 = q1n22c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n22_ok : split4 10 9 sc1 q1n22=true := by
  unfold split4; rw [q1n22c9_eq,q1n22c10_eq]; decide +kernel
def q1n23 : List Nat := [36,136,272,576]
def q1n23c9 : List (List Nat) := [[514,20,96,384]]
theorem q1n23c9_eq : shortlistM 9 sc1 q1n23 = q1n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n23c10 : List (List Nat) := [[33,68,528,384],[513,20,96,384]]
theorem q1n23c10_eq : shortlistM 10 sc1 q1n23 = q1n23c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n23_ok : split4 10 9 sc1 q1n23=true := by
  unfold split4; rw [q1n23c9_eq,q1n23c10_eq]; decide +kernel
def q1n24 : List Nat := [36,136,528,320]
def q1n24c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[258,68,48,640]]
theorem q1n24c9_eq : shortlistM 9 sc1 q1n24 = q1n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n24c10 : List (List Nat) := [[257,68,48,640]]
theorem q1n24c10_eq : shortlistM 10 sc1 q1n24 = q1n24c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n24_ok : split4 10 9 sc1 q1n24=true := by
  unfold split4; rw [q1n24c9_eq,q1n24c10_eq]; decide +kernel
def q1n25 : List Nat := [36,520,80,384]
def q1n25c9 : List (List Nat) := [[514,132,272,96],[514,260,48,192],[514,260,144,96]]
theorem q1n25c9_eq : shortlistM 9 sc1 q1n25 = q1n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n25c10 : List (List Nat) := [[513,132,272,96],[513,260,48,192],[513,260,144,96]]
theorem q1n25c10_eq : shortlistM 10 sc1 q1n25 = q1n25c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n25_ok : split4 10 9 sc1 q1n25=true := by
  unfold split4; rw [q1n25c9_eq,q1n25c10_eq]; decide +kernel
def q1n26 : List Nat := [36,520,144,320]
def q1n26c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[258,68,48,640],[258,68,528,160],[514,20,288,192],[514,68,48,384],[514,68,272,160]]
theorem q1n26c9_eq : shortlistM 9 sc1 q1n26 = q1n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n26c10 : List (List Nat) := [[33,68,272,640],[33,68,528,384],[129,68,528,288],[257,68,48,640],[257,68,528,160],[513,20,288,192],[513,68,48,384],[513,68,272,160]]
theorem q1n26c10_eq : shortlistM 10 sc1 q1n26 = q1n26c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n26_ok : split4 10 9 sc1 q1n26=true := by
  unfold split4; rw [q1n26c9_eq,q1n26c10_eq]; decide +kernel
def q1n27 : List Nat := [36,520,272,192]
def q1n27c9 : List (List Nat) := [[514,20,96,384],[514,68,144,288]]
theorem q1n27c9_eq : shortlistM 9 sc1 q1n27 = q1n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n27c10 : List (List Nat) := [[513,20,96,384],[513,68,144,288]]
theorem q1n27c10_eq : shortlistM 10 sc1 q1n27 = q1n27c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n27_ok : split4 10 9 sc1 q1n27=true := by
  unfold split4; rw [q1n27c9_eq,q1n27c10_eq]; decide +kernel
def q1n28 : List Nat := [68,136,48,768]
def q1n28c9 : List (List Nat) := [[66,260,528,160]]
theorem q1n28c9_eq : shortlistM 9 sc1 q1n28 = q1n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n28c10 : List (List Nat) := []
theorem q1n28c10_eq : shortlistM 10 sc1 q1n28 = q1n28c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n28_ok : split4 10 9 sc1 q1n28=true := by
  unfold split4; rw [q1n28c9_eq,q1n28c10_eq]; decide +kernel
def q1n29 : List Nat := [68,136,528,288]
def q1n29c9 : List (List Nat) := []
theorem q1n29c9_eq : shortlistM 9 sc1 q1n29 = q1n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n29c10 : List (List Nat) := []
theorem q1n29c10_eq : shortlistM 10 sc1 q1n29 = q1n29c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n29_ok : split4 10 9 sc1 q1n29=true := by
  unfold split4; rw [q1n29c9_eq,q1n29c10_eq]; decide +kernel
def q1n30 : List Nat := [68,520,48,384]
def q1n30c9 : List (List Nat) := [[514,36,144,320],[514,132,272,96],[514,260,144,96]]
theorem q1n30c9_eq : shortlistM 9 sc1 q1n30 = q1n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n30c10 : List (List Nat) := [[513,36,144,320],[513,132,272,96],[513,260,144,96]]
theorem q1n30c10_eq : shortlistM 10 sc1 q1n30 = q1n30c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n30_ok : split4 10 9 sc1 q1n30=true := by
  unfold split4; rw [q1n30c9_eq,q1n30c10_eq]; decide +kernel
def q1n31 : List Nat := [68,520,144,288]
def q1n31c9 : List (List Nat) := [[66,36,272,640],[514,36,272,192]]
theorem q1n31c9_eq : shortlistM 9 sc1 q1n31 = q1n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n31c10 : List (List Nat) := [[257,36,80,640],[257,36,528,192],[513,36,272,192]]
theorem q1n31c10_eq : shortlistM 10 sc1 q1n31 = q1n31c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n31_ok : split4 10 9 sc1 q1n31=true := by
  unfold split4; rw [q1n31c9_eq,q1n31c10_eq]; decide +kernel
def q1n32 : List Nat := [68,520,272,160]
def q1n32c9 : List (List Nat) := [[514,36,144,320],[514,260,144,96]]
theorem q1n32c9_eq : shortlistM 9 sc1 q1n32 = q1n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n32c10 : List (List Nat) := [[513,36,144,320],[513,260,144,96]]
theorem q1n32c10_eq : shortlistM 10 sc1 q1n32 = q1n32c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n32_ok : split4 10 9 sc1 q1n32=true := by
  unfold split4; rw [q1n32c9_eq,q1n32c10_eq]; decide +kernel
def q1n33 : List Nat := [132,72,48,768]
def q1n33c9 : List (List Nat) := [[514,260,80,160]]
theorem q1n33c9_eq : shortlistM 9 sc1 q1n33 = q1n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n33c10 : List (List Nat) := [[129,516,80,288],[257,516,80,160],[513,260,80,160]]
theorem q1n33c10_eq : shortlistM 10 sc1 q1n33 = q1n33c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n33_ok : split4 10 9 sc1 q1n33=true := by
  unfold split4; rw [q1n33c9_eq,q1n33c10_eq]; decide +kernel
def q1n34 : List Nat := [132,72,528,288]
def q1n34c9 : List (List Nat) := []
theorem q1n34c9_eq : shortlistM 9 sc1 q1n34 = q1n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n34c10 : List (List Nat) := [[257,36,80,640]]
theorem q1n34c10_eq : shortlistM 10 sc1 q1n34 = q1n34c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n34_ok : split4 10 9 sc1 q1n34=true := by
  unfold split4; rw [q1n34c9_eq,q1n34c10_eq]; decide +kernel
def q1n35 : List Nat := [132,520,48,320]
def q1n35c9 : List (List Nat) := [[514,20,96,384],[514,260,80,160]]
theorem q1n35c9_eq : shortlistM 9 sc1 q1n35 = q1n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n35c10 : List (List Nat) := [[513,20,96,384],[513,260,80,160]]
theorem q1n35c10_eq : shortlistM 10 sc1 q1n35 = q1n35c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n35_ok : split4 10 9 sc1 q1n35=true := by
  unfold split4; rw [q1n35c9_eq,q1n35c10_eq]; decide +kernel
def q1n36 : List Nat := [132,520,80,288]
def q1n36c9 : List (List Nat) := [[514,260,48,192],[514,260,144,96]]
theorem q1n36c9_eq : shortlistM 9 sc1 q1n36 = q1n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n36c10 : List (List Nat) := [[513,260,48,192],[513,260,144,96]]
theorem q1n36c10_eq : shortlistM 10 sc1 q1n36 = q1n36c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n36_ok : split4 10 9 sc1 q1n36=true := by
  unfold split4; rw [q1n36c9_eq,q1n36c10_eq]; decide +kernel
def q1n37 : List Nat := [132,520,272,96]
def q1n37c9 : List (List Nat) := [[18,36,576,384],[514,36,80,384],[514,68,48,384]]
theorem q1n37c9_eq : shortlistM 9 sc1 q1n37 = q1n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n37c10 : List (List Nat) := [[33,20,576,384],[129,20,288,576],[257,20,160,576],[513,36,80,384],[513,68,48,384]]
theorem q1n37c10_eq : shortlistM 10 sc1 q1n37 = q1n37c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n37_ok : split4 10 9 sc1 q1n37=true := by
  unfold split4; rw [q1n37c9_eq,q1n37c10_eq]; decide +kernel
def q1n38 : List Nat := [260,72,48,640]
def q1n38c9 : List (List Nat) := [[18,68,160,768],[18,516,160,320]]
theorem q1n38c9_eq : shortlistM 9 sc1 q1n38 = q1n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n38c10 : List (List Nat) := []
theorem q1n38c10_eq : shortlistM 10 sc1 q1n38 = q1n38c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n38_ok : split4 10 9 sc1 q1n38=true := by
  unfold split4; rw [q1n38c9_eq,q1n38c10_eq]; decide +kernel
def q1n39 : List Nat := [260,72,528,160]
def q1n39c9 : List (List Nat) := []
theorem q1n39c9_eq : shortlistM 9 sc1 q1n39 = q1n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n39c10 : List (List Nat) := [[129,68,48,768],[129,516,48,320]]
theorem q1n39c10_eq : shortlistM 10 sc1 q1n39 = q1n39c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n39_ok : split4 10 9 sc1 q1n39=true := by
  unfold split4; rw [q1n39c9_eq,q1n39c10_eq]; decide +kernel
def q1n40 : List Nat := [260,136,48,576]
def q1n40c9 : List (List Nat) := []
theorem q1n40c9_eq : shortlistM 9 sc1 q1n40 = q1n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n40c10 : List (List Nat) := []
theorem q1n40c10_eq : shortlistM 10 sc1 q1n40 = q1n40c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n40_ok : split4 10 9 sc1 q1n40=true := by
  unfold split4; rw [q1n40c9_eq,q1n40c10_eq]; decide +kernel
def q1n41 : List Nat := [260,136,528,96]
def q1n41c9 : List (List Nat) := []
theorem q1n41c9_eq : shortlistM 9 sc1 q1n41 = q1n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n41c10 : List (List Nat) := []
theorem q1n41c10_eq : shortlistM 10 sc1 q1n41 = q1n41c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n41_ok : split4 10 9 sc1 q1n41=true := by
  unfold split4; rw [q1n41c9_eq,q1n41c10_eq]; decide +kernel
def q1n42 : List Nat := [260,520,48,192]
def q1n42c9 : List (List Nat) := [[18,68,160,768],[18,516,160,320],[514,20,160,320],[514,36,80,384],[514,132,80,288]]
theorem q1n42c9_eq : shortlistM 9 sc1 q1n42 = q1n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n42c10 : List (List Nat) := [[33,132,80,768],[33,516,80,384],[129,36,80,768],[129,516,80,288],[257,516,80,160],[513,20,160,320],[513,36,80,384],[513,132,80,288]]
theorem q1n42c10_eq : shortlistM 10 sc1 q1n42 = q1n42c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n42_ok : split4 10 9 sc1 q1n42=true := by
  unfold split4; rw [q1n42c9_eq,q1n42c10_eq]; decide +kernel
def q1n43 : List Nat := [260,520,80,160]
def q1n43c9 : List (List Nat) := [[514,132,48,320]]
theorem q1n43c9_eq : shortlistM 9 sc1 q1n43 = q1n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n43c10 : List (List Nat) := [[129,68,48,768],[129,516,48,320],[513,132,48,320]]
theorem q1n43c10_eq : shortlistM 10 sc1 q1n43 = q1n43c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n43_ok : split4 10 9 sc1 q1n43=true := by
  unfold split4; rw [q1n43c9_eq,q1n43c10_eq]; decide +kernel
def q1n44 : List Nat := [260,520,144,96]
def q1n44c9 : List (List Nat) := [[514,36,80,384],[514,68,48,384],[514,68,272,160],[514,132,80,288]]
theorem q1n44c9_eq : shortlistM 9 sc1 q1n44 = q1n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n44c10 : List (List Nat) := [[513,36,80,384],[513,68,48,384],[513,68,272,160],[513,132,80,288]]
theorem q1n44c10_eq : shortlistM 10 sc1 q1n44 = q1n44c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n44_ok : split4 10 9 sc1 q1n44=true := by
  unfold split4; rw [q1n44c9_eq,q1n44c10_eq]; decide +kernel
def q1n45 : List Nat := [516,72,48,384]
def q1n45c9 : List (List Nat) := []
theorem q1n45c9_eq : shortlistM 9 sc1 q1n45 = q1n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n45c10 : List (List Nat) := []
theorem q1n45c10_eq : shortlistM 10 sc1 q1n45 = q1n45c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n45_ok : split4 10 9 sc1 q1n45=true := by
  unfold split4; rw [q1n45c9_eq,q1n45c10_eq]; decide +kernel
def q1n46 : List Nat := [516,72,144,288]
def q1n46c9 : List (List Nat) := [[258,36,80,640],[258,36,528,192]]
theorem q1n46c9_eq : shortlistM 9 sc1 q1n46 = q1n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n46c10 : List (List Nat) := [[257,36,80,640],[257,36,528,192]]
theorem q1n46c10_eq : shortlistM 10 sc1 q1n46 = q1n46c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n46_ok : split4 10 9 sc1 q1n46=true := by
  unfold split4; rw [q1n46c9_eq,q1n46c10_eq]; decide +kernel
def q1n47 : List Nat := [516,72,272,160]
def q1n47c9 : List (List Nat) := []
theorem q1n47c9_eq : shortlistM 9 sc1 q1n47 = q1n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n47c10 : List (List Nat) := [[129,68,48,768]]
theorem q1n47c10_eq : shortlistM 10 sc1 q1n47 = q1n47c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n47_ok : split4 10 9 sc1 q1n47=true := by
  unfold split4; rw [q1n47c9_eq,q1n47c10_eq]; decide +kernel
def q1n48 : List Nat := [516,136,48,320]
def q1n48c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,260,528,160],[258,68,528,160]]
theorem q1n48c9_eq : shortlistM 9 sc1 q1n48 = q1n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n48c10 : List (List Nat) := [[257,68,528,160]]
theorem q1n48c10_eq : shortlistM 10 sc1 q1n48 = q1n48c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n48_ok : split4 10 9 sc1 q1n48=true := by
  unfold split4; rw [q1n48c9_eq,q1n48c10_eq]; decide +kernel
def q1n49 : List Nat := [516,136,80,288]
def q1n49c9 : List (List Nat) := [[18,36,192,768],[66,132,48,768],[258,36,528,192],[514,260,48,192]]
theorem q1n49c9_eq : shortlistM 9 sc1 q1n49 = q1n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n49c10 : List (List Nat) := [[33,20,192,768],[33,260,528,192],[257,36,528,192],[513,260,48,192]]
theorem q1n49c10_eq : shortlistM 10 sc1 q1n49 = q1n49c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n49_ok : split4 10 9 sc1 q1n49=true := by
  unfold split4; rw [q1n49c9_eq,q1n49c10_eq]; decide +kernel
def q1n50 : List Nat := [516,136,272,96]
def q1n50c9 : List (List Nat) := [[258,20,160,576]]
theorem q1n50c9_eq : shortlistM 9 sc1 q1n50 = q1n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac9_eq]; decide +kernel
def q1n50c10 : List (List Nat) := [[257,20,160,576]]
theorem q1n50c10_eq : shortlistM 10 sc1 q1n50 = q1n50c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
theorem q1n50_ok : split4 10 9 sc1 q1n50=true := by
  unfold split4; rw [q1n50c9_eq,q1n50c10_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 3)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17,q1n18,q1n19,q1n20,q1n21,q1n22,q1n23,q1n24,q1n25,q1n26,q1n27,q1n28,q1n29,q1n30,q1n31,q1n32,q1n33,q1n34,q1n35,q1n36,q1n37,q1n38,q1n39,q1n40,q1n41,q1n42,q1n43,q1n44,q1n45,q1n46,q1n47,q1n48,q1n49,q1n50] := by rw [opts3_eq]; decide +kernel
theorem q1ok : checkFirst4 10 3 9 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,q1n18_ok,q1n19_ok,q1n20_ok,q1n21_ok,q1n22_ok,q1n23_ok,q1n24_ok,q1n25_ok,q1n26_ok,q1n27_ok,q1n28_ok,q1n29_ok,q1n30_ok,q1n31_ok,q1n32_ok,q1n33_ok,q1n34_ok,q1n35_ok,q1n36_ok,q1n37_ok,q1n38_ok,q1n39_ok,q1n40_ok,q1n41_ok,q1n42_ok,q1n43_ok,q1n44_ok,q1n45_ok,q1n46_ok,q1n47_ok,q1n48_ok,q1n49_ok,q1n50_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X10X20
