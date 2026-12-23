import Four4444R3X12X18X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X18X33
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc4 : List Nat := [65,130,272,544]
def q4ac33 : List (List Nat) := [[18,12,192,768],[18,12,320,640],[18,12,576,384],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,264,576],[18,132,520,320],[18,260,72,640],[18,260,136,576],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,12,144,768],[66,12,528,384],[66,20,136,768],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,260,136,528],[66,260,520,144],[66,516,264,144],[258,12,80,640],[258,12,144,576],[258,12,528,192],[258,20,72,640],[258,20,136,576],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,20,72,384],[514,20,136,320],[514,20,264,192],[514,68,264,144],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q4ac33_eq : (opts33.filter (looseApart sc4)) = q4ac33 := by decide +kernel
def q4ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,136,96,768],[20,136,288,576],[20,264,96,640],[20,264,160,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[68,136,48,768],[68,136,528,288],[68,264,48,640],[68,264,528,160],[68,520,48,384],[68,520,144,288],[132,72,48,768],[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,48,320],[132,520,80,288],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160],[516,264,144,96]]
theorem q4ac3_eq : (opts3.filter (looseApart sc4)) = q4ac3 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [33,12,192,768]
def q4n0c33 : List (List Nat) := []
theorem q4n0c33_eq : shortlistM 33 sc4 q4n0 = q4n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n0c3 : List (List Nat) := []
theorem q4n0c3_eq : shortlistM 3 sc4 q4n0 = q4n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n0_ok : split4 3 33 sc4 q4n0=true := by
  unfold split4; rw [q4n0c33_eq,q4n0c3_eq]; decide +kernel
def q4n1 : List Nat := [33,12,320,640]
def q4n1c33 : List (List Nat) := []
theorem q4n1c33_eq : shortlistM 33 sc4 q4n1 = q4n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n1c3 : List (List Nat) := []
theorem q4n1c3_eq : shortlistM 3 sc4 q4n1 = q4n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n1_ok : split4 3 33 sc4 q4n1=true := by
  unfold split4; rw [q4n1c33_eq,q4n1c3_eq]; decide +kernel
def q4n2 : List Nat := [33,12,576,384]
def q4n2c33 : List (List Nat) := []
theorem q4n2c33_eq : shortlistM 33 sc4 q4n2 = q4n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n2c3 : List (List Nat) := []
theorem q4n2c3_eq : shortlistM 3 sc4 q4n2 = q4n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n2_ok : split4 3 33 sc4 q4n2=true := by
  unfold split4; rw [q4n2c33_eq,q4n2c3_eq]; decide +kernel
def q4n3 : List Nat := [33,68,136,768]
def q4n3c33 : List (List Nat) := [[18,260,520,192],[18,516,264,192]]
theorem q4n3c33_eq : shortlistM 33 sc4 q4n3 = q4n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n3c3 : List (List Nat) := [[260,72,528,160],[260,520,48,192],[516,264,48,192]]
theorem q4n3c3_eq : shortlistM 3 sc4 q4n3 = q4n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n3_ok : split4 3 33 sc4 q4n3=true := by
  unfold split4; rw [q4n3c33_eq,q4n3c3_eq]; decide +kernel
def q4n4 : List Nat := [33,68,264,640]
def q4n4c33 : List (List Nat) := [[18,132,520,320],[18,516,136,320]]
theorem q4n4c33_eq : shortlistM 33 sc4 q4n4 = q4n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n4c3 : List (List Nat) := [[12,528,160,320],[36,136,528,320],[132,520,48,320],[516,136,48,320]]
theorem q4n4c3_eq : shortlistM 3 sc4 q4n4 = q4n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n4_ok : split4 3 33 sc4 q4n4=true := by
  unfold split4; rw [q4n4c33_eq,q4n4c3_eq]; decide +kernel
def q4n5 : List Nat := [33,68,520,384]
def q4n5c33 : List (List Nat) := [[18,132,264,576],[18,260,136,576],[514,12,144,320]]
theorem q4n5c33_eq : shortlistM 33 sc4 q4n5 = q4n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n5c3 : List (List Nat) := [[36,264,144,576],[132,264,48,576],[260,136,48,576]]
theorem q4n5c3_eq : shortlistM 3 sc4 q4n5 = q4n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n5_ok : split4 3 33 sc4 q4n5=true := by
  unfold split4; rw [q4n5c33_eq,q4n5c3_eq]; decide +kernel
def q4n6 : List Nat := [33,132,72,768]
def q4n6c33 : List (List Nat) := [[18,260,520,192],[18,516,264,192],[514,260,136,80]]
theorem q4n6c33_eq : shortlistM 33 sc4 q4n6 = q4n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n6c3 : List (List Nat) := [[260,520,48,192],[516,136,80,288],[516,264,48,192]]
theorem q4n6c3_eq : shortlistM 3 sc4 q4n6 = q4n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n6_ok : split4 3 33 sc4 q4n6=true := by
  unfold split4; rw [q4n6c33_eq,q4n6c3_eq]; decide +kernel
def q4n7 : List Nat := [33,132,264,576]
def q4n7c33 : List (List Nat) := [[18,68,520,384],[18,516,72,384],[514,20,72,384]]
theorem q4n7c33_eq : shortlistM 33 sc4 q4n7 = q4n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n7c3 : List (List Nat) := [[20,520,96,384],[68,520,48,384],[516,72,48,384]]
theorem q4n7c3_eq : shortlistM 3 sc4 q4n7 = q4n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n7_ok : split4 3 33 sc4 q4n7=true := by
  unfold split4; rw [q4n7c33_eq,q4n7c3_eq]; decide +kernel
def q4n8 : List Nat := [33,132,520,320]
def q4n8c33 : List (List Nat) := [[18,68,264,640],[18,260,72,640],[514,12,80,384],[514,20,72,384]]
theorem q4n8c33_eq : shortlistM 33 sc4 q4n8 = q4n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n8c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[68,264,48,640],[260,72,48,640]]
theorem q4n8c3_eq : shortlistM 3 sc4 q4n8 = q4n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n8_ok : split4 3 33 sc4 q4n8=true := by
  unfold split4; rw [q4n8c33_eq,q4n8c3_eq]; decide +kernel
def q4n9 : List Nat := [33,260,72,640]
def q4n9c33 : List (List Nat) := [[18,132,520,320],[18,516,136,320],[258,132,520,80],[258,516,136,80],[514,132,264,80]]
theorem q4n9c33_eq : shortlistM 33 sc4 q4n9 = q4n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n9c3 : List (List Nat) := [[36,136,80,768],[132,520,48,320],[132,520,80,288],[516,136,48,320],[516,136,80,288]]
theorem q4n9c3_eq : shortlistM 3 sc4 q4n9 = q4n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n9_ok : split4 3 33 sc4 q4n9=true := by
  unfold split4; rw [q4n9c33_eq,q4n9c3_eq]; decide +kernel
def q4n10 : List Nat := [33,260,136,576]
def q4n10c33 : List (List Nat) := [[18,68,520,384],[18,516,72,384],[514,20,72,384]]
theorem q4n10c33_eq : shortlistM 33 sc4 q4n10 = q4n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n10c3 : List (List Nat) := [[68,520,48,384],[516,72,48,384]]
theorem q4n10c3_eq : shortlistM 3 sc4 q4n10 = q4n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n10_ok : split4 3 33 sc4 q4n10=true := by
  unfold split4; rw [q4n10c33_eq,q4n10c3_eq]; decide +kernel
def q4n11 : List Nat := [33,260,520,192]
def q4n11c33 : List (List Nat) := [[18,68,136,768],[18,132,72,768],[514,12,80,384],[514,20,72,384],[514,20,136,320]]
theorem q4n11c33_eq : shortlistM 33 sc4 q4n11 = q4n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n11c3 : List (List Nat) := [[36,136,80,768],[68,136,48,768],[132,72,48,768]]
theorem q4n11c3_eq : shortlistM 3 sc4 q4n11 = q4n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n11_ok : split4 3 33 sc4 q4n11=true := by
  unfold split4; rw [q4n11c33_eq,q4n11c3_eq]; decide +kernel
def q4n12 : List Nat := [33,516,72,384]
def q4n12c33 : List (List Nat) := [[18,132,264,576],[18,260,136,576]]
theorem q4n12c33_eq : shortlistM 33 sc4 q4n12 = q4n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n12c3 : List (List Nat) := [[132,264,48,576],[260,136,48,576]]
theorem q4n12c3_eq : shortlistM 3 sc4 q4n12 = q4n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n12_ok : split4 3 33 sc4 q4n12=true := by
  unfold split4; rw [q4n12c33_eq,q4n12c3_eq]; decide +kernel
def q4n13 : List Nat := [33,516,136,320]
def q4n13c33 : List (List Nat) := [[18,68,264,640],[18,260,72,640],[66,20,264,640],[258,20,72,640]]
theorem q4n13c33_eq : shortlistM 33 sc4 q4n13 = q4n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n13c3 : List (List Nat) := [[20,72,160,768],[68,264,48,640],[68,264,528,160],[260,72,48,640],[260,72,528,160]]
theorem q4n13c3_eq : shortlistM 3 sc4 q4n13 = q4n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n13_ok : split4 3 33 sc4 q4n13=true := by
  unfold split4; rw [q4n13c33_eq,q4n13c3_eq]; decide +kernel
def q4n14 : List Nat := [33,516,264,192]
def q4n14c33 : List (List Nat) := [[18,68,136,768],[18,132,72,768],[66,20,136,768]]
theorem q4n14c33_eq : shortlistM 33 sc4 q4n14 = q4n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n14c3 : List (List Nat) := [[20,72,160,768],[68,136,48,768],[132,72,48,768]]
theorem q4n14c3_eq : shortlistM 3 sc4 q4n14 = q4n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n14_ok : split4 3 33 sc4 q4n14=true := by
  unfold split4; rw [q4n14c33_eq,q4n14c3_eq]; decide +kernel
def q4n15 : List Nat := [129,12,96,768]
def q4n15c33 : List (List Nat) := []
theorem q4n15c33_eq : shortlistM 33 sc4 q4n15 = q4n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n15c3 : List (List Nat) := []
theorem q4n15c3_eq : shortlistM 3 sc4 q4n15 = q4n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n15_ok : split4 3 33 sc4 q4n15=true := by
  unfold split4; rw [q4n15c33_eq,q4n15c3_eq]; decide +kernel
def q4n16 : List Nat := [129,12,288,576]
def q4n16c33 : List (List Nat) := [[66,20,264,640],[66,20,520,384],[258,20,72,640],[258,20,520,192],[514,20,72,384],[514,20,264,192]]
theorem q4n16c33_eq : shortlistM 33 sc4 q4n16 = q4n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n16c3 : List (List Nat) := [[20,264,96,640],[20,520,96,384]]
theorem q4n16c3_eq : shortlistM 3 sc4 q4n16 = q4n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n16_ok : split4 3 33 sc4 q4n16=true := by
  unfold split4; rw [q4n16c33_eq,q4n16c3_eq]; decide +kernel
def q4n17 : List Nat := [129,36,72,768]
def q4n17c33 : List (List Nat) := [[18,260,520,192],[66,260,136,528],[258,12,528,192],[514,260,136,80]]
theorem q4n17c33_eq : shortlistM 33 sc4 q4n17 = q4n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n17c3 : List (List Nat) := [[12,528,288,192],[260,520,48,192]]
theorem q4n17c3_eq : shortlistM 3 sc4 q4n17 = q4n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n17_ok : split4 3 33 sc4 q4n17=true := by
  unfold split4; rw [q4n17c33_eq,q4n17c3_eq]; decide +kernel
def q4n18 : List Nat := [129,36,264,576]
def q4n18c33 : List (List Nat) := [[66,12,528,384],[66,20,520,384],[258,20,72,640],[514,20,72,384]]
theorem q4n18c33_eq : shortlistM 33 sc4 q4n18 = q4n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n18c3 : List (List Nat) := [[12,528,96,384],[20,520,96,384]]
theorem q4n18c3_eq : shortlistM 3 sc4 q4n18 = q4n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n18_ok : split4 3 33 sc4 q4n18=true := by
  unfold split4; rw [q4n18c33_eq,q4n18c3_eq]; decide +kernel
def q4n19 : List Nat := [129,36,520,320]
def q4n19c33 : List (List Nat) := [[18,260,72,640],[66,12,528,384],[66,20,264,640],[258,12,80,640],[258,20,72,640],[514,12,80,384],[514,20,72,384]]
theorem q4n19c33_eq : shortlistM 33 sc4 q4n19 = q4n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n19c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[260,72,48,640]]
theorem q4n19c3_eq : shortlistM 3 sc4 q4n19 = q4n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n19_ok : split4 3 33 sc4 q4n19=true := by
  unfold split4; rw [q4n19c33_eq,q4n19c3_eq]; decide +kernel
def q4n20 : List Nat := [129,68,520,288]
def q4n20c33 : List (List Nat) := [[66,132,264,528],[66,260,136,528],[514,12,144,320],[514,20,136,320],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q4n20c33_eq : shortlistM 33 sc4 q4n20 = q4n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n20c3 : List (List Nat) := [[36,136,528,320]]
theorem q4n20c3_eq : shortlistM 3 sc4 q4n20 = q4n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n20_ok : split4 3 33 sc4 q4n20=true := by
  unfold split4; rw [q4n20c33_eq,q4n20c3_eq]; decide +kernel
def q4n21 : List Nat := [129,260,520,96]
def q4n21c33 : List (List Nat) := [[514,12,80,384],[514,20,72,384],[514,132,264,80]]
theorem q4n21c33_eq : shortlistM 33 sc4 q4n21 = q4n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n21c3 : List (List Nat) := []
theorem q4n21c3_eq : shortlistM 3 sc4 q4n21 = q4n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n21_ok : split4 3 33 sc4 q4n21=true := by
  unfold split4; rw [q4n21c33_eq,q4n21c3_eq]; decide +kernel
def q4n22 : List Nat := [129,516,72,288]
def q4n22c33 : List (List Nat) := [[66,20,136,768],[66,132,264,528],[66,260,136,528],[258,132,520,80],[514,132,264,80],[514,260,136,80]]
theorem q4n22c33_eq : shortlistM 33 sc4 q4n22 = q4n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n22c3 : List (List Nat) := [[36,136,80,768]]
theorem q4n22c3_eq : shortlistM 3 sc4 q4n22 = q4n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n22_ok : split4 3 33 sc4 q4n22=true := by
  unfold split4; rw [q4n22c33_eq,q4n22c3_eq]; decide +kernel
def q4n23 : List Nat := [129,516,264,96]
def q4n23c33 : List (List Nat) := [[258,132,72,528]]
theorem q4n23c33_eq : shortlistM 33 sc4 q4n23 = q4n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n23c3 : List (List Nat) := []
theorem q4n23c3_eq : shortlistM 3 sc4 q4n23 = q4n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n23_ok : split4 3 33 sc4 q4n23=true := by
  unfold split4; rw [q4n23c33_eq,q4n23c3_eq]; decide +kernel
def q4n24 : List Nat := [257,12,96,640]
def q4n24c33 : List (List Nat) := [[18,132,264,576],[66,132,264,528],[514,132,264,80]]
theorem q4n24c33_eq : shortlistM 33 sc4 q4n24 = q4n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n24c3 : List (List Nat) := [[36,264,144,576],[36,264,528,192],[132,264,48,576]]
theorem q4n24c3_eq : shortlistM 3 sc4 q4n24 = q4n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n24_ok : split4 3 33 sc4 q4n24=true := by
  unfold split4; rw [q4n24c33_eq,q4n24c3_eq]; decide +kernel
def q4n25 : List Nat := [257,12,160,576]
def q4n25c33 : List (List Nat) := [[18,68,264,640],[18,516,264,192],[66,20,264,640],[66,516,264,144],[514,20,264,192],[514,68,264,144]]
theorem q4n25c33_eq : shortlistM 33 sc4 q4n25 = q4n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n25c3 : List (List Nat) := [[20,264,96,640],[68,264,48,640],[516,264,48,192],[516,264,144,96]]
theorem q4n25c3_eq : shortlistM 3 sc4 q4n25 = q4n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n25_ok : split4 3 33 sc4 q4n25=true := by
  unfold split4; rw [q4n25c33_eq,q4n25c3_eq]; decide +kernel
def q4n26 : List Nat := [257,36,72,640]
def q4n26c33 : List (List Nat) := [[18,516,264,192],[66,132,264,528],[258,12,528,192],[258,132,520,80],[258,516,136,80],[514,132,264,80]]
theorem q4n26c33_eq : shortlistM 33 sc4 q4n26 = q4n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n26c3 : List (List Nat) := [[12,528,288,192],[132,520,80,288],[516,136,80,288],[516,264,48,192]]
theorem q4n26c3_eq : shortlistM 3 sc4 q4n26 = q4n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n26_ok : split4 3 33 sc4 q4n26=true := by
  unfold split4; rw [q4n26c33_eq,q4n26c3_eq]; decide +kernel
def q4n27 : List Nat := [257,36,136,576]
def q4n27c33 : List (List Nat) := [[18,68,264,640],[18,68,520,384],[18,516,72,384],[18,516,264,192],[66,12,528,384],[66,20,264,640],[66,20,520,384],[66,516,264,144],[258,12,528,192],[258,20,72,640],[258,20,520,192],[258,68,520,144],[258,516,72,144],[514,20,72,384],[514,20,264,192],[514,68,264,144]]
theorem q4n27c33_eq : shortlistM 33 sc4 q4n27 = q4n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n27c3 : List (List Nat) := [[68,264,48,640],[68,520,48,384],[516,72,48,384],[516,264,48,192]]
theorem q4n27c3_eq : shortlistM 3 sc4 q4n27 = q4n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n27_ok : split4 3 33 sc4 q4n27=true := by
  unfold split4; rw [q4n27c33_eq,q4n27c3_eq]; decide +kernel
def q4n28 : List Nat := [257,36,520,192]
def q4n28c33 : List (List Nat) := [[66,12,528,384],[514,12,80,384],[514,20,72,384]]
theorem q4n28c33_eq : shortlistM 33 sc4 q4n28 = q4n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n28c3 : List (List Nat) := [[12,80,288,640],[20,72,288,640],[68,136,528,288],[132,72,528,288]]
theorem q4n28c3_eq : shortlistM 3 sc4 q4n28 = q4n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n28_ok : split4 3 33 sc4 q4n28=true := by
  unfold split4; rw [q4n28c33_eq,q4n28c3_eq]; decide +kernel
def q4n29 : List Nat := [257,68,520,160]
def q4n29c33 : List (List Nat) := [[18,516,136,320],[66,132,264,528],[66,260,136,528],[66,516,264,144],[514,12,144,320],[514,20,136,320],[514,132,264,80],[514,260,136,80]]
theorem q4n29c33_eq : shortlistM 33 sc4 q4n29 = q4n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n29c3 : List (List Nat) := [[36,136,528,320],[516,136,48,320]]
theorem q4n29c3_eq : shortlistM 3 sc4 q4n29 = q4n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n29_ok : split4 3 33 sc4 q4n29=true := by
  unfold split4; rw [q4n29c33_eq,q4n29c3_eq]; decide +kernel
def q4n30 : List Nat := [257,132,520,96]
def q4n30c33 : List (List Nat) := [[514,12,80,384],[514,20,72,384],[514,68,264,144]]
theorem q4n30c33_eq : shortlistM 33 sc4 q4n30 = q4n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n30c3 : List (List Nat) := []
theorem q4n30c3_eq : shortlistM 3 sc4 q4n30 = q4n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n30_ok : split4 3 33 sc4 q4n30=true := by
  unfold split4; rw [q4n30c33_eq,q4n30c3_eq]; decide +kernel
def q4n31 : List Nat := [257,516,72,160]
def q4n31c33 : List (List Nat) := [[18,68,136,768],[66,20,136,768],[66,132,264,528],[66,260,136,528],[258,68,136,528],[514,132,264,80],[514,260,136,80]]
theorem q4n31c33_eq : shortlistM 33 sc4 q4n31 = q4n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n31c3 : List (List Nat) := [[36,136,80,768],[68,136,48,768]]
theorem q4n31c3_eq : shortlistM 3 sc4 q4n31 = q4n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n31_ok : split4 3 33 sc4 q4n31=true := by
  unfold split4; rw [q4n31c33_eq,q4n31c3_eq]; decide +kernel
def q4n32 : List Nat := [257,516,136,96]
def q4n32c33 : List (List Nat) := [[66,132,264,528],[258,132,72,528]]
theorem q4n32c33_eq : shortlistM 33 sc4 q4n32 = q4n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n32c3 : List (List Nat) := [[68,264,528,160]]
theorem q4n32c3_eq : shortlistM 3 sc4 q4n32 = q4n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n32_ok : split4 3 33 sc4 q4n32=true := by
  unfold split4; rw [q4n32c33_eq,q4n32c3_eq]; decide +kernel
def q4n33 : List Nat := [513,12,96,384]
def q4n33c33 : List (List Nat) := []
theorem q4n33c33_eq : shortlistM 33 sc4 q4n33 = q4n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n33c3 : List (List Nat) := [[36,264,144,576]]
theorem q4n33c3_eq : shortlistM 3 sc4 q4n33 = q4n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n33_ok : split4 3 33 sc4 q4n33=true := by
  unfold split4; rw [q4n33c33_eq,q4n33c3_eq]; decide +kernel
def q4n34 : List Nat := [513,12,160,320]
def q4n34c33 : List (List Nat) := [[66,20,264,640]]
theorem q4n34c33_eq : shortlistM 33 sc4 q4n34 = q4n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n34c3 : List (List Nat) := [[20,264,96,640]]
theorem q4n34c3_eq : shortlistM 3 sc4 q4n34 = q4n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n34_ok : split4 3 33 sc4 q4n34=true := by
  unfold split4; rw [q4n34c33_eq,q4n34c3_eq]; decide +kernel
def q4n35 : List Nat := [513,12,288,192]
def q4n35c33 : List (List Nat) := [[66,20,136,768],[514,20,72,384],[514,20,136,320]]
theorem q4n35c33_eq : shortlistM 33 sc4 q4n35 = q4n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n35c3 : List (List Nat) := [[20,72,160,768],[20,136,96,768],[36,72,144,768],[36,72,528,384],[36,136,80,768],[36,136,528,320]]
theorem q4n35c3_eq : shortlistM 3 sc4 q4n35 = q4n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n35_ok : split4 3 33 sc4 q4n35=true := by
  unfold split4; rw [q4n35c33_eq,q4n35c3_eq]; decide +kernel
def q4n36 : List Nat := [513,36,72,384]
def q4n36c33 : List (List Nat) := []
theorem q4n36c33_eq : shortlistM 33 sc4 q4n36 = q4n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n36c3 : List (List Nat) := []
theorem q4n36c3_eq : shortlistM 3 sc4 q4n36 = q4n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n36_ok : split4 3 33 sc4 q4n36=true := by
  unfold split4; rw [q4n36c33_eq,q4n36c3_eq]; decide +kernel
def q4n37 : List Nat := [513,36,136,320]
def q4n37c33 : List (List Nat) := [[18,260,72,640],[66,12,528,384],[66,20,264,640],[66,20,520,384],[258,20,72,640],[514,20,72,384]]
theorem q4n37c33_eq : shortlistM 33 sc4 q4n37 = q4n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n37c3 : List (List Nat) := [[20,72,288,640],[260,72,48,640],[260,72,528,160]]
theorem q4n37c3_eq : shortlistM 3 sc4 q4n37 = q4n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n37_ok : split4 3 33 sc4 q4n37=true := by
  unfold split4; rw [q4n37c33_eq,q4n37c3_eq]; decide +kernel
def q4n38 : List Nat := [513,36,264,192]
def q4n38c33 : List (List Nat) := [[66,12,528,384],[514,20,72,384]]
theorem q4n38c33_eq : shortlistM 33 sc4 q4n38 = q4n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n38c3 : List (List Nat) := [[12,528,96,384],[20,72,288,640]]
theorem q4n38c3_eq : shortlistM 3 sc4 q4n38 = q4n38c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n38_ok : split4 3 33 sc4 q4n38=true := by
  unfold split4; rw [q4n38c33_eq,q4n38c3_eq]; decide +kernel
def q4n39 : List Nat := [513,68,136,288]
def q4n39c33 : List (List Nat) := [[66,260,520,144],[514,260,72,144]]
theorem q4n39c33_eq : shortlistM 33 sc4 q4n39 = q4n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n39c3 : List (List Nat) := [[260,72,528,160]]
theorem q4n39c3_eq : shortlistM 3 sc4 q4n39 = q4n39c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n39_ok : split4 3 33 sc4 q4n39=true := by
  unfold split4; rw [q4n39c33_eq,q4n39c3_eq]; decide +kernel
def q4n40 : List Nat := [513,68,264,160]
def q4n40c33 : List (List Nat) := [[18,516,136,320],[66,260,136,528],[514,20,136,320]]
theorem q4n40c33_eq : shortlistM 33 sc4 q4n40 = q4n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n40c3 : List (List Nat) := [[36,136,528,320],[260,136,528,96],[516,136,48,320]]
theorem q4n40c3_eq : shortlistM 3 sc4 q4n40 = q4n40c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n40_ok : split4 3 33 sc4 q4n40=true := by
  unfold split4; rw [q4n40c33_eq,q4n40c3_eq]; decide +kernel
def q4n41 : List Nat := [513,132,72,288]
def q4n41c33 : List (List Nat) := [[514,260,136,80]]
theorem q4n41c33_eq : shortlistM 33 sc4 q4n41 = q4n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n41c3 : List (List Nat) := []
theorem q4n41c3_eq : shortlistM 3 sc4 q4n41 = q4n41c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n41_ok : split4 3 33 sc4 q4n41=true := by
  unfold split4; rw [q4n41c33_eq,q4n41c3_eq]; decide +kernel
def q4n42 : List Nat := [513,132,264,96]
def q4n42c33 : List (List Nat) := [[514,20,72,384]]
theorem q4n42c33_eq : shortlistM 33 sc4 q4n42 = q4n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n42c3 : List (List Nat) := []
theorem q4n42c3_eq : shortlistM 3 sc4 q4n42 = q4n42c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n42_ok : split4 3 33 sc4 q4n42=true := by
  unfold split4; rw [q4n42c33_eq,q4n42c3_eq]; decide +kernel
def q4n43 : List Nat := [513,260,72,160]
def q4n43c33 : List (List Nat) := [[18,516,136,320],[258,516,136,80],[514,20,136,320]]
theorem q4n43c33_eq : shortlistM 33 sc4 q4n43 = q4n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n43c3 : List (List Nat) := [[36,136,80,768],[516,136,48,320],[516,136,80,288]]
theorem q4n43c3_eq : shortlistM 3 sc4 q4n43 = q4n43c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n43_ok : split4 3 33 sc4 q4n43=true := by
  unfold split4; rw [q4n43c33_eq,q4n43c3_eq]; decide +kernel
def q4n44 : List Nat := [513,260,136,96]
def q4n44c33 : List (List Nat) := [[514,20,72,384]]
theorem q4n44c33_eq : shortlistM 33 sc4 q4n44 = q4n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
def q4n44c3 : List (List Nat) := []
theorem q4n44c3_eq : shortlistM 3 sc4 q4n44 = q4n44c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n44_ok : split4 3 33 sc4 q4n44=true := by
  unfold split4; rw [q4n44c33_eq,q4n44c3_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 18)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20,q4n21,q4n22,q4n23,q4n24,q4n25,q4n26,q4n27,q4n28,q4n29,q4n30,q4n31,q4n32,q4n33,q4n34,q4n35,q4n36,q4n37,q4n38,q4n39,q4n40,q4n41,q4n42,q4n43,q4n44] := by rw [opts18_eq]; decide +kernel
theorem q4ok : checkFirst4 3 18 33 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,q4n21_ok,q4n22_ok,q4n23_ok,q4n24_ok,q4n25_ok,q4n26_ok,q4n27_ok,q4n28_ok,q4n29_ok,q4n30_ok,q4n31_ok,q4n32_ok,q4n33_ok,q4n34_ok,q4n35_ok,q4n36_ok,q4n37_ok,q4n38_ok,q4n39_ok,q4n40_ok,q4n41_ok,q4n42_ok,q4n43_ok,q4n44_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X18X33
