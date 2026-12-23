import Four4444R3X12X18X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X18X33
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc2 : List Nat := [65,18,160,768]
def q2ac33 : List (List Nat) := [[66,12,272,640],[66,12,528,384],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,12,272,576],[130,12,528,320],[130,20,264,576],[130,20,520,320],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,12,80,640],[258,12,144,576],[258,12,528,192],[258,20,72,640],[258,20,136,576],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,20,264,192],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q2ac33_eq : (opts33.filter (looseApart sc2)) = q2ac33 := by decide +kernel
def q2ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,544,192],[12,528,96,384],[12,528,288,192],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,544,192],[20,520,96,384],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[132,264,528,96],[132,520,48,320],[132,520,80,288],[132,520,272,96],[260,72,48,640],[260,72,144,544],[260,136,48,576],[260,136,80,544],[260,136,528,96],[260,520,48,192],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,136,48,320],[516,136,80,288],[516,136,272,96],[516,264,48,192],[516,264,144,96]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [33,12,320,640]
def q2n0c33 : List (List Nat) := []
theorem q2n0c33_eq : shortlistM 33 sc2 q2n0 = q2n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n0c3 : List (List Nat) := [[36,264,144,576],[68,264,144,544],[132,264,48,576],[132,264,80,544]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n0_ok : split4 3 33 sc2 q2n0=true := by
  unfold split4; rw [q2n0c33_eq,q2n0c3_eq]; decide +kernel
def q2n1 : List Nat := [33,12,576,384]
def q2n1c33 : List (List Nat) := []
theorem q2n1c33_eq : shortlistM 33 sc2 q2n1 = q2n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n1c3 : List (List Nat) := [[36,520,144,320],[68,520,144,288],[132,520,48,320],[132,520,80,288]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n1_ok : split4 3 33 sc2 q2n1=true := by
  unfold split4; rw [q2n1c33_eq,q2n1c3_eq]; decide +kernel
def q2n2 : List Nat := [33,68,264,640]
def q2n2c33 : List (List Nat) := []
theorem q2n2c33_eq : shortlistM 33 sc2 q2n2 = q2n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n2c3 : List (List Nat) := [[132,520,48,320],[516,72,48,384],[516,136,48,320]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n2_ok : split4 3 33 sc2 q2n2=true := by
  unfold split4; rw [q2n2c33_eq,q2n2c3_eq]; decide +kernel
def q2n3 : List Nat := [33,68,520,384]
def q2n3c33 : List (List Nat) := []
theorem q2n3c33_eq : shortlistM 33 sc2 q2n3 = q2n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n3c3 : List (List Nat) := [[132,264,48,576],[260,72,48,640],[260,136,48,576]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n3_ok : split4 3 33 sc2 q2n3=true := by
  unfold split4; rw [q2n3c33_eq,q2n3c3_eq]; decide +kernel
def q2n4 : List Nat := [33,132,264,576]
def q2n4c33 : List (List Nat) := [[130,20,520,320],[514,12,144,320],[514,20,72,384],[514,20,136,320]]
theorem q2n4c33_eq : shortlistM 33 sc2 q2n4 = q2n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n4c3 : List (List Nat) := [[12,48,320,640],[12,144,544,320],[20,72,288,640],[20,72,544,384],[20,136,544,320],[20,520,288,192],[36,520,144,320],[68,520,48,384],[68,520,144,288],[516,72,48,384],[516,72,144,288],[516,136,48,320]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n4_ok : split4 3 33 sc2 q2n4=true := by
  unfold split4; rw [q2n4c33_eq,q2n4c3_eq]; decide +kernel
def q2n5 : List Nat := [33,132,520,320]
def q2n5c33 : List (List Nat) := [[130,20,264,576],[258,12,144,576],[258,20,72,640],[258,20,136,576]]
theorem q2n5c33_eq : shortlistM 33 sc2 q2n5 = q2n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n5c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,264,544,192],[36,264,144,576],[68,264,48,640],[68,264,144,544],[260,72,48,640],[260,72,144,544],[260,136,48,576]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n5_ok : split4 3 33 sc2 q2n5=true := by
  unfold split4; rw [q2n5c33_eq,q2n5c3_eq]; decide +kernel
def q2n6 : List Nat := [33,260,72,640]
def q2n6c33 : List (List Nat) := [[130,516,264,80],[258,132,520,80],[258,516,136,80]]
theorem q2n6c33_eq : shortlistM 33 sc2 q2n6 = q2n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n6c3 : List (List Nat) := [[12,80,544,384],[36,520,80,384],[132,264,80,544],[132,520,80,288],[516,136,80,288]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n6_ok : split4 3 33 sc2 q2n6=true := by
  unfold split4; rw [q2n6c33_eq,q2n6c3_eq]; decide +kernel
def q2n7 : List Nat := [33,260,136,576]
def q2n7c33 : List (List Nat) := [[130,20,520,320]]
theorem q2n7c33_eq : shortlistM 33 sc2 q2n7 = q2n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n7c3 : List (List Nat) := [[20,72,544,384],[20,520,288,192]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n7_ok : split4 3 33 sc2 q2n7=true := by
  unfold split4; rw [q2n7c33_eq,q2n7c3_eq]; decide +kernel
def q2n8 : List Nat := [33,260,520,192]
def q2n8c33 : List (List Nat) := []
theorem q2n8c33_eq : shortlistM 33 sc2 q2n8 = q2n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n8c3 : List (List Nat) := []
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n8_ok : split4 3 33 sc2 q2n8=true := by
  unfold split4; rw [q2n8c33_eq,q2n8c3_eq]; decide +kernel
def q2n9 : List Nat := [33,516,72,384]
def q2n9c33 : List (List Nat) := [[130,260,520,80],[514,132,264,80],[514,260,136,80]]
theorem q2n9c33_eq : shortlistM 33 sc2 q2n9 = q2n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n9c3 : List (List Nat) := [[12,80,288,640],[36,264,80,640],[132,264,80,544],[132,520,80,288],[260,136,80,544]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n9_ok : split4 3 33 sc2 q2n9=true := by
  unfold split4; rw [q2n9c33_eq,q2n9c3_eq]; decide +kernel
def q2n10 : List Nat := [33,516,136,320]
def q2n10c33 : List (List Nat) := [[130,20,264,576]]
theorem q2n10c33_eq : shortlistM 33 sc2 q2n10 = q2n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n10c3 : List (List Nat) := [[20,72,288,640],[20,264,544,192]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n10_ok : split4 3 33 sc2 q2n10=true := by
  unfold split4; rw [q2n10c33_eq,q2n10c3_eq]; decide +kernel
def q2n11 : List Nat := [33,516,264,192]
def q2n11c33 : List (List Nat) := []
theorem q2n11c33_eq : shortlistM 33 sc2 q2n11 = q2n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n11c3 : List (List Nat) := []
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n11_ok : split4 3 33 sc2 q2n11=true := by
  unfold split4; rw [q2n11c33_eq,q2n11c3_eq]; decide +kernel
def q2n12 : List Nat := [129,12,288,576]
def q2n12c33 : List (List Nat) := []
theorem q2n12c33_eq : shortlistM 33 sc2 q2n12 = q2n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n12c3 : List (List Nat) := [[36,72,528,384],[36,136,528,320],[36,520,144,320],[132,520,48,320],[516,72,48,384],[516,136,48,320]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n12_ok : split4 3 33 sc2 q2n12=true := by
  unfold split4; rw [q2n12c33_eq,q2n12c3_eq]; decide +kernel
def q2n13 : List Nat := [129,12,544,320]
def q2n13c33 : List (List Nat) := []
theorem q2n13c33_eq : shortlistM 33 sc2 q2n13 = q2n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n13c3 : List (List Nat) := [[36,72,272,640],[36,136,272,576],[36,264,144,576],[132,264,48,576],[260,72,48,640],[260,136,48,576]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n13_ok : split4 3 33 sc2 q2n13=true := by
  unfold split4; rw [q2n13c33_eq,q2n13c3_eq]; decide +kernel
def q2n14 : List Nat := [129,36,264,576]
def q2n14c33 : List (List Nat) := [[514,12,144,320]]
theorem q2n14c33_eq : shortlistM 33 sc2 q2n14 = q2n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n14c3 : List (List Nat) := [[12,48,320,640],[12,144,544,320],[132,520,48,320],[516,72,48,384],[516,72,144,288],[516,136,48,320]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n14_ok : split4 3 33 sc2 q2n14=true := by
  unfold split4; rw [q2n14c33_eq,q2n14c3_eq]; decide +kernel
def q2n15 : List Nat := [129,36,520,320]
def q2n15c33 : List (List Nat) := [[258,12,144,576]]
theorem q2n15c33_eq : shortlistM 33 sc2 q2n15 = q2n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n15c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[132,264,48,576],[260,72,48,640],[260,72,144,544],[260,136,48,576]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n15_ok : split4 3 33 sc2 q2n15=true := by
  unfold split4; rw [q2n15c33_eq,q2n15c3_eq]; decide +kernel
def q2n16 : List Nat := [129,68,264,544]
def q2n16c33 : List (List Nat) := [[66,12,272,640],[66,132,520,272],[66,516,136,272]]
theorem q2n16c33_eq : shortlistM 33 sc2 q2n16 = q2n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n16c3 : List (List Nat) := [[12,48,320,640],[12,272,96,640],[36,72,272,640],[36,520,272,192],[132,520,48,320],[132,520,272,96],[260,72,48,640],[260,520,48,192],[516,72,48,384],[516,136,48,320],[516,136,272,96]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n16_ok : split4 3 33 sc2 q2n16=true := by
  unfold split4; rw [q2n16c33_eq,q2n16c3_eq]; decide +kernel
def q2n17 : List Nat := [129,68,520,288]
def q2n17c33 : List (List Nat) := [[66,12,528,384],[66,132,264,528],[66,260,136,528]]
theorem q2n17c33_eq : shortlistM 33 sc2 q2n17 = q2n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n17c3 : List (List Nat) := [[12,48,576,384],[12,528,96,384],[36,72,528,384],[36,264,528,192],[132,264,48,576],[132,264,528,96],[260,72,48,640],[260,136,48,576],[260,136,528,96],[516,72,48,384],[516,264,48,192]]
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n17_ok : split4 3 33 sc2 q2n17=true := by
  unfold split4; rw [q2n17c33_eq,q2n17c3_eq]; decide +kernel
def q2n18 : List Nat := [129,260,72,544]
def q2n18c33 : List (List Nat) := []
theorem q2n18c33_eq : shortlistM 33 sc2 q2n18 = q2n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n18c3 : List (List Nat) := []
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n18_ok : split4 3 33 sc2 q2n18=true := by
  unfold split4; rw [q2n18c33_eq,q2n18c3_eq]; decide +kernel
def q2n19 : List Nat := [129,260,520,96]
def q2n19c33 : List (List Nat) := []
theorem q2n19c33_eq : shortlistM 33 sc2 q2n19 = q2n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n19c3 : List (List Nat) := [[516,72,48,384],[516,264,48,192]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n19_ok : split4 3 33 sc2 q2n19=true := by
  unfold split4; rw [q2n19c33_eq,q2n19c3_eq]; decide +kernel
def q2n20 : List Nat := [129,516,72,288]
def q2n20c33 : List (List Nat) := []
theorem q2n20c33_eq : shortlistM 33 sc2 q2n20 = q2n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n20c3 : List (List Nat) := []
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n20_ok : split4 3 33 sc2 q2n20=true := by
  unfold split4; rw [q2n20c33_eq,q2n20c3_eq]; decide +kernel
def q2n21 : List Nat := [129,516,264,96]
def q2n21c33 : List (List Nat) := []
theorem q2n21c33_eq : shortlistM 33 sc2 q2n21 = q2n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n21c3 : List (List Nat) := [[260,72,48,640],[260,520,48,192]]
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n21_ok : split4 3 33 sc2 q2n21=true := by
  unfold split4; rw [q2n21c33_eq,q2n21c3_eq]; decide +kernel
def q2n22 : List Nat := [257,12,96,640]
def q2n22c33 : List (List Nat) := []
theorem q2n22c33_eq : shortlistM 33 sc2 q2n22 = q2n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n22c3 : List (List Nat) := [[36,72,528,384],[36,264,528,192],[36,520,80,384],[68,520,48,384],[516,72,48,384],[516,264,48,192]]
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n22_ok : split4 3 33 sc2 q2n22=true := by
  unfold split4; rw [q2n22c33_eq,q2n22c3_eq]; decide +kernel
def q2n23 : List Nat := [257,12,544,192]
def q2n23c33 : List (List Nat) := [[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q2n23c33_eq : shortlistM 33 sc2 q2n23 = q2n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n23c3 : List (List Nat) := [[68,136,528,288],[68,520,144,288],[132,72,528,288],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,136,528,96],[260,520,144,96],[516,72,144,288],[516,136,80,288],[516,136,272,96],[516,264,144,96]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n23_ok : split4 3 33 sc2 q2n23=true := by
  unfold split4; rw [q2n23c33_eq,q2n23c3_eq]; decide +kernel
def q2n24 : List Nat := [257,36,72,640]
def q2n24c33 : List (List Nat) := [[258,132,520,80],[258,516,136,80],[514,12,80,384],[514,132,264,80]]
theorem q2n24c33_eq : shortlistM 33 sc2 q2n24 = q2n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n24c3 : List (List Nat) := [[12,80,544,384],[132,264,80,544],[132,520,80,288],[516,136,80,288]]
theorem q2n24c3_eq : shortlistM 3 sc2 q2n24 = q2n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n24_ok : split4 3 33 sc2 q2n24=true := by
  unfold split4; rw [q2n24c33_eq,q2n24c3_eq]; decide +kernel
def q2n25 : List Nat := [257,36,136,576]
def q2n25c33 : List (List Nat) := [[514,12,144,320],[514,20,72,384]]
theorem q2n25c33_eq : shortlistM 33 sc2 q2n25 = q2n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n25c3 : List (List Nat) := [[12,144,544,320],[20,72,288,640],[20,72,544,384],[68,520,144,288],[132,72,528,288],[516,72,144,288]]
theorem q2n25c3_eq : shortlistM 3 sc2 q2n25 = q2n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n25_ok : split4 3 33 sc2 q2n25=true := by
  unfold split4; rw [q2n25c33_eq,q2n25c3_eq]; decide +kernel
def q2n26 : List Nat := [257,36,520,192]
def q2n26c33 : List (List Nat) := [[258,12,144,576],[258,68,136,528],[258,132,72,528],[258,516,72,144],[514,68,264,144],[514,260,72,144]]
theorem q2n26c33_eq : shortlistM 33 sc2 q2n26 = q2n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n26c3 : List (List Nat) := [[12,144,288,576],[12,528,96,384],[68,136,528,288],[68,264,144,544],[132,72,528,288],[132,264,528,96],[260,72,144,544],[260,136,528,96],[516,72,144,288],[516,264,144,96]]
theorem q2n26c3_eq : shortlistM 3 sc2 q2n26 = q2n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n26_ok : split4 3 33 sc2 q2n26=true := by
  unfold split4; rw [q2n26c33_eq,q2n26c3_eq]; decide +kernel
def q2n27 : List Nat := [257,68,136,544]
def q2n27c33 : List (List Nat) := [[66,12,272,640],[66,12,528,384],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272]]
theorem q2n27c33_eq : shortlistM 33 sc2 q2n27 = q2n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n27c3 : List (List Nat) := [[12,528,288,192],[20,72,288,640],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,264,528,192],[36,520,272,192],[132,72,528,288]]
theorem q2n27c3_eq : shortlistM 3 sc2 q2n27 = q2n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n27_ok : split4 3 33 sc2 q2n27=true := by
  unfold split4; rw [q2n27c33_eq,q2n27c3_eq]; decide +kernel
def q2n28 : List Nat := [257,132,72,544]
def q2n28c33 : List (List Nat) := [[130,20,264,576],[130,20,520,320],[258,20,136,576],[258,20,520,192],[514,20,136,320],[514,20,264,192]]
theorem q2n28c33_eq : shortlistM 33 sc2 q2n28 = q2n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n28c3 : List (List Nat) := [[20,136,288,576],[20,520,288,192]]
theorem q2n28c3_eq : shortlistM 3 sc2 q2n28 = q2n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n28_ok : split4 3 33 sc2 q2n28=true := by
  unfold split4; rw [q2n28c33_eq,q2n28c3_eq]; decide +kernel
def q2n29 : List Nat := [257,132,520,96]
def q2n29c33 : List (List Nat) := [[258,20,72,640],[514,20,72,384],[514,20,264,192]]
theorem q2n29c33_eq : shortlistM 33 sc2 q2n29 = q2n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n29c3 : List (List Nat) := [[12,48,576,384],[20,72,288,640],[20,72,544,384],[20,264,544,192],[68,264,48,640],[260,72,48,640],[516,72,48,384],[516,264,48,192]]
theorem q2n29c3_eq : shortlistM 3 sc2 q2n29 = q2n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n29_ok : split4 3 33 sc2 q2n29=true := by
  unfold split4; rw [q2n29c33_eq,q2n29c3_eq]; decide +kernel
def q2n30 : List Nat := [257,516,136,96]
def q2n30c33 : List (List Nat) := [[514,20,264,192]]
theorem q2n30c33_eq : shortlistM 33 sc2 q2n30 = q2n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n30c3 : List (List Nat) := [[12,528,288,192],[20,72,288,640],[20,264,544,192],[20,520,288,192],[36,264,528,192]]
theorem q2n30c3_eq : shortlistM 3 sc2 q2n30 = q2n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n30_ok : split4 3 33 sc2 q2n30=true := by
  unfold split4; rw [q2n30c33_eq,q2n30c3_eq]; decide +kernel
def q2n31 : List Nat := [513,12,96,384]
def q2n31c33 : List (List Nat) := []
theorem q2n31c33_eq : shortlistM 33 sc2 q2n31 = q2n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n31c3 : List (List Nat) := [[36,72,272,640],[36,264,80,640],[36,520,272,192],[68,264,48,640],[260,72,48,640],[260,520,48,192]]
theorem q2n31c3_eq : shortlistM 3 sc2 q2n31 = q2n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n31_ok : split4 3 33 sc2 q2n31=true := by
  unfold split4; rw [q2n31c33_eq,q2n31c3_eq]; decide +kernel
def q2n32 : List Nat := [513,12,288,192]
def q2n32c33 : List (List Nat) := [[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[66,516,264,144],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q2n32c33_eq : shortlistM 33 sc2 q2n32 = q2n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n32c3 : List (List Nat) := [[68,136,272,544],[68,264,144,544],[132,72,272,544],[132,264,80,544],[132,264,528,96],[132,520,272,96],[260,72,144,544],[260,136,80,544],[260,136,528,96],[260,520,144,96],[516,136,272,96],[516,264,144,96]]
theorem q2n32c3_eq : shortlistM 3 sc2 q2n32 = q2n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n32_ok : split4 3 33 sc2 q2n32=true := by
  unfold split4; rw [q2n32c33_eq,q2n32c3_eq]; decide +kernel
def q2n33 : List Nat := [513,36,72,384]
def q2n33c33 : List (List Nat) := [[258,12,80,640],[258,132,520,80],[514,132,264,80],[514,260,136,80]]
theorem q2n33c33_eq : shortlistM 33 sc2 q2n33 = q2n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n33c3 : List (List Nat) := [[12,80,288,640],[132,264,80,544],[132,520,80,288],[260,136,80,544]]
theorem q2n33c3_eq : shortlistM 3 sc2 q2n33 = q2n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n33_ok : split4 3 33 sc2 q2n33=true := by
  unfold split4; rw [q2n33c33_eq,q2n33c3_eq]; decide +kernel
def q2n34 : List Nat := [513,36,136,320]
def q2n34c33 : List (List Nat) := [[258,12,144,576],[258,20,72,640]]
theorem q2n34c33_eq : shortlistM 33 sc2 q2n34 = q2n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n34c3 : List (List Nat) := [[12,144,288,576],[20,72,288,640],[20,72,544,384],[68,264,144,544],[132,72,272,544],[260,72,144,544]]
theorem q2n34c3_eq : shortlistM 3 sc2 q2n34 = q2n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n34_ok : split4 3 33 sc2 q2n34=true := by
  unfold split4; rw [q2n34c33_eq,q2n34c3_eq]; decide +kernel
def q2n35 : List Nat := [513,36,264,192]
def q2n35c33 : List (List Nat) := [[258,68,520,144],[258,516,72,144],[514,12,144,320],[514,68,136,272],[514,132,72,272],[514,260,72,144]]
theorem q2n35c33_eq : shortlistM 33 sc2 q2n35 = q2n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n35c3 : List (List Nat) := [[12,144,544,320],[12,272,96,640],[68,136,272,544],[68,520,144,288],[132,72,272,544],[132,520,272,96],[260,72,144,544],[260,520,144,96],[516,72,144,288],[516,136,272,96]]
theorem q2n35c3_eq : shortlistM 3 sc2 q2n35 = q2n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n35_ok : split4 3 33 sc2 q2n35=true := by
  unfold split4; rw [q2n35c33_eq,q2n35c3_eq]; decide +kernel
def q2n36 : List Nat := [513,68,136,288]
def q2n36c33 : List (List Nat) := [[66,12,272,640],[66,12,528,384],[66,20,264,640],[66,20,520,384],[66,132,264,528],[66,132,520,272]]
theorem q2n36c33_eq : shortlistM 33 sc2 q2n36 = q2n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n36c3 : List (List Nat) := [[12,272,544,192],[20,72,544,384],[20,264,544,192],[36,72,272,640],[36,72,528,384],[36,264,528,192],[36,520,272,192],[132,72,272,544]]
theorem q2n36c3_eq : shortlistM 3 sc2 q2n36 = q2n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n36_ok : split4 3 33 sc2 q2n36=true := by
  unfold split4; rw [q2n36c33_eq,q2n36c3_eq]; decide +kernel
def q2n37 : List Nat := [513,132,72,288]
def q2n37c33 : List (List Nat) := [[130,20,264,576],[130,20,520,320],[258,20,136,576],[258,20,520,192],[514,20,136,320],[514,20,264,192]]
theorem q2n37c33_eq : shortlistM 33 sc2 q2n37 = q2n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n37c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192]]
theorem q2n37c3_eq : shortlistM 3 sc2 q2n37 = q2n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n37_ok : split4 3 33 sc2 q2n37=true := by
  unfold split4; rw [q2n37c33_eq,q2n37c3_eq]; decide +kernel
def q2n38 : List Nat := [513,132,264,96]
def q2n38c33 : List (List Nat) := [[258,20,72,640],[258,20,520,192],[514,20,72,384]]
theorem q2n38c33_eq : shortlistM 33 sc2 q2n38 = q2n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n38c3 : List (List Nat) := [[12,48,320,640],[20,72,288,640],[20,72,544,384],[20,520,288,192],[68,520,48,384],[260,72,48,640],[260,520,48,192],[516,72,48,384]]
theorem q2n38c3_eq : shortlistM 3 sc2 q2n38 = q2n38c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n38_ok : split4 3 33 sc2 q2n38=true := by
  unfold split4; rw [q2n38c33_eq,q2n38c3_eq]; decide +kernel
def q2n39 : List Nat := [513,260,136,96]
def q2n39c33 : List (List Nat) := [[258,20,520,192]]
theorem q2n39c33_eq : shortlistM 33 sc2 q2n39 = q2n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
def q2n39c3 : List (List Nat) := [[12,272,544,192],[20,72,544,384],[20,264,544,192],[20,520,288,192],[36,520,272,192]]
theorem q2n39c3_eq : shortlistM 3 sc2 q2n39 = q2n39c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n39_ok : split4 3 33 sc2 q2n39=true := by
  unfold split4; rw [q2n39c33_eq,q2n39c3_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 18)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24,q2n25,q2n26,q2n27,q2n28,q2n29,q2n30,q2n31,q2n32,q2n33,q2n34,q2n35,q2n36,q2n37,q2n38,q2n39] := by rw [opts18_eq]; decide +kernel
theorem q2ok : checkFirst4 3 18 33 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,q2n25_ok,q2n26_ok,q2n27_ok,q2n28_ok,q2n29_ok,q2n30_ok,q2n31_ok,q2n32_ok,q2n33_ok,q2n34_ok,q2n35_ok,q2n36_ok,q2n37_ok,q2n38_ok,q2n39_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X18X33
