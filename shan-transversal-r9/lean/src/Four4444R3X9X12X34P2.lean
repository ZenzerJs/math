import Four4444R3X9X12X34Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X34
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc2 : List Nat := [65,132,264,528]
def q2ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,260,96,640],[18,260,160,576],[18,260,544,192],[18,516,96,384],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,260,48,640],[66,260,144,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,96,768],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[130,516,272,96],[258,20,96,640],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,68,48,640],[258,68,144,544],[258,516,48,192],[258,516,80,160],[258,516,144,96],[514,20,96,384],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,260,48,192],[514,260,80,160],[514,260,144,96]]
theorem q2ac9_eq : (opts9.filter (looseApart sc2)) = q2ac9 := by decide +kernel
def q2ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,96,768],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,272,544,192],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,96,768],[20,136,288,576],[20,136,544,320],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,136,80,768],[36,136,272,576],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,48,768],[68,136,272,544],[68,520,48,384],[68,520,144,288],[68,520,272,160],[260,72,48,640],[260,72,144,544],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,136,272,96]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [33,18,192,768]
def q2n0c9 : List (List Nat) := [[130,36,272,576],[514,68,272,160]]
theorem q2n0c9_eq : shortlistM 9 sc2 q2n0 = q2n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n0c3 : List (List Nat) := [[12,272,160,576],[36,72,272,640],[36,136,272,576],[68,520,272,160],[516,72,272,160]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n0_ok : split4 9 3 sc2 q2n0=true := by
  unfold split4; rw [q2n0c3_eq,q2n0c9_eq]; decide +kernel
def q2n1 : List Nat := [33,18,320,640]
def q2n1c9 : List (List Nat) := [[66,36,144,768],[66,516,144,288],[258,36,144,576]]
theorem q2n1c9_eq : shortlistM 9 sc2 q2n1 = q2n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n1c3 : List (List Nat) := [[12,144,288,576],[36,72,144,768],[68,520,144,288],[516,72,144,288]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n1_ok : split4 9 3 sc2 q2n1=true := by
  unfold split4; rw [q2n1c3_eq,q2n1c9_eq]; decide +kernel
def q2n2 : List Nat := [33,18,576,384]
def q2n2c9 : List (List Nat) := [[130,36,80,768],[130,260,80,544]]
theorem q2n2c9_eq : shortlistM 9 sc2 q2n2 = q2n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n2c3 : List (List Nat) := [[36,136,80,768],[260,136,80,544]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n2_ok : split4 9 3 sc2 q2n2=true := by
  unfold split4; rw [q2n2c3_eq,q2n2c9_eq]; decide +kernel
def q2n3 : List Nat := [33,66,144,768]
def q2n3c9 : List (List Nat) := [[18,36,320,640],[258,68,48,640],[514,36,272,192],[514,68,48,384],[514,68,272,160]]
theorem q2n3c9_eq : shortlistM 9 sc2 q2n3 = q2n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n3c3 : List (List Nat) := [[12,48,320,640],[36,72,272,640],[36,520,272,192],[68,520,48,384],[68,520,272,160]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n3_ok : split4 9 3 sc2 q2n3=true := by
  unfold split4; rw [q2n3c3_eq,q2n3c9_eq]; decide +kernel
def q2n4 : List Nat := [33,66,272,640]
def q2n4c9 : List (List Nat) := [[514,36,144,320]]
theorem q2n4c9_eq : shortlistM 9 sc2 q2n4 = q2n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n4c3 : List (List Nat) := [[36,520,144,320]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n4_ok : split4 9 3 sc2 q2n4=true := by
  unfold split4; rw [q2n4c3_eq,q2n4c9_eq]; decide +kernel
def q2n5 : List Nat := [33,130,80,768]
def q2n5c9 : List (List Nat) := [[18,36,576,384],[18,516,288,192],[258,516,48,192],[514,36,272,192],[514,68,48,384],[514,260,48,192]]
theorem q2n5c9_eq : shortlistM 9 sc2 q2n5 = q2n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n5c3 : List (List Nat) := [[12,48,576,384],[36,136,272,576],[36,520,272,192],[68,520,48,384],[260,136,48,576],[260,520,48,192],[516,72,48,384],[516,136,48,320]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n5_ok : split4 9 3 sc2 q2n5=true := by
  unfold split4; rw [q2n5c3_eq,q2n5c9_eq]; decide +kernel
def q2n6 : List Nat := [33,130,272,576]
def q2n6c9 : List (List Nat) := [[18,36,192,768],[18,68,544,384],[18,260,544,192],[66,20,544,384],[514,20,96,384],[514,36,80,384]]
theorem q2n6c9_eq : shortlistM 9 sc2 q2n6 = q2n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n6c3 : List (List Nat) := [[12,80,544,384],[20,72,544,384],[20,136,96,768],[20,136,544,320],[20,520,96,384],[36,136,80,768],[36,520,80,384],[260,136,80,544]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n6_ok : split4 9 3 sc2 q2n6=true := by
  unfold split4; rw [q2n6c3_eq,q2n6c9_eq]; decide +kernel
def q2n7 : List Nat := [33,258,80,640]
def q2n7c9 : List (List Nat) := [[18,516,288,192],[66,516,144,288],[514,36,144,320],[514,68,144,288]]
theorem q2n7c9_eq : shortlistM 9 sc2 q2n7 = q2n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n7c3 : List (List Nat) := [[36,520,144,320],[68,520,144,288],[516,72,144,288]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n7_ok : split4 9 3 sc2 q2n7=true := by
  unfold split4; rw [q2n7c3_eq,q2n7c9_eq]; decide +kernel
def q2n8 : List Nat := [33,258,144,576]
def q2n8c9 : List (List Nat) := [[18,36,320,640],[514,36,80,384]]
theorem q2n8c9_eq : shortlistM 9 sc2 q2n8 = q2n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n8c3 : List (List Nat) := [[36,520,80,384]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n8_ok : split4 9 3 sc2 q2n8=true := by
  unfold split4; rw [q2n8c3_eq,q2n8c9_eq]; decide +kernel
def q2n9 : List Nat := [33,514,80,384]
def q2n9c9 : List (List Nat) := [[130,36,272,576],[130,260,48,576],[258,36,144,576]]
theorem q2n9c9_eq : shortlistM 9 sc2 q2n9 = q2n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n9c3 : List (List Nat) := [[36,136,272,576],[36,520,272,192],[260,136,48,576],[260,520,48,192]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n9_ok : split4 9 3 sc2 q2n9=true := by
  unfold split4; rw [q2n9c3_eq,q2n9c9_eq]; decide +kernel
def q2n10 : List Nat := [33,514,144,320]
def q2n10c9 : List (List Nat) := [[66,36,272,640],[258,36,80,640],[258,68,48,640]]
theorem q2n10c9_eq : shortlistM 9 sc2 q2n10 = q2n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n10c3 : List (List Nat) := [[36,72,272,640],[36,520,80,384],[36,520,272,192],[68,520,48,384]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n10_ok : split4 9 3 sc2 q2n10=true := by
  unfold split4; rw [q2n10c3_eq,q2n10c9_eq]; decide +kernel
def q2n11 : List Nat := [33,514,272,192]
def q2n11c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,36,144,768],[130,36,80,768]]
theorem q2n11c9_eq : shortlistM 9 sc2 q2n11 = q2n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n11c3 : List (List Nat) := [[12,80,160,768],[20,72,160,768],[36,72,144,768],[36,136,80,768],[36,520,80,384]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n11_ok : split4 9 3 sc2 q2n11=true := by
  unfold split4; rw [q2n11c3_eq,q2n11c9_eq]; decide +kernel
def q2n12 : List Nat := [129,18,96,768]
def q2n12c9 : List (List Nat) := [[130,36,272,576]]
theorem q2n12c9_eq : shortlistM 9 sc2 q2n12 = q2n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n12c3 : List (List Nat) := [[12,272,160,576],[12,272,544,192],[36,520,272,192],[516,72,272,160]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n12_ok : split4 9 3 sc2 q2n12=true := by
  unfold split4; rw [q2n12c3_eq,q2n12c9_eq]; decide +kernel
def q2n13 : List Nat := [129,18,288,576]
def q2n13c9 : List (List Nat) := [[130,20,96,768],[130,36,80,768]]
theorem q2n13c9_eq : shortlistM 9 sc2 q2n13 = q2n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n13c3 : List (List Nat) := [[12,80,544,384],[20,520,96,384],[36,520,80,384]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n13_ok : split4 9 3 sc2 q2n13=true := by
  unfold split4; rw [q2n13c3_eq,q2n13c9_eq]; decide +kernel
def q2n14 : List Nat := [129,18,544,320]
def q2n14c9 : List (List Nat) := [[130,20,96,768],[130,20,288,576],[130,36,272,576],[130,516,272,96]]
theorem q2n14c9_eq : shortlistM 9 sc2 q2n14 = q2n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n14c3 : List (List Nat) := [[12,48,576,384],[12,272,96,640],[20,72,288,640],[20,520,96,384],[36,72,272,640],[516,72,48,384]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n14_ok : split4 9 3 sc2 q2n14=true := by
  unfold split4; rw [q2n14c3_eq,q2n14c9_eq]; decide +kernel
def q2n15 : List Nat := [129,66,48,768]
def q2n15c9 : List (List Nat) := []
theorem q2n15c9_eq : shortlistM 9 sc2 q2n15 = q2n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n15c3 : List (List Nat) := [[516,72,272,160]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n15_ok : split4 9 3 sc2 q2n15=true := by
  unfold split4; rw [q2n15c3_eq,q2n15c9_eq]; decide +kernel
def q2n16 : List Nat := [129,66,272,544]
def q2n16c9 : List (List Nat) := [[514,20,96,384]]
theorem q2n16c9_eq : shortlistM 9 sc2 q2n16 = q2n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n16c3 : List (List Nat) := [[20,520,96,384]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n16_ok : split4 9 3 sc2 q2n16=true := by
  unfold split4; rw [q2n16c3_eq,q2n16c9_eq]; decide +kernel
def q2n17 : List Nat := [129,258,48,576]
def q2n17c9 : List (List Nat) := [[130,36,80,768],[514,36,80,384]]
theorem q2n17c9_eq : shortlistM 9 sc2 q2n17 = q2n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n17c3 : List (List Nat) := [[36,136,80,768],[36,520,80,384]]
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n17_ok : split4 9 3 sc2 q2n17=true := by
  unfold split4; rw [q2n17c3_eq,q2n17c9_eq]; decide +kernel
def q2n18 : List Nat := [129,258,80,544]
def q2n18c9 : List (List Nat) := []
theorem q2n18c9_eq : shortlistM 9 sc2 q2n18 = q2n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n18c3 : List (List Nat) := [[516,72,48,384]]
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n18_ok : split4 9 3 sc2 q2n18=true := by
  unfold split4; rw [q2n18c3_eq,q2n18c9_eq]; decide +kernel
def q2n19 : List Nat := [129,514,48,320]
def q2n19c9 : List (List Nat) := [[66,36,144,768],[130,36,80,768]]
theorem q2n19c9_eq : shortlistM 9 sc2 q2n19 = q2n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n19c3 : List (List Nat) := [[36,72,144,768],[36,520,80,384]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n19_ok : split4 9 3 sc2 q2n19=true := by
  unfold split4; rw [q2n19c3_eq,q2n19c9_eq]; decide +kernel
def q2n20 : List Nat := [129,514,80,288]
def q2n20c9 : List (List Nat) := []
theorem q2n20c9_eq : shortlistM 9 sc2 q2n20 = q2n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n20c3 : List (List Nat) := []
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n20_ok : split4 9 3 sc2 q2n20=true := by
  unfold split4; rw [q2n20c3_eq,q2n20c9_eq]; decide +kernel
def q2n21 : List Nat := [129,514,272,96]
def q2n21c9 : List (List Nat) := []
theorem q2n21c9_eq : shortlistM 9 sc2 q2n21 = q2n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n21c3 : List (List Nat) := []
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n21_ok : split4 9 3 sc2 q2n21=true := by
  unfold split4; rw [q2n21c3_eq,q2n21c9_eq]; decide +kernel
def q2n22 : List Nat := [257,18,96,640]
def q2n22c9 : List (List Nat) := []
theorem q2n22c9_eq : shortlistM 9 sc2 q2n22 = q2n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n22c3 : List (List Nat) := []
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n22_ok : split4 9 3 sc2 q2n22=true := by
  unfold split4; rw [q2n22c3_eq,q2n22c9_eq]; decide +kernel
def q2n23 : List Nat := [257,18,160,576]
def q2n23c9 : List (List Nat) := [[66,20,544,384],[130,20,96,768],[514,20,96,384]]
theorem q2n23c9_eq : shortlistM 9 sc2 q2n23 = q2n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n23c3 : List (List Nat) := [[20,136,96,768],[20,520,96,384]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n23_ok : split4 9 3 sc2 q2n23=true := by
  unfold split4; rw [q2n23c3_eq,q2n23c9_eq]; decide +kernel
def q2n24 : List Nat := [257,18,544,192]
def q2n24c9 : List (List Nat) := [[130,20,96,768],[130,516,272,96],[514,20,96,384]]
theorem q2n24c9_eq : shortlistM 9 sc2 q2n24 = q2n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n24c3 : List (List Nat) := [[12,272,96,640],[20,72,160,768],[20,136,96,768],[20,520,96,384],[36,72,272,640],[516,72,272,160],[516,136,272,96]]
theorem q2n24c3_eq : shortlistM 3 sc2 q2n24 = q2n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n24_ok : split4 9 3 sc2 q2n24=true := by
  unfold split4; rw [q2n24c3_eq,q2n24c9_eq]; decide +kernel
def q2n25 : List Nat := [257,66,48,640]
def q2n25c9 : List (List Nat) := [[18,516,160,320],[514,36,144,320]]
theorem q2n25c9_eq : shortlistM 9 sc2 q2n25 = q2n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n25c3 : List (List Nat) := [[36,520,144,320]]
theorem q2n25c3_eq : shortlistM 3 sc2 q2n25 = q2n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n25_ok : split4 9 3 sc2 q2n25=true := by
  unfold split4; rw [q2n25c3_eq,q2n25c9_eq]; decide +kernel
def q2n26 : List Nat := [257,66,144,544]
def q2n26c9 : List (List Nat) := []
theorem q2n26c9_eq : shortlistM 9 sc2 q2n26 = q2n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n26c3 : List (List Nat) := [[36,72,272,640]]
theorem q2n26c3_eq : shortlistM 3 sc2 q2n26 = q2n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n26_ok : split4 9 3 sc2 q2n26=true := by
  unfold split4; rw [q2n26c3_eq,q2n26c9_eq]; decide +kernel
def q2n27 : List Nat := [257,130,48,576]
def q2n27c9 : List (List Nat) := [[18,516,96,384],[66,20,544,384],[514,20,96,384]]
theorem q2n27c9_eq : shortlistM 9 sc2 q2n27 = q2n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n27c3 : List (List Nat) := [[20,72,544,384],[20,136,96,768],[20,136,544,320],[20,520,96,384]]
theorem q2n27c3_eq : shortlistM 3 sc2 q2n27 = q2n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n27_ok : split4 9 3 sc2 q2n27=true := by
  unfold split4; rw [q2n27c3_eq,q2n27c9_eq]; decide +kernel
def q2n28 : List Nat := [257,130,80,544]
def q2n28c9 : List (List Nat) := [[18,516,96,384],[514,20,96,384]]
theorem q2n28c9_eq : shortlistM 9 sc2 q2n28 = q2n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n28c3 : List (List Nat) := [[20,520,96,384],[516,72,48,384],[516,136,272,96]]
theorem q2n28c3_eq : shortlistM 3 sc2 q2n28 = q2n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n28_ok : split4 9 3 sc2 q2n28=true := by
  unfold split4; rw [q2n28c3_eq,q2n28c9_eq]; decide +kernel
def q2n29 : List Nat := [257,514,48,192]
def q2n29c9 : List (List Nat) := [[66,20,160,768],[66,36,144,768],[66,516,272,160]]
theorem q2n29c9_eq : shortlistM 9 sc2 q2n29 = q2n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n29c3 : List (List Nat) := [[20,72,160,768],[36,72,144,768],[516,72,272,160]]
theorem q2n29c3_eq : shortlistM 3 sc2 q2n29 = q2n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n29_ok : split4 9 3 sc2 q2n29=true := by
  unfold split4; rw [q2n29c3_eq,q2n29c9_eq]; decide +kernel
def q2n30 : List Nat := [257,514,80,160]
def q2n30c9 : List (List Nat) := [[66,516,48,384]]
theorem q2n30c9_eq : shortlistM 9 sc2 q2n30 = q2n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n30c3 : List (List Nat) := []
theorem q2n30c3_eq : shortlistM 3 sc2 q2n30 = q2n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n30_ok : split4 9 3 sc2 q2n30=true := by
  unfold split4; rw [q2n30c3_eq,q2n30c9_eq]; decide +kernel
def q2n31 : List Nat := [257,514,144,96]
def q2n31c9 : List (List Nat) := []
theorem q2n31c9_eq : shortlistM 9 sc2 q2n31 = q2n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n31c3 : List (List Nat) := []
theorem q2n31c3_eq : shortlistM 3 sc2 q2n31 = q2n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n31_ok : split4 9 3 sc2 q2n31=true := by
  unfold split4; rw [q2n31c3_eq,q2n31c9_eq]; decide +kernel
def q2n32 : List Nat := [513,18,96,384]
def q2n32c9 : List (List Nat) := [[130,260,48,576]]
theorem q2n32c9_eq : shortlistM 9 sc2 q2n32 = q2n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n32c3 : List (List Nat) := [[260,520,48,192]]
theorem q2n32c3_eq : shortlistM 3 sc2 q2n32 = q2n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n32_ok : split4 9 3 sc2 q2n32=true := by
  unfold split4; rw [q2n32c3_eq,q2n32c9_eq]; decide +kernel
def q2n33 : List Nat := [513,18,160,320]
def q2n33c9 : List (List Nat) := [[66,20,288,640],[66,36,144,768],[66,260,48,640],[66,516,48,384],[66,516,144,288],[130,20,96,768],[130,68,48,768],[258,20,96,640],[258,68,48,640],[258,516,48,192],[258,516,144,96]]
theorem q2n33c9_eq : shortlistM 9 sc2 q2n33 = q2n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n33c3 : List (List Nat) := [[12,48,192,768],[12,144,96,768],[20,520,96,384],[20,520,288,192],[68,520,48,384],[68,520,144,288],[260,520,48,192],[260,520,144,96]]
theorem q2n33c3_eq : shortlistM 3 sc2 q2n33 = q2n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n33_ok : split4 9 3 sc2 q2n33=true := by
  unfold split4; rw [q2n33c3_eq,q2n33c9_eq]; decide +kernel
def q2n34 : List Nat := [513,18,288,192]
def q2n34c9 : List (List Nat) := [[130,20,96,768],[258,20,96,640],[258,516,144,96]]
theorem q2n34c9_eq : shortlistM 9 sc2 q2n34 = q2n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n34c3 : List (List Nat) := [[12,144,96,768],[20,520,96,384]]
theorem q2n34c3_eq : shortlistM 3 sc2 q2n34 = q2n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n34_ok : split4 9 3 sc2 q2n34=true := by
  unfold split4; rw [q2n34c3_eq,q2n34c9_eq]; decide +kernel
def q2n35 : List Nat := [513,66,48,384]
def q2n35c9 : List (List Nat) := []
theorem q2n35c9_eq : shortlistM 9 sc2 q2n35 = q2n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n35c3 : List (List Nat) := []
theorem q2n35c3_eq : shortlistM 3 sc2 q2n35 = q2n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n35_ok : split4 9 3 sc2 q2n35=true := by
  unfold split4; rw [q2n35c3_eq,q2n35c9_eq]; decide +kernel
def q2n36 : List Nat := [513,66,144,288]
def q2n36c9 : List (List Nat) := [[258,68,48,640]]
theorem q2n36c9_eq : shortlistM 9 sc2 q2n36 = q2n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n36c3 : List (List Nat) := [[68,520,48,384]]
theorem q2n36c3_eq : shortlistM 3 sc2 q2n36 = q2n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n36_ok : split4 9 3 sc2 q2n36=true := by
  unfold split4; rw [q2n36c3_eq,q2n36c9_eq]; decide +kernel
def q2n37 : List Nat := [513,66,272,160]
def q2n37c9 : List (List Nat) := [[514,20,96,384],[514,68,48,384],[514,260,48,192],[514,260,144,96]]
theorem q2n37c9_eq : shortlistM 9 sc2 q2n37 = q2n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n37c3 : List (List Nat) := [[20,520,96,384],[68,520,48,384],[260,520,48,192],[260,520,144,96]]
theorem q2n37c3_eq : shortlistM 3 sc2 q2n37 = q2n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n37_ok : split4 9 3 sc2 q2n37=true := by
  unfold split4; rw [q2n37c3_eq,q2n37c9_eq]; decide +kernel
def q2n38 : List Nat := [513,130,48,320]
def q2n38c9 : List (List Nat) := [[18,516,96,384],[66,36,144,768],[66,516,144,288],[258,516,144,96]]
theorem q2n38c9_eq : shortlistM 9 sc2 q2n38 = q2n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n38c3 : List (List Nat) := [[12,144,96,768],[20,520,96,384],[36,72,144,768],[68,520,144,288],[260,520,144,96],[516,72,144,288]]
theorem q2n38c3_eq : shortlistM 3 sc2 q2n38 = q2n38c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n38_ok : split4 9 3 sc2 q2n38=true := by
  unfold split4; rw [q2n38c3_eq,q2n38c9_eq]; decide +kernel
def q2n39 : List Nat := [513,130,80,288]
def q2n39c9 : List (List Nat) := [[18,516,96,384],[258,516,144,96]]
theorem q2n39c9_eq : shortlistM 9 sc2 q2n39 = q2n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n39c3 : List (List Nat) := [[20,520,96,384],[68,520,48,384],[260,520,144,96]]
theorem q2n39c3_eq : shortlistM 3 sc2 q2n39 = q2n39c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n39_ok : split4 9 3 sc2 q2n39=true := by
  unfold split4; rw [q2n39c3_eq,q2n39c9_eq]; decide +kernel
def q2n40 : List Nat := [513,130,272,96]
def q2n40c9 : List (List Nat) := [[18,260,544,192]]
theorem q2n40c9_eq : shortlistM 9 sc2 q2n40 = q2n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n40c3 : List (List Nat) := [[20,520,288,192],[260,520,48,192]]
theorem q2n40c3_eq : shortlistM 3 sc2 q2n40 = q2n40c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n40_ok : split4 9 3 sc2 q2n40=true := by
  unfold split4; rw [q2n40c3_eq,q2n40c9_eq]; decide +kernel
def q2n41 : List Nat := [513,258,48,192]
def q2n41c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,36,144,768]]
theorem q2n41c9_eq : shortlistM 9 sc2 q2n41 = q2n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n41c3 : List (List Nat) := [[20,72,160,768],[36,72,144,768]]
theorem q2n41c3_eq : shortlistM 3 sc2 q2n41 = q2n41c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n41_ok : split4 9 3 sc2 q2n41=true := by
  unfold split4; rw [q2n41c3_eq,q2n41c9_eq]; decide +kernel
def q2n42 : List Nat := [513,258,80,160]
def q2n42c9 : List (List Nat) := [[18,516,288,192],[66,516,48,384],[66,516,144,288],[514,20,288,192],[514,68,48,384],[514,68,144,288],[514,260,48,192]]
theorem q2n42c9_eq : shortlistM 9 sc2 q2n42 = q2n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n42c3 : List (List Nat) := [[20,520,288,192],[68,520,48,384],[68,520,144,288],[260,520,48,192]]
theorem q2n42c3_eq : shortlistM 3 sc2 q2n42 = q2n42c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n42_ok : split4 9 3 sc2 q2n42=true := by
  unfold split4; rw [q2n42c3_eq,q2n42c9_eq]; decide +kernel
def q2n43 : List Nat := [513,258,144,96]
def q2n43c9 : List (List Nat) := []
theorem q2n43c9_eq : shortlistM 9 sc2 q2n43 = q2n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n43c3 : List (List Nat) := [[20,520,288,192]]
theorem q2n43c3_eq : shortlistM 3 sc2 q2n43 = q2n43c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n43_ok : split4 9 3 sc2 q2n43=true := by
  unfold split4; rw [q2n43c3_eq,q2n43c9_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 12)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24,q2n25,q2n26,q2n27,q2n28,q2n29,q2n30,q2n31,q2n32,q2n33,q2n34,q2n35,q2n36,q2n37,q2n38,q2n39,q2n40,q2n41,q2n42,q2n43] := by rw [opts12_eq]; decide +kernel
theorem q2ok : checkFirst4 9 12 3 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,q2n25_ok,q2n26_ok,q2n27_ok,q2n28_ok,q2n29_ok,q2n30_ok,q2n31_ok,q2n32_ok,q2n33_ok,q2n34_ok,q2n35_ok,q2n36_ok,q2n37_ok,q2n38_ok,q2n39_ok,q2n40_ok,q2n41_ok,q2n42_ok,q2n43_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X9X12X34
