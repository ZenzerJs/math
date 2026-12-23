import Four4444R3X5X24X40Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X24X40
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc2 : List Nat := [66,136,272,544]
def q2ac40 : List (List Nat) := [[65,18,132,768],[65,18,260,640],[65,18,516,384],[65,130,20,768],[65,130,260,528],[65,258,20,640],[65,258,132,528],[65,258,516,144],[65,514,20,384],[65,514,260,144],[129,18,68,768],[129,18,260,576],[129,18,516,320],[129,258,20,576],[129,258,68,528],[129,258,516,80],[129,514,20,320],[129,514,260,80],[257,18,68,640],[257,18,132,576],[257,18,516,192],[257,130,20,576],[257,130,68,528],[257,130,516,80],[257,514,20,192],[257,514,68,144],[257,514,132,80],[513,18,68,384],[513,18,132,320],[513,18,260,192],[513,130,20,320],[513,130,260,80],[513,258,20,192],[513,258,68,144],[513,258,132,80]]
theorem q2ac40_eq : (opts40.filter (looseApart sc2)) = q2ac40 := by decide +kernel
def q2ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,264,96,640],[20,264,160,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,528,384],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[68,264,48,640],[68,264,528,160],[68,520,48,384],[68,520,144,288],[132,72,48,768],[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,48,320],[132,520,80,288],[260,72,48,640],[260,72,528,160],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,264,48,192],[516,264,80,160],[516,264,144,96]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [33,130,68,768]
def q2n0c40 : List (List Nat) := [[257,18,516,192],[257,514,20,192]]
theorem q2n0c40_eq : shortlistM 40 sc2 q2n0 = q2n0c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n0c3 : List (List Nat) := [[12,144,288,576],[12,528,288,192],[20,520,288,192],[516,72,144,288]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n0_ok : split4 3 40 sc2 q2n0=true := by
  unfold split4; rw [q2n0c40_eq,q2n0c3_eq]; decide +kernel
def q2n1 : List Nat := [33,130,260,576]
def q2n1c40 : List (List Nat) := [[65,18,516,384],[65,258,516,144],[65,514,20,384]]
theorem q2n1c40_eq : shortlistM 40 sc2 q2n1 = q2n1c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n1c3 : List (List Nat) := [[12,144,96,768],[12,528,96,384],[20,520,96,384],[36,72,144,768],[36,72,528,384],[36,520,80,384],[516,264,144,96]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n1_ok : split4 3 40 sc2 q2n1=true := by
  unfold split4; rw [q2n1c40_eq,q2n1c3_eq]; decide +kernel
def q2n2 : List Nat := [33,130,516,320]
def q2n2c40 : List (List Nat) := []
theorem q2n2c40_eq : shortlistM 40 sc2 q2n2 = q2n2c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n2c3 : List (List Nat) := [[20,264,96,640],[36,264,80,640]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n2_ok : split4 3 40 sc2 q2n2=true := by
  unfold split4; rw [q2n2c40_eq,q2n2c3_eq]; decide +kernel
def q2n3 : List Nat := [33,258,68,640]
def q2n3c40 : List (List Nat) := []
theorem q2n3c40_eq : shortlistM 40 sc2 q2n3 = q2n3c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n3c3 : List (List Nat) := [[12,80,160,768],[12,528,160,320],[20,264,160,576],[20,520,160,320],[516,264,80,160]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n3_ok : split4 3 40 sc2 q2n3=true := by
  unfold split4; rw [q2n3c40_eq,q2n3c3_eq]; decide +kernel
def q2n4 : List Nat := [33,258,132,576]
def q2n4c40 : List (List Nat) := [[257,130,516,80]]
theorem q2n4c40_eq : shortlistM 40 sc2 q2n4 = q2n4c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n4c3 : List (List Nat) := [[12,528,96,384],[20,264,96,640],[20,520,96,384],[36,72,528,384],[36,264,80,640],[36,520,80,384],[260,520,144,96],[516,264,144,96]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n4_ok : split4 3 40 sc2 q2n4=true := by
  unfold split4; rw [q2n4c40_eq,q2n4c3_eq]; decide +kernel
def q2n5 : List Nat := [33,258,516,192]
def q2n5c40 : List (List Nat) := [[257,130,20,576]]
theorem q2n5c40_eq : shortlistM 40 sc2 q2n5 = q2n5c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n5c3 : List (List Nat) := [[12,48,320,640],[12,144,96,768],[36,72,144,768]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n5_ok : split4 3 40 sc2 q2n5=true := by
  unfold split4; rw [q2n5c40_eq,q2n5c3_eq]; decide +kernel
def q2n6 : List Nat := [33,514,68,384]
def q2n6c40 : List (List Nat) := [[65,18,132,768],[257,18,132,576]]
theorem q2n6c40_eq : shortlistM 40 sc2 q2n6 = q2n6c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n6c3 : List (List Nat) := [[12,48,192,768],[12,144,96,768],[12,144,288,576],[12,528,160,320],[12,528,288,192],[20,264,160,576],[20,520,160,320],[20,520,288,192],[132,264,48,576],[132,264,528,96],[132,520,48,320],[260,520,48,192],[260,520,144,96]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n6_ok : split4 3 40 sc2 q2n6=true := by
  unfold split4; rw [q2n6c40_eq,q2n6c3_eq]; decide +kernel
def q2n7 : List Nat := [33,514,132,320]
def q2n7c40 : List (List Nat) := [[257,18,68,640],[257,18,516,192]]
theorem q2n7c40_eq : shortlistM 40 sc2 q2n7 = q2n7c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n7c3 : List (List Nat) := [[20,264,96,640],[20,520,96,384],[36,264,80,640],[36,520,80,384],[260,520,80,160],[516,264,80,160]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n7_ok : split4 3 40 sc2 q2n7=true := by
  unfold split4; rw [q2n7c40_eq,q2n7c3_eq]; decide +kernel
def q2n8 : List Nat := [33,514,260,192]
def q2n8c40 : List (List Nat) := [[65,18,132,768],[129,18,68,768],[257,18,132,576]]
theorem q2n8c40_eq : shortlistM 40 sc2 q2n8 = q2n8c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n8c3 : List (List Nat) := [[12,48,576,384],[12,144,96,768],[12,144,288,576],[12,528,96,384],[36,72,144,768],[36,72,528,384],[132,72,48,768],[132,72,528,288]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n8_ok : split4 3 40 sc2 q2n8=true := by
  unfold split4; rw [q2n8c40_eq,q2n8c3_eq]; decide +kernel
def q2n9 : List Nat := [65,130,36,768]
def q2n9c40 : List (List Nat) := [[129,258,20,576],[257,514,20,192],[513,258,20,192]]
theorem q2n9c40_eq : shortlistM 40 sc2 q2n9 = q2n9c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n9c3 : List (List Nat) := [[12,144,288,576],[12,528,288,192],[20,520,288,192]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n9_ok : split4 3 40 sc2 q2n9=true := by
  unfold split4; rw [q2n9c40_eq,q2n9c3_eq]; decide +kernel
def q2n10 : List Nat := [65,130,516,288]
def q2n10c40 : List (List Nat) := []
theorem q2n10c40_eq : shortlistM 40 sc2 q2n10 = q2n10c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n10c3 : List (List Nat) := [[12,144,96,768],[36,72,144,768]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n10_ok : split4 3 40 sc2 q2n10=true := by
  unfold split4; rw [q2n10c40_eq,q2n10c3_eq]; decide +kernel
def q2n11 : List Nat := [65,258,36,640]
def q2n11c40 : List (List Nat) := [[129,514,20,320],[257,130,20,576],[513,130,20,320]]
theorem q2n11c40_eq : shortlistM 40 sc2 q2n11 = q2n11c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n11c3 : List (List Nat) := [[12,528,160,320],[20,264,160,576],[20,520,160,320]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n11_ok : split4 3 40 sc2 q2n11=true := by
  unfold split4; rw [q2n11c40_eq,q2n11c3_eq]; decide +kernel
def q2n12 : List Nat := [65,258,516,160]
def q2n12c40 : List (List Nat) := [[513,130,20,320]]
theorem q2n12c40_eq : shortlistM 40 sc2 q2n12 = q2n12c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n12c3 : List (List Nat) := []
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n12_ok : split4 3 40 sc2 q2n12=true := by
  unfold split4; rw [q2n12c40_eq,q2n12c3_eq]; decide +kernel
def q2n13 : List Nat := [65,514,36,384]
def q2n13c40 : List (List Nat) := [[129,18,260,576],[129,258,20,576],[257,130,20,576],[513,18,260,192],[513,130,20,320],[513,258,20,192]]
theorem q2n13c40_eq : shortlistM 40 sc2 q2n13 = q2n13c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n13c3 : List (List Nat) := [[12,144,288,576],[12,528,160,320],[12,528,288,192],[20,264,160,576],[20,520,160,320],[20,520,288,192],[260,520,48,192],[260,520,144,96]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n13_ok : split4 3 40 sc2 q2n13=true := by
  unfold split4; rw [q2n13c40_eq,q2n13c3_eq]; decide +kernel
def q2n14 : List Nat := [65,514,132,288]
def q2n14c40 : List (List Nat) := []
theorem q2n14c40_eq : shortlistM 40 sc2 q2n14 = q2n14c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n14c3 : List (List Nat) := [[20,520,96,384],[68,520,48,384],[260,520,48,192],[260,520,144,96]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n14_ok : split4 3 40 sc2 q2n14=true := by
  unfold split4; rw [q2n14c40_eq,q2n14c3_eq]; decide +kernel
def q2n15 : List Nat := [65,514,260,160]
def q2n15c40 : List (List Nat) := [[129,258,68,528],[513,18,68,384],[513,258,68,144]]
theorem q2n15c40_eq : shortlistM 40 sc2 q2n15 = q2n15c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n15c3 : List (List Nat) := [[12,528,96,384]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n15_ok : split4 3 40 sc2 q2n15=true := by
  unfold split4; rw [q2n15c40_eq,q2n15c3_eq]; decide +kernel
def q2n16 : List Nat := [129,258,36,576]
def q2n16c40 : List (List Nat) := [[65,130,260,528],[65,514,260,144],[513,130,20,320],[513,130,260,80]]
theorem q2n16c40_eq : shortlistM 40 sc2 q2n16 = q2n16c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n16c3 : List (List Nat) := [[260,520,144,96]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n16_ok : split4 3 40 sc2 q2n16=true := by
  unfold split4; rw [q2n16c40_eq,q2n16c3_eq]; decide +kernel
def q2n17 : List Nat := [129,258,516,96]
def q2n17c40 : List (List Nat) := [[513,130,20,320],[513,130,260,80]]
theorem q2n17c40_eq : shortlistM 40 sc2 q2n17 = q2n17c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n17c3 : List (List Nat) := []
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n17_ok : split4 3 40 sc2 q2n17=true := by
  unfold split4; rw [q2n17c40_eq,q2n17c3_eq]; decide +kernel
def q2n18 : List Nat := [129,514,36,320]
def q2n18c40 : List (List Nat) := [[513,18,260,192],[513,258,20,192]]
theorem q2n18c40_eq : shortlistM 40 sc2 q2n18 = q2n18c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n18c3 : List (List Nat) := [[20,520,288,192],[260,520,80,160]]
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n18_ok : split4 3 40 sc2 q2n18=true := by
  unfold split4; rw [q2n18c40_eq,q2n18c3_eq]; decide +kernel
def q2n19 : List Nat := [129,514,68,288]
def q2n19c40 : List (List Nat) := []
theorem q2n19c40_eq : shortlistM 40 sc2 q2n19 = q2n19c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n19c3 : List (List Nat) := [[12,48,192,768],[12,144,96,768],[20,72,160,768],[20,520,160,320],[36,72,144,768],[36,520,144,320],[260,520,48,192],[260,520,144,96]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n19_ok : split4 3 40 sc2 q2n19=true := by
  unfold split4; rw [q2n19c40_eq,q2n19c3_eq]; decide +kernel
def q2n20 : List Nat := [129,514,260,96]
def q2n20c40 : List (List Nat) := [[513,18,132,320],[513,258,132,80]]
theorem q2n20c40_eq : shortlistM 40 sc2 q2n20 = q2n20c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n20c3 : List (List Nat) := []
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n20_ok : split4 3 40 sc2 q2n20=true := by
  unfold split4; rw [q2n20c40_eq,q2n20c3_eq]; decide +kernel
def q2n21 : List Nat := [257,130,36,576]
def q2n21c40 : List (List Nat) := [[65,258,516,144],[513,258,20,192]]
theorem q2n21c40_eq : shortlistM 40 sc2 q2n21 = q2n21c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n21c3 : List (List Nat) := [[516,264,144,96]]
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n21_ok : split4 3 40 sc2 q2n21=true := by
  unfold split4; rw [q2n21c40_eq,q2n21c3_eq]; decide +kernel
def q2n22 : List Nat := [257,130,516,96]
def q2n22c40 : List (List Nat) := [[513,258,132,80]]
theorem q2n22c40_eq : shortlistM 40 sc2 q2n22 = q2n22c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n22c3 : List (List Nat) := [[36,264,144,576],[132,264,48,576]]
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n22_ok : split4 3 40 sc2 q2n22=true := by
  unfold split4; rw [q2n22c40_eq,q2n22c3_eq]; decide +kernel
def q2n23 : List Nat := [257,514,36,192]
def q2n23c40 : List (List Nat) := []
theorem q2n23c40_eq : shortlistM 40 sc2 q2n23 = q2n23c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n23c3 : List (List Nat) := [[12,144,288,576],[12,528,160,320],[132,72,528,288]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n23_ok : split4 3 40 sc2 q2n23=true := by
  unfold split4; rw [q2n23c40_eq,q2n23c3_eq]; decide +kernel
def q2n24 : List Nat := [257,514,68,160]
def q2n24c40 : List (List Nat) := []
theorem q2n24c40_eq : shortlistM 40 sc2 q2n24 = q2n24c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n24c3 : List (List Nat) := [[12,528,288,192],[36,264,528,192],[132,264,528,96]]
theorem q2n24c3_eq : shortlistM 3 sc2 q2n24 = q2n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n24_ok : split4 3 40 sc2 q2n24=true := by
  unfold split4; rw [q2n24c40_eq,q2n24c3_eq]; decide +kernel
def q2n25 : List Nat := [257,514,132,96]
def q2n25c40 : List (List Nat) := []
theorem q2n25c40_eq : shortlistM 40 sc2 q2n25 = q2n25c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n25c3 : List (List Nat) := [[516,72,48,384],[516,264,48,192],[516,264,80,160]]
theorem q2n25c3_eq : shortlistM 3 sc2 q2n25 = q2n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n25_ok : split4 3 40 sc2 q2n25=true := by
  unfold split4; rw [q2n25c40_eq,q2n25c3_eq]; decide +kernel
def q2n26 : List Nat := [513,130,36,320]
def q2n26c40 : List (List Nat) := [[129,258,20,576],[129,258,516,80]]
theorem q2n26c40_eq : shortlistM 40 sc2 q2n26 = q2n26c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n26c3 : List (List Nat) := [[20,264,160,576],[516,264,80,160]]
theorem q2n26c3_eq : shortlistM 3 sc2 q2n26 = q2n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n26_ok : split4 3 40 sc2 q2n26=true := by
  unfold split4; rw [q2n26c40_eq,q2n26c3_eq]; decide +kernel
def q2n27 : List Nat := [513,130,68,288]
def q2n27c40 : List (List Nat) := []
theorem q2n27c40_eq : shortlistM 40 sc2 q2n27 = q2n27c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n27c3 : List (List Nat) := [[12,144,96,768],[20,72,160,768],[36,72,144,768]]
theorem q2n27c3_eq : shortlistM 3 sc2 q2n27 = q2n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n27_ok : split4 3 40 sc2 q2n27=true := by
  unfold split4; rw [q2n27c40_eq,q2n27c3_eq]; decide +kernel
def q2n28 : List Nat := [513,130,260,96]
def q2n28c40 : List (List Nat) := [[65,18,516,384],[65,258,516,144],[65,514,20,384],[129,258,20,576],[129,258,516,80]]
theorem q2n28c40_eq : shortlistM 40 sc2 q2n28 = q2n28c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n28c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[36,264,144,576],[516,72,48,384],[516,72,144,288]]
theorem q2n28c3_eq : shortlistM 3 sc2 q2n28 = q2n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n28_ok : split4 3 40 sc2 q2n28=true := by
  unfold split4; rw [q2n28c40_eq,q2n28c3_eq]; decide +kernel
def q2n29 : List Nat := [513,258,36,192]
def q2n29c40 : List (List Nat) := [[129,514,20,320],[257,130,20,576]]
theorem q2n29c40_eq : shortlistM 40 sc2 q2n29 = q2n29c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n29c3 : List (List Nat) := [[12,144,288,576],[12,528,160,320]]
theorem q2n29c3_eq : shortlistM 3 sc2 q2n29 = q2n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n29_ok : split4 3 40 sc2 q2n29=true := by
  unfold split4; rw [q2n29c40_eq,q2n29c3_eq]; decide +kernel
def q2n30 : List Nat := [513,258,68,160]
def q2n30c40 : List (List Nat) := []
theorem q2n30c40_eq : shortlistM 40 sc2 q2n30 = q2n30c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n30c3 : List (List Nat) := []
theorem q2n30c3_eq : shortlistM 3 sc2 q2n30 = q2n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n30_ok : split4 3 40 sc2 q2n30=true := by
  unfold split4; rw [q2n30c40_eq,q2n30c3_eq]; decide +kernel
def q2n31 : List Nat := [513,258,132,96]
def q2n31c40 : List (List Nat) := [[129,514,260,80],[257,130,516,80]]
theorem q2n31c40_eq : shortlistM 40 sc2 q2n31 = q2n31c40 := by
  unfold shortlistM; rw [opts40_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac40_eq]; decide +kernel
def q2n31c3 : List (List Nat) := [[516,72,48,384],[516,264,80,160]]
theorem q2n31c3_eq : shortlistM 3 sc2 q2n31 = q2n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n31_ok : split4 3 40 sc2 q2n31=true := by
  unfold split4; rw [q2n31c40_eq,q2n31c3_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 24)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24,q2n25,q2n26,q2n27,q2n28,q2n29,q2n30,q2n31] := by rw [opts24_eq]; decide +kernel
theorem q2ok : checkFirst4 3 24 40 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,q2n25_ok,q2n26_ok,q2n27_ok,q2n28_ok,q2n29_ok,q2n30_ok,q2n31_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X24X40
