import Four4444R3X5X10X40Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X10X40
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc1 : List Nat := [66,136,48,768]
def q1ac10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[65,20,288,640],[65,20,544,384],[65,36,272,640],[65,36,528,384],[65,132,272,544],[65,132,528,288],[65,260,144,544],[65,260,528,160],[65,516,144,288],[65,516,272,160],[129,20,288,576],[129,20,544,320],[129,36,272,576],[129,36,528,320],[129,68,272,544],[129,68,528,288],[129,260,80,544],[129,260,528,96],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,160,576],[257,20,544,192],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,144,544],[257,68,528,160],[257,132,80,544],[257,132,528,96],[257,516,80,160],[257,516,144,96],[513,20,96,384],[513,20,160,320],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,144,288],[513,68,272,160],[513,132,80,288],[513,132,272,96],[513,260,80,160],[513,260,144,96]]
theorem q1ac10_eq : (opts10.filter (looseApart sc1)) = q1ac10 := by decide +kernel
def q1ac3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,272,544,192],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,288,640],[20,72,544,384],[20,264,96,640],[20,264,160,576],[20,264,544,192],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,272,640],[36,72,528,384],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,72,144,544],[260,72,528,160],[260,520,80,160],[260,520,144,96],[516,72,144,288],[516,72,272,160],[516,264,80,160],[516,264,144,96]]
theorem q1ac3_eq : (opts3.filter (looseApart sc1)) = q1ac3 := by decide +kernel
private theorem q1fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q1n0 : List Nat := [65,18,260,640]
def q1n0c10 : List (List Nat) := [[33,68,528,384],[33,516,80,384],[33,516,272,192],[129,516,272,96]]
theorem q1n0c10_eq : shortlistM 10 sc1 q1n0 = q1n0c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n0c3 : List (List Nat) := [[12,528,96,384]]
theorem q1n0c3_eq : shortlistM 3 sc1 q1n0 = q1n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n0_ok : split4 10 3 sc1 q1n0=true := by
  unfold split4; rw [q1n0c3_eq,q1n0c10_eq]; decide +kernel
def q1n1 : List Nat := [65,18,516,384]
def q1n1c10 : List (List Nat) := [[33,68,272,640],[33,260,80,640],[33,260,528,192],[129,260,528,96]]
theorem q1n1c10_eq : shortlistM 10 sc1 q1n1 = q1n1c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n1c3 : List (List Nat) := [[12,272,96,640]]
theorem q1n1c3_eq : shortlistM 3 sc1 q1n1 = q1n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n1_ok : split4 10 3 sc1 q1n1=true := by
  unfold split4; rw [q1n1c3_eq,q1n1c10_eq]; decide +kernel
def q1n2 : List Nat := [65,130,260,528]
def q1n2c10 : List (List Nat) := [[33,516,80,384],[33,516,272,192]]
theorem q1n2c10_eq : shortlistM 10 sc1 q1n2 = q1n2c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n2c3 : List (List Nat) := []
theorem q1n2c3_eq : shortlistM 3 sc1 q1n2 = q1n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n2_ok : split4 10 3 sc1 q1n2=true := by
  unfold split4; rw [q1n2c3_eq,q1n2c10_eq]; decide +kernel
def q1n3 : List Nat := [65,130,516,272]
def q1n3c10 : List (List Nat) := [[33,260,80,640],[33,260,528,192]]
theorem q1n3c10_eq : shortlistM 10 sc1 q1n3 = q1n3c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n3c3 : List (List Nat) := []
theorem q1n3c3_eq : shortlistM 3 sc1 q1n3 = q1n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n3_ok : split4 10 3 sc1 q1n3=true := by
  unfold split4; rw [q1n3c3_eq,q1n3c10_eq]; decide +kernel
def q1n4 : List Nat := [65,258,20,640]
def q1n4c10 : List (List Nat) := [[33,68,528,384],[33,516,80,384],[257,68,528,160],[257,516,80,160],[513,68,272,160]]
theorem q1n4c10_eq : shortlistM 10 sc1 q1n4 = q1n4c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n4c3 : List (List Nat) := [[12,80,544,384],[12,272,160,576],[12,528,96,384],[68,520,272,160]]
theorem q1n4c3_eq : shortlistM 3 sc1 q1n4 = q1n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n4_ok : split4 10 3 sc1 q1n4=true := by
  unfold split4; rw [q1n4c3_eq,q1n4c10_eq]; decide +kernel
def q1n5 : List Nat := [65,258,132,528]
def q1n5c10 : List (List Nat) := [[33,68,272,640],[33,516,272,192],[129,36,272,576],[513,36,272,192],[513,68,272,160]]
theorem q1n5c10_eq : shortlistM 10 sc1 q1n5 = q1n5c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n5c3 : List (List Nat) := [[12,272,160,576],[36,72,272,640],[36,520,272,192],[68,520,272,160],[516,72,272,160]]
theorem q1n5c3_eq : shortlistM 3 sc1 q1n5 = q1n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n5_ok : split4 10 3 sc1 q1n5=true := by
  unfold split4; rw [q1n5c3_eq,q1n5c10_eq]; decide +kernel
def q1n6 : List Nat := [65,258,516,144]
def q1n6c10 : List (List Nat) := [[33,260,80,640],[33,260,528,192],[129,36,272,576],[129,36,528,320],[129,260,80,544],[257,36,80,640],[257,36,528,192],[513,36,272,192]]
theorem q1n6c10_eq : shortlistM 10 sc1 q1n6 = q1n6c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n6c3 : List (List Nat) := [[12,272,544,192],[36,264,80,640],[36,264,528,192],[36,520,272,192]]
theorem q1n6c3_eq : shortlistM 3 sc1 q1n6 = q1n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n6_ok : split4 10 3 sc1 q1n6=true := by
  unfold split4; rw [q1n6c3_eq,q1n6c10_eq]; decide +kernel
def q1n7 : List Nat := [65,514,20,384]
def q1n7c10 : List (List Nat) := [[33,68,272,640],[33,260,80,640],[257,68,528,160],[513,68,272,160],[513,260,80,160]]
theorem q1n7c10_eq : shortlistM 10 sc1 q1n7 = q1n7c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n7c3 : List (List Nat) := [[12,80,288,640],[12,272,96,640],[12,528,160,320],[68,264,528,160]]
theorem q1n7c3_eq : shortlistM 3 sc1 q1n7 = q1n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n7_ok : split4 10 3 sc1 q1n7=true := by
  unfold split4; rw [q1n7c3_eq,q1n7c10_eq]; decide +kernel
def q1n8 : List Nat := [65,514,132,272]
def q1n8c10 : List (List Nat) := [[33,68,528,384],[33,260,528,192],[129,36,528,320],[257,36,528,192],[257,68,528,160]]
theorem q1n8c10_eq : shortlistM 10 sc1 q1n8 = q1n8c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n8c3 : List (List Nat) := [[12,528,160,320],[36,72,528,384],[36,264,528,192],[68,264,528,160],[260,72,528,160]]
theorem q1n8c3_eq : shortlistM 3 sc1 q1n8 = q1n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n8_ok : split4 10 3 sc1 q1n8=true := by
  unfold split4; rw [q1n8c3_eq,q1n8c10_eq]; decide +kernel
def q1n9 : List Nat := [65,514,260,144]
def q1n9c10 : List (List Nat) := [[33,516,80,384],[33,516,272,192],[129,36,272,576],[129,36,528,320],[129,516,80,288],[257,36,528,192],[513,36,80,384],[513,36,272,192]]
theorem q1n9c10_eq : shortlistM 10 sc1 q1n9 = q1n9c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n9c3 : List (List Nat) := [[12,528,288,192],[36,264,528,192],[36,520,80,384],[36,520,272,192]]
theorem q1n9c3_eq : shortlistM 3 sc1 q1n9 = q1n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n9_ok : split4 10 3 sc1 q1n9=true := by
  unfold split4; rw [q1n9c3_eq,q1n9c10_eq]; decide +kernel
def q1n10 : List Nat := [129,18,260,576]
def q1n10c10 : List (List Nat) := [[33,132,528,320],[33,516,144,320],[257,36,528,192],[257,132,528,96],[257,516,144,96],[513,36,144,320]]
theorem q1n10c10_eq : shortlistM 10 sc1 q1n10 = q1n10c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n10c3 : List (List Nat) := [[36,520,144,320]]
theorem q1n10c3_eq : shortlistM 3 sc1 q1n10 = q1n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n10_ok : split4 10 3 sc1 q1n10=true := by
  unfold split4; rw [q1n10c3_eq,q1n10c10_eq]; decide +kernel
def q1n11 : List Nat := [129,18,516,320]
def q1n11c10 : List (List Nat) := [[33,132,272,576],[33,260,144,576],[257,36,144,576],[513,36,272,192],[513,132,272,96],[513,260,144,96]]
theorem q1n11c10_eq : shortlistM 10 sc1 q1n11 = q1n11c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n11c3 : List (List Nat) := [[36,264,144,576]]
theorem q1n11c3_eq : shortlistM 3 sc1 q1n11 = q1n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n11_ok : split4 10 3 sc1 q1n11=true := by
  unfold split4; rw [q1n11c3_eq,q1n11c10_eq]; decide +kernel
def q1n12 : List Nat := [129,258,20,576]
def q1n12c10 : List (List Nat) := [[33,132,528,320],[33,516,144,320],[257,132,528,96],[257,516,144,96],[513,36,144,320],[513,260,144,96]]
theorem q1n12c10_eq : shortlistM 10 sc1 q1n12 = q1n12c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n12c3 : List (List Nat) := [[12,144,544,320],[12,528,160,320],[36,520,144,320],[260,72,144,544],[260,72,528,160],[260,520,144,96]]
theorem q1n12c3_eq : shortlistM 3 sc1 q1n12 = q1n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n12_ok : split4 10 3 sc1 q1n12=true := by
  unfold split4; rw [q1n12c3_eq,q1n12c10_eq]; decide +kernel
def q1n13 : List Nat := [129,258,68,528]
def q1n13c10 : List (List Nat) := [[33,132,272,576],[33,516,272,192],[65,36,272,640],[65,132,272,544],[513,36,272,192]]
theorem q1n13c10_eq : shortlistM 10 sc1 q1n13 = q1n13c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n13c3 : List (List Nat) := [[12,272,544,192],[36,72,272,640],[36,520,272,192],[132,72,272,544]]
theorem q1n13c3_eq : shortlistM 3 sc1 q1n13 = q1n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n13_ok : split4 10 3 sc1 q1n13=true := by
  unfold split4; rw [q1n13c3_eq,q1n13c10_eq]; decide +kernel
def q1n14 : List Nat := [129,258,516,80]
def q1n14c10 : List (List Nat) := [[33,260,144,576],[33,260,528,192],[65,36,272,640],[257,36,144,576],[257,36,528,192],[513,36,144,320],[513,36,272,192],[513,260,144,96]]
theorem q1n14c10_eq : shortlistM 10 sc1 q1n14 = q1n14c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n14c3 : List (List Nat) := [[12,272,96,640],[36,72,272,640],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192],[260,520,144,96]]
theorem q1n14c3_eq : shortlistM 3 sc1 q1n14 = q1n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n14_ok : split4 10 3 sc1 q1n14=true := by
  unfold split4; rw [q1n14c3_eq,q1n14c10_eq]; decide +kernel
def q1n15 : List Nat := [129,514,20,320]
def q1n15c10 : List (List Nat) := [[33,132,272,576],[33,260,144,576],[257,36,144,576],[257,516,144,96],[513,132,272,96],[513,260,144,96]]
theorem q1n15c10_eq : shortlistM 10 sc1 q1n15 = q1n15c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n15c3 : List (List Nat) := [[12,144,288,576],[12,272,160,576],[36,264,144,576],[516,72,144,288],[516,72,272,160],[516,264,144,96]]
theorem q1n15c3_eq : shortlistM 3 sc1 q1n15 = q1n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n15_ok : split4 10 3 sc1 q1n15=true := by
  unfold split4; rw [q1n15c3_eq,q1n15c10_eq]; decide +kernel
def q1n16 : List Nat := [129,514,68,272]
def q1n16c10 : List (List Nat) := [[33,132,528,320],[33,260,528,192],[65,36,528,384],[65,132,528,288],[257,36,528,192]]
theorem q1n16c10_eq : shortlistM 10 sc1 q1n16 = q1n16c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n16c3 : List (List Nat) := [[12,528,288,192],[36,72,528,384],[36,264,528,192],[132,72,528,288]]
theorem q1n16c3_eq : shortlistM 3 sc1 q1n16 = q1n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n16_ok : split4 10 3 sc1 q1n16=true := by
  unfold split4; rw [q1n16c3_eq,q1n16c10_eq]; decide +kernel
def q1n17 : List Nat := [129,514,260,80]
def q1n17c10 : List (List Nat) := [[33,516,144,320],[33,516,272,192],[65,36,528,384],[257,36,144,576],[257,36,528,192],[257,516,144,96],[513,36,144,320],[513,36,272,192]]
theorem q1n17c10_eq : shortlistM 10 sc1 q1n17 = q1n17c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n17c3 : List (List Nat) := [[12,528,96,384],[36,72,528,384],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192],[516,264,144,96]]
theorem q1n17c3_eq : shortlistM 3 sc1 q1n17 = q1n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n17_ok : split4 10 3 sc1 q1n17=true := by
  unfold split4; rw [q1n17c3_eq,q1n17c10_eq]; decide +kernel
def q1n18 : List Nat := [257,18,68,640]
def q1n18c10 : List (List Nat) := [[33,20,576,384],[33,132,272,576],[33,516,80,384],[33,516,272,192],[65,20,544,384],[65,132,272,544],[513,20,96,384],[513,132,272,96]]
theorem q1n18c10_eq : shortlistM 10 sc1 q1n18 = q1n18c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n18c3 : List (List Nat) := [[12,80,544,384],[12,272,544,192],[12,528,96,384],[20,520,96,384],[132,520,272,96]]
theorem q1n18c3_eq : shortlistM 3 sc1 q1n18 = q1n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n18_ok : split4 10 3 sc1 q1n18=true := by
  unfold split4; rw [q1n18c3_eq,q1n18c10_eq]; decide +kernel
def q1n19 : List Nat := [257,18,132,576]
def q1n19c10 : List (List Nat) := [[33,20,320,640],[33,260,528,192],[33,516,144,320],[129,36,528,320],[513,20,160,320],[513,36,144,320]]
theorem q1n19c10_eq : shortlistM 10 sc1 q1n19 = q1n19c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n19c3 : List (List Nat) := [[12,528,160,320],[20,520,160,320],[36,520,144,320],[260,72,528,160]]
theorem q1n19c3_eq : shortlistM 3 sc1 q1n19 = q1n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n19_ok : split4 10 3 sc1 q1n19=true := by
  unfold split4; rw [q1n19c3_eq,q1n19c10_eq]; decide +kernel
def q1n20 : List Nat := [257,18,516,192]
def q1n20c10 : List (List Nat) := [[33,68,272,640],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[65,132,272,544],[65,260,144,544],[129,68,272,544],[129,260,80,544],[129,260,528,96],[513,132,272,96],[513,260,144,96]]
theorem q1n20c10_eq : shortlistM 10 sc1 q1n20 = q1n20c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n20c3 : List (List Nat) := [[12,144,544,320],[12,272,96,640],[132,72,272,544],[260,72,144,544]]
theorem q1n20c3_eq : shortlistM 3 sc1 q1n20 = q1n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n20_ok : split4 10 3 sc1 q1n20=true := by
  unfold split4; rw [q1n20c3_eq,q1n20c10_eq]; decide +kernel
def q1n21 : List Nat := [257,130,20,576]
def q1n21c10 : List (List Nat) := [[33,132,528,320],[33,260,80,640],[33,516,144,320],[513,260,80,160]]
theorem q1n21c10_eq : shortlistM 10 sc1 q1n21 = q1n21c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n21c3 : List (List Nat) := [[12,144,544,320],[12,528,160,320],[260,72,144,544],[260,72,528,160],[260,520,80,160]]
theorem q1n21c3_eq : shortlistM 3 sc1 q1n21 = q1n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n21_ok : split4 10 3 sc1 q1n21=true := by
  unfold split4; rw [q1n21c3_eq,q1n21c10_eq]; decide +kernel
def q1n22 : List Nat := [257,130,68,528]
def q1n22c10 : List (List Nat) := [[33,20,576,384],[33,132,272,576],[33,260,80,640],[33,516,80,384],[33,516,272,192],[65,20,544,384],[65,132,272,544]]
theorem q1n22c10_eq : shortlistM 10 sc1 q1n22 = q1n22c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n22c3 : List (List Nat) := [[12,80,544,384],[12,272,544,192],[20,72,544,384],[20,264,544,192],[132,72,272,544],[132,264,80,544]]
theorem q1n22c3_eq : shortlistM 3 sc1 q1n22 = q1n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n22_ok : split4 10 3 sc1 q1n22=true := by
  unfold split4; rw [q1n22c3_eq,q1n22c10_eq]; decide +kernel
def q1n23 : List Nat := [257,130,516,80]
def q1n23c10 : List (List Nat) := [[33,20,320,640],[33,260,144,576],[33,260,528,192]]
theorem q1n23c10_eq : shortlistM 10 sc1 q1n23 = q1n23c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n23c3 : List (List Nat) := []
theorem q1n23c3_eq : shortlistM 3 sc1 q1n23 = q1n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n23_ok : split4 10 3 sc1 q1n23=true := by
  unfold split4; rw [q1n23c3_eq,q1n23c10_eq]; decide +kernel
def q1n24 : List Nat := [257,514,20,192]
def q1n24c10 : List (List Nat) := [[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,516,80,384],[33,516,144,320],[513,68,144,288],[513,68,272,160],[513,132,80,288],[513,132,272,96],[513,260,80,160],[513,260,144,96]]
theorem q1n24c10_eq : shortlistM 10 sc1 q1n24 = q1n24c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n24c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[132,72,272,544],[132,72,528,288],[260,72,144,544],[260,72,528,160],[516,72,144,288],[516,72,272,160]]
theorem q1n24c3_eq : shortlistM 3 sc1 q1n24 = q1n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n24_ok : split4 10 3 sc1 q1n24=true := by
  unfold split4; rw [q1n24c3_eq,q1n24c10_eq]; decide +kernel
def q1n25 : List Nat := [257,514,68,144]
def q1n25c10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,528,192],[33,516,80,384],[33,516,272,192],[513,20,288,192],[513,36,80,384],[513,36,272,192],[513,132,80,288]]
theorem q1n25c10_eq : shortlistM 10 sc1 q1n25 = q1n25c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n25c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,272,192],[132,264,80,544],[132,520,80,288]]
theorem q1n25c3_eq : shortlistM 3 sc1 q1n25 = q1n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n25_ok : split4 10 3 sc1 q1n25=true := by
  unfold split4; rw [q1n25c3_eq,q1n25c10_eq]; decide +kernel
def q1n26 : List Nat := [257,514,132,80]
def q1n26c10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,260,144,576],[33,260,528,192],[33,516,144,320],[33,516,272,192],[513,36,144,320],[513,36,272,192]]
theorem q1n26c10_eq : shortlistM 10 sc1 q1n26 = q1n26c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n26c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192]]
theorem q1n26c3_eq : shortlistM 3 sc1 q1n26 = q1n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n26_ok : split4 10 3 sc1 q1n26=true := by
  unfold split4; rw [q1n26c3_eq,q1n26c10_eq]; decide +kernel
def q1n27 : List Nat := [513,18,68,384]
def q1n27c10 : List (List Nat) := [[33,20,320,640],[33,132,528,320],[33,260,80,640],[33,260,528,192],[65,20,288,640],[65,132,528,288],[257,20,96,640],[257,132,528,96]]
theorem q1n27c10_eq : shortlistM 10 sc1 q1n27 = q1n27c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n27c3 : List (List Nat) := [[12,80,288,640],[12,272,96,640],[12,528,288,192],[20,264,96,640],[132,264,528,96]]
theorem q1n27c3_eq : shortlistM 3 sc1 q1n27 = q1n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n27_ok : split4 10 3 sc1 q1n27=true := by
  unfold split4; rw [q1n27c3_eq,q1n27c10_eq]; decide +kernel
def q1n28 : List Nat := [513,18,132,320]
def q1n28c10 : List (List Nat) := [[33,20,576,384],[33,260,144,576],[33,516,272,192],[129,36,272,576],[257,20,160,576],[257,36,144,576]]
theorem q1n28c10_eq : shortlistM 10 sc1 q1n28 = q1n28c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n28c3 : List (List Nat) := [[12,272,160,576],[20,264,160,576],[36,264,144,576],[516,72,272,160]]
theorem q1n28c3_eq : shortlistM 3 sc1 q1n28 = q1n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n28_ok : split4 10 3 sc1 q1n28=true := by
  unfold split4; rw [q1n28c3_eq,q1n28c10_eq]; decide +kernel
def q1n29 : List Nat := [513,18,260,192]
def q1n29c10 : List (List Nat) := [[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,516,80,384],[33,516,144,320],[65,132,528,288],[65,516,144,288],[129,68,528,288],[129,516,80,288],[129,516,272,96],[257,132,528,96],[257,516,144,96]]
theorem q1n29c10_eq : shortlistM 10 sc1 q1n29 = q1n29c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n29c3 : List (List Nat) := [[12,144,288,576],[12,528,96,384],[132,72,528,288],[516,72,144,288]]
theorem q1n29c3_eq : shortlistM 3 sc1 q1n29 = q1n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n29_ok : split4 10 3 sc1 q1n29=true := by
  unfold split4; rw [q1n29c3_eq,q1n29c10_eq]; decide +kernel
def q1n30 : List Nat := [513,130,20,320]
def q1n30c10 : List (List Nat) := [[33,132,272,576],[33,260,144,576],[33,516,80,384],[257,516,80,160]]
theorem q1n30c10_eq : shortlistM 10 sc1 q1n30 = q1n30c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n30c3 : List (List Nat) := [[12,144,288,576],[12,272,160,576],[516,72,144,288],[516,72,272,160],[516,264,80,160]]
theorem q1n30c3_eq : shortlistM 3 sc1 q1n30 = q1n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n30_ok : split4 10 3 sc1 q1n30=true := by
  unfold split4; rw [q1n30c3_eq,q1n30c10_eq]; decide +kernel
def q1n31 : List Nat := [513,130,68,272]
def q1n31c10 : List (List Nat) := [[33,20,320,640],[33,132,528,320],[33,260,80,640],[33,260,528,192],[33,516,80,384],[65,20,288,640],[65,132,528,288]]
theorem q1n31c10_eq : shortlistM 10 sc1 q1n31 = q1n31c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n31c3 : List (List Nat) := [[12,80,288,640],[12,528,288,192],[20,72,288,640],[20,520,288,192],[132,72,528,288],[132,520,80,288]]
theorem q1n31c3_eq : shortlistM 3 sc1 q1n31 = q1n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n31_ok : split4 10 3 sc1 q1n31=true := by
  unfold split4; rw [q1n31c3_eq,q1n31c10_eq]; decide +kernel
def q1n32 : List Nat := [513,130,260,80]
def q1n32c10 : List (List Nat) := [[33,20,576,384],[33,516,144,320],[33,516,272,192]]
theorem q1n32c10_eq : shortlistM 10 sc1 q1n32 = q1n32c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n32c3 : List (List Nat) := []
theorem q1n32c3_eq : shortlistM 3 sc1 q1n32 = q1n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n32_ok : split4 10 3 sc1 q1n32=true := by
  unfold split4; rw [q1n32c3_eq,q1n32c10_eq]; decide +kernel
def q1n33 : List Nat := [513,258,20,192]
def q1n33c10 : List (List Nat) := [[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,516,80,384],[33,516,144,320],[257,68,144,544],[257,68,528,160],[257,132,80,544],[257,132,528,96],[257,516,80,160],[257,516,144,96]]
theorem q1n33c10_eq : shortlistM 10 sc1 q1n33 = q1n33c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n33c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[132,72,272,544],[132,72,528,288],[260,72,144,544],[260,72,528,160],[516,72,144,288],[516,72,272,160]]
theorem q1n33c3_eq : shortlistM 3 sc1 q1n33 = q1n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n33_ok : split4 10 3 sc1 q1n33=true := by
  unfold split4; rw [q1n33c3_eq,q1n33c10_eq]; decide +kernel
def q1n34 : List Nat := [513,258,68,144]
def q1n34c10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,528,192],[33,516,80,384],[33,516,272,192],[257,20,544,192],[257,36,80,640],[257,36,528,192],[257,132,80,544]]
theorem q1n34c10_eq : shortlistM 10 sc1 q1n34 = q1n34c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n34c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,272,192],[132,264,80,544],[132,520,80,288]]
theorem q1n34c3_eq : shortlistM 3 sc1 q1n34 = q1n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n34_ok : split4 10 3 sc1 q1n34=true := by
  unfold split4; rw [q1n34c3_eq,q1n34c10_eq]; decide +kernel
def q1n35 : List Nat := [513,258,132,80]
def q1n35c10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,260,144,576],[33,260,528,192],[33,516,144,320],[33,516,272,192],[257,36,144,576],[257,36,528,192]]
theorem q1n35c10_eq : shortlistM 10 sc1 q1n35 = q1n35c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac10_eq]; decide +kernel
def q1n35c3 : List (List Nat) := [[36,72,272,640],[36,72,528,384],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192]]
theorem q1n35c3_eq : shortlistM 3 sc1 q1n35 = q1n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q1fuse, q1ac3_eq]; decide +kernel
theorem q1n35_ok : split4 10 3 sc1 q1n35=true := by
  unfold split4; rw [q1n35c3_eq,q1n35c10_eq]; decide +kernel
theorem q1neighbors : (okMatch 4 (domain 40)).filter (looseApart sc1) = [q1n0,q1n1,q1n2,q1n3,q1n4,q1n5,q1n6,q1n7,q1n8,q1n9,q1n10,q1n11,q1n12,q1n13,q1n14,q1n15,q1n16,q1n17,q1n18,q1n19,q1n20,q1n21,q1n22,q1n23,q1n24,q1n25,q1n26,q1n27,q1n28,q1n29,q1n30,q1n31,q1n32,q1n33,q1n34,q1n35] := by rw [opts40_eq]; decide +kernel
theorem q1ok : checkFirst4 10 40 3 sc1=true := by
  unfold checkFirst4; rw [q1neighbors]; simp only [List.all_cons,List.all_nil,q1n0_ok,q1n1_ok,q1n2_ok,q1n3_ok,q1n4_ok,q1n5_ok,q1n6_ok,q1n7_ok,q1n8_ok,q1n9_ok,q1n10_ok,q1n11_ok,q1n12_ok,q1n13_ok,q1n14_ok,q1n15_ok,q1n16_ok,q1n17_ok,q1n18_ok,q1n19_ok,q1n20_ok,q1n21_ok,q1n22_ok,q1n23_ok,q1n24_ok,q1n25_ok,q1n26_ok,q1n27_ok,q1n28_ok,q1n29_ok,q1n30_ok,q1n31_ok,q1n32_ok,q1n33_ok,q1n34_ok,q1n35_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X10X40
