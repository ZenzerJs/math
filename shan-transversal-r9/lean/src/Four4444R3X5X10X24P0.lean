import Four4444R3X5X10X24Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X10X24
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc0 : List Nat := [18,72,160,768]
def q0ac10 : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[65,20,288,640],[65,20,544,384],[65,36,272,640],[65,36,528,384],[65,132,272,544],[65,132,528,288],[65,260,48,640],[65,260,144,544],[65,516,48,384],[65,516,144,288],[129,20,288,576],[129,20,544,320],[129,36,272,576],[129,36,528,320],[129,68,272,544],[129,68,528,288],[129,260,48,576],[129,260,80,544],[129,260,528,96],[129,516,48,320],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,544,192],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,48,640],[257,68,144,544],[257,132,48,576],[257,132,80,544],[257,132,528,96],[257,516,48,192],[257,516,144,96],[513,20,96,384],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,48,384],[513,68,144,288],[513,132,48,320],[513,132,80,288],[513,132,272,96],[513,260,48,192],[513,260,144,96]]
theorem q0ac10_eq : (opts10.filter (looseApart sc0)) = q0ac10 := by decide +kernel
def q0ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,544,192],[12,528,96,384],[12,528,288,192],[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,544,192],[20,520,96,384],[20,520,288,192],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[132,264,48,576],[132,264,80,544],[132,264,528,96],[132,520,48,320],[132,520,80,288],[132,520,272,96],[260,136,48,576],[260,136,80,544],[260,136,528,96],[260,520,48,192],[260,520,144,96],[516,136,48,320],[516,136,80,288],[516,136,272,96],[516,264,48,192],[516,264,144,96]]
theorem q0ac3_eq : (opts3.filter (looseApart sc0)) = q0ac3 := by decide +kernel
private theorem q0fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q0n0 : List Nat := [33,66,260,640]
def q0n0c10 : List (List Nat) := [[65,20,544,384],[129,20,544,320],[257,20,544,192],[257,68,144,544],[513,20,96,384]]
theorem q0n0c10_eq : shortlistM 10 sc0 q0n0 = q0n0c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n0c3 : List (List Nat) := [[12,80,544,384],[12,144,544,320],[12,528,96,384],[20,136,544,320],[20,264,544,192],[20,520,96,384],[68,264,144,544]]
theorem q0n0c3_eq : shortlistM 3 sc0 q0n0 = q0n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n0_ok : split4 10 3 sc0 q0n0=true := by
  unfold split4; rw [q0n0c3_eq,q0n0c10_eq]; decide +kernel
def q0n1 : List Nat := [33,66,516,384]
def q0n1c10 : List (List Nat) := [[65,20,288,640],[129,20,288,576],[257,20,96,640],[513,20,288,192],[513,68,144,288]]
theorem q0n1c10_eq : shortlistM 10 sc0 q0n1 = q0n1c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n1c3 : List (List Nat) := [[12,80,288,640],[12,144,288,576],[12,272,96,640],[20,136,288,576],[20,264,96,640],[20,520,288,192],[68,520,144,288]]
theorem q0n1c3_eq : shortlistM 3 sc0 q0n1 = q0n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n1_ok : split4 10 3 sc0 q0n1=true := by
  unfold split4; rw [q0n1c3_eq,q0n1c10_eq]; decide +kernel
def q0n2 : List Nat := [33,130,260,576]
def q0n2c10 : List (List Nat) := [[65,20,288,640],[65,20,544,384],[65,132,528,288],[65,516,48,384],[65,516,144,288],[129,20,544,320],[129,516,48,320],[129,516,80,288],[257,20,544,192],[257,132,80,544],[257,516,48,192],[513,20,288,192],[513,132,48,320],[513,132,80,288]]
theorem q0n2c10_eq : shortlistM 10 sc0 q0n2 = q0n2c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n2c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,80,544,384],[12,144,544,320],[12,528,288,192],[20,136,544,320],[20,520,288,192],[132,520,48,320],[132,520,80,288],[516,136,48,320],[516,136,80,288]]
theorem q0n2c3_eq : shortlistM 3 sc0 q0n2 = q0n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n2_ok : split4 10 3 sc0 q0n2=true := by
  unfold split4; rw [q0n2c3_eq,q0n2c10_eq]; decide +kernel
def q0n3 : List Nat := [33,130,516,320]
def q0n3c10 : List (List Nat) := [[65,20,288,640],[65,20,544,384],[65,132,272,544],[65,260,48,640],[65,260,144,544],[129,20,288,576],[129,260,48,576],[129,260,80,544],[257,20,544,192],[257,132,48,576],[257,132,80,544],[513,20,288,192],[513,132,80,288],[513,260,48,192]]
theorem q0n3c10_eq : shortlistM 10 sc0 q0n3 = q0n3c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n3c3 : List (List Nat) := [[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,272,544,192],[20,136,288,576],[20,264,544,192],[132,264,48,576],[132,264,80,544],[260,136,48,576],[260,136,80,544]]
theorem q0n3c3_eq : shortlistM 3 sc0 q0n3 = q0n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n3_ok : split4 10 3 sc0 q0n3=true := by
  unfold split4; rw [q0n3c3_eq,q0n3c10_eq]; decide +kernel
def q0n4 : List Nat := [33,258,68,640]
def q0n4c10 : List (List Nat) := [[65,20,544,384],[65,36,528,384],[257,20,544,192],[257,36,528,192],[257,132,80,544],[257,132,528,96],[513,20,96,384],[513,36,80,384]]
theorem q0n4c10_eq : shortlistM 10 sc0 q0n4 = q0n4c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n4c3 : List (List Nat) := [[12,80,544,384],[12,528,96,384],[20,136,544,320],[20,264,544,192],[20,520,96,384],[36,136,528,320],[36,264,528,192],[36,520,80,384],[132,264,80,544],[132,264,528,96],[260,136,80,544],[260,136,528,96]]
theorem q0n4c3_eq : shortlistM 3 sc0 q0n4 = q0n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n4_ok : split4 10 3 sc0 q0n4=true := by
  unfold split4; rw [q0n4c3_eq,q0n4c10_eq]; decide +kernel
def q0n5 : List Nat := [33,258,132,576]
def q0n5c10 : List (List Nat) := [[129,20,544,320],[129,36,528,320],[257,20,544,192],[257,36,528,192],[513,20,288,192],[513,36,144,320]]
theorem q0n5c10_eq : shortlistM 10 sc0 q0n5 = q0n5c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n5c3 : List (List Nat) := [[12,48,320,640],[12,144,544,320],[12,528,288,192],[20,136,544,320],[20,520,288,192],[36,136,528,320],[36,520,144,320]]
theorem q0n5c3_eq : shortlistM 3 sc0 q0n5 = q0n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n5_ok : split4 10 3 sc0 q0n5=true := by
  unfold split4; rw [q0n5c3_eq,q0n5c10_eq]; decide +kernel
def q0n6 : List Nat := [33,258,516,192]
def q0n6c10 : List (List Nat) := [[65,132,272,544],[65,132,528,288],[65,260,144,544],[129,260,80,544],[129,260,528,96],[257,132,80,544],[257,132,528,96],[513,132,80,288],[513,132,272,96],[513,260,144,96]]
theorem q0n6c10_eq : shortlistM 10 sc0 q0n6 = q0n6c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n6c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,272,96,640],[12,528,96,384],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,136,80,544],[260,136,528,96],[260,520,144,96]]
theorem q0n6c3_eq : shortlistM 3 sc0 q0n6 = q0n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n6_ok : split4 10 3 sc0 q0n6=true := by
  unfold split4; rw [q0n6c3_eq,q0n6c10_eq]; decide +kernel
def q0n7 : List Nat := [33,514,68,384]
def q0n7c10 : List (List Nat) := [[65,20,288,640],[65,36,272,640],[257,20,96,640],[257,36,80,640],[513,20,288,192],[513,36,272,192],[513,132,80,288],[513,132,272,96]]
theorem q0n7c10_eq : shortlistM 10 sc0 q0n7 = q0n7c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n7c3 : List (List Nat) := [[12,80,288,640],[12,272,96,640],[20,136,288,576],[20,264,96,640],[20,520,288,192],[36,136,272,576],[36,264,80,640],[36,520,272,192],[132,520,80,288],[132,520,272,96],[516,136,80,288],[516,136,272,96]]
theorem q0n7c3_eq : shortlistM 3 sc0 q0n7 = q0n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n7_ok : split4 10 3 sc0 q0n7=true := by
  unfold split4; rw [q0n7c3_eq,q0n7c10_eq]; decide +kernel
def q0n8 : List Nat := [33,514,132,320]
def q0n8c10 : List (List Nat) := [[129,20,288,576],[129,36,272,576],[257,20,544,192],[257,36,144,576],[513,20,288,192],[513,36,272,192]]
theorem q0n8c10_eq : shortlistM 10 sc0 q0n8 = q0n8c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n8c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[12,272,544,192],[20,136,288,576],[20,264,544,192],[36,136,272,576],[36,264,144,576]]
theorem q0n8c3_eq : shortlistM 3 sc0 q0n8 = q0n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n8_ok : split4 10 3 sc0 q0n8=true := by
  unfold split4; rw [q0n8c3_eq,q0n8c10_eq]; decide +kernel
def q0n9 : List Nat := [33,514,260,192]
def q0n9c10 : List (List Nat) := [[65,132,272,544],[65,132,528,288],[65,516,144,288],[129,516,80,288],[129,516,272,96],[257,132,80,544],[257,132,528,96],[257,516,144,96],[513,132,80,288],[513,132,272,96]]
theorem q0n9c10_eq : shortlistM 10 sc0 q0n9 = q0n9c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n9c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,272,96,640],[12,528,96,384],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[516,136,80,288],[516,136,272,96],[516,264,144,96]]
theorem q0n9c3_eq : shortlistM 3 sc0 q0n9 = q0n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n9_ok : split4 10 3 sc0 q0n9=true := by
  unfold split4; rw [q0n9c3_eq,q0n9c10_eq]; decide +kernel
def q0n10 : List Nat := [65,130,260,544]
def q0n10c10 : List (List Nat) := [[129,516,48,320],[129,516,80,288],[257,516,48,192]]
theorem q0n10c10_eq : shortlistM 10 sc0 q0n10 = q0n10c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n10c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,528,288,192],[516,136,48,320],[516,136,80,288],[516,264,48,192]]
theorem q0n10c3_eq : shortlistM 3 sc0 q0n10 = q0n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n10_ok : split4 10 3 sc0 q0n10=true := by
  unfold split4; rw [q0n10c3_eq,q0n10c10_eq]; decide +kernel
def q0n11 : List Nat := [65,130,516,288]
def q0n11c10 : List (List Nat) := [[129,260,48,576],[129,260,80,544],[513,260,48,192]]
theorem q0n11c10_eq : shortlistM 10 sc0 q0n11 = q0n11c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n11c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,272,544,192],[260,136,48,576],[260,136,80,544],[260,520,48,192]]
theorem q0n11c3_eq : shortlistM 3 sc0 q0n11 = q0n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n11_ok : split4 10 3 sc0 q0n11=true := by
  unfold split4; rw [q0n11c3_eq,q0n11c10_eq]; decide +kernel
def q0n12 : List Nat := [65,258,36,640]
def q0n12c10 : List (List Nat) := [[129,260,80,544],[129,260,528,96]]
theorem q0n12c10_eq : shortlistM 10 sc0 q0n12 = q0n12c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n12c3 : List (List Nat) := [[12,80,544,384],[12,528,96,384],[260,136,80,544],[260,136,528,96]]
theorem q0n12c3_eq : shortlistM 3 sc0 q0n12 = q0n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n12_ok : split4 10 3 sc0 q0n12=true := by
  unfold split4; rw [q0n12c3_eq,q0n12c10_eq]; decide +kernel
def q0n13 : List Nat := [65,258,132,544]
def q0n13c10 : List (List Nat) := [[33,260,528,192],[129,36,528,320],[257,36,528,192],[513,260,48,192]]
theorem q0n13c10_eq : shortlistM 10 sc0 q0n13 = q0n13c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n13c3 : List (List Nat) := [[12,48,320,640],[12,528,288,192],[36,136,528,320],[36,264,528,192],[260,520,48,192]]
theorem q0n13c3_eq : shortlistM 3 sc0 q0n13 = q0n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n13_ok : split4 10 3 sc0 q0n13=true := by
  unfold split4; rw [q0n13c3_eq,q0n13c10_eq]; decide +kernel
def q0n14 : List Nat := [65,514,36,384]
def q0n14c10 : List (List Nat) := [[129,516,80,288],[129,516,272,96]]
theorem q0n14c10_eq : shortlistM 10 sc0 q0n14 = q0n14c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n14c3 : List (List Nat) := [[12,80,288,640],[12,272,96,640],[516,136,80,288],[516,136,272,96]]
theorem q0n14c3_eq : shortlistM 3 sc0 q0n14 = q0n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n14_ok : split4 10 3 sc0 q0n14=true := by
  unfold split4; rw [q0n14c3_eq,q0n14c10_eq]; decide +kernel
def q0n15 : List Nat := [65,514,132,288]
def q0n15c10 : List (List Nat) := [[33,516,272,192],[129,36,272,576],[257,516,48,192],[513,36,272,192]]
theorem q0n15c10_eq : shortlistM 10 sc0 q0n15 = q0n15c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n15c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192],[36,136,272,576],[36,520,272,192],[516,264,48,192]]
theorem q0n15c3_eq : shortlistM 3 sc0 q0n15 = q0n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n15_ok : split4 10 3 sc0 q0n15=true := by
  unfold split4; rw [q0n15c3_eq,q0n15c10_eq]; decide +kernel
def q0n16 : List Nat := [129,66,260,544]
def q0n16c10 : List (List Nat) := []
theorem q0n16c10_eq : shortlistM 10 sc0 q0n16 = q0n16c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n16c3 : List (List Nat) := [[12,48,320,640],[12,528,288,192]]
theorem q0n16c3_eq : shortlistM 3 sc0 q0n16 = q0n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n16_ok : split4 10 3 sc0 q0n16=true := by
  unfold split4; rw [q0n16c3_eq,q0n16c10_eq]; decide +kernel
def q0n17 : List Nat := [129,66,516,288]
def q0n17c10 : List (List Nat) := []
theorem q0n17c10_eq : shortlistM 10 sc0 q0n17 = q0n17c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n17c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192]]
theorem q0n17c3_eq : shortlistM 3 sc0 q0n17 = q0n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n17_ok : split4 10 3 sc0 q0n17=true := by
  unfold split4; rw [q0n17c3_eq,q0n17c10_eq]; decide +kernel
def q0n18 : List Nat := [129,258,36,576]
def q0n18c10 : List (List Nat) := [[33,132,528,320],[65,132,528,288],[257,132,528,96],[513,132,48,320]]
theorem q0n18c10_eq : shortlistM 10 sc0 q0n18 = q0n18c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n18c3 : List (List Nat) := [[12,48,320,640],[12,144,544,320],[12,528,96,384],[132,520,48,320]]
theorem q0n18c3_eq : shortlistM 3 sc0 q0n18 = q0n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n18_ok : split4 10 3 sc0 q0n18=true := by
  unfold split4; rw [q0n18c3_eq,q0n18c10_eq]; decide +kernel
def q0n19 : List Nat := [129,258,68,544]
def q0n19c10 : List (List Nat) := [[33,132,528,320],[33,260,528,192],[65,132,528,288],[65,260,48,640],[257,36,528,192],[257,132,528,96],[513,132,48,320],[513,260,48,192]]
theorem q0n19c10_eq : shortlistM 10 sc0 q0n19 = q0n19c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n19c3 : List (List Nat) := [[12,48,320,640],[12,528,288,192],[36,136,528,320],[36,264,528,192],[132,264,528,96],[132,520,48,320],[260,136,528,96],[260,520,48,192]]
theorem q0n19c3_eq : shortlistM 3 sc0 q0n19 = q0n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n19_ok : split4 10 3 sc0 q0n19=true := by
  unfold split4; rw [q0n19c3_eq,q0n19c10_eq]; decide +kernel
def q0n20 : List Nat := [129,258,516,96]
def q0n20c10 : List (List Nat) := [[33,260,528,192],[65,36,272,640],[65,36,528,384],[65,260,48,640],[257,36,528,192],[513,36,272,192],[513,260,48,192]]
theorem q0n20c10_eq : shortlistM 10 sc0 q0n20 = q0n20c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n20c3 : List (List Nat) := [[12,272,544,192],[12,528,288,192],[36,264,528,192],[36,520,272,192],[260,520,48,192]]
theorem q0n20c3_eq : shortlistM 3 sc0 q0n20 = q0n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n20_ok : split4 10 3 sc0 q0n20=true := by
  unfold split4; rw [q0n20c3_eq,q0n20c10_eq]; decide +kernel
def q0n21 : List Nat := [129,514,36,320]
def q0n21c10 : List (List Nat) := [[33,132,272,576],[65,132,272,544],[257,132,48,576],[513,132,272,96]]
theorem q0n21c10_eq : shortlistM 10 sc0 q0n21 = q0n21c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n21c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[12,272,96,640],[132,264,48,576]]
theorem q0n21c3_eq : shortlistM 3 sc0 q0n21 = q0n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n21_ok : split4 10 3 sc0 q0n21=true := by
  unfold split4; rw [q0n21c3_eq,q0n21c10_eq]; decide +kernel
def q0n22 : List Nat := [129,514,68,288]
def q0n22c10 : List (List Nat) := [[33,132,272,576],[33,516,272,192],[65,132,272,544],[65,516,48,384],[257,132,48,576],[257,516,48,192],[513,36,272,192],[513,132,272,96]]
theorem q0n22c10_eq : shortlistM 10 sc0 q0n22 = q0n22c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n22c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192],[36,136,272,576],[36,520,272,192],[132,264,48,576],[132,520,272,96],[516,136,272,96],[516,264,48,192]]
theorem q0n22c3_eq : shortlistM 3 sc0 q0n22 = q0n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n22_ok : split4 10 3 sc0 q0n22=true := by
  unfold split4; rw [q0n22c3_eq,q0n22c10_eq]; decide +kernel
def q0n23 : List Nat := [129,514,260,96]
def q0n23c10 : List (List Nat) := [[33,516,272,192],[65,36,272,640],[65,36,528,384],[65,516,48,384],[257,36,528,192],[257,516,48,192],[513,36,272,192]]
theorem q0n23c10_eq : shortlistM 10 sc0 q0n23 = q0n23c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n23c3 : List (List Nat) := [[12,272,544,192],[12,528,288,192],[36,264,528,192],[36,520,272,192],[516,264,48,192]]
theorem q0n23c3_eq : shortlistM 3 sc0 q0n23 = q0n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n23_ok : split4 10 3 sc0 q0n23=true := by
  unfold split4; rw [q0n23c3_eq,q0n23c10_eq]; decide +kernel
def q0n24 : List Nat := [257,66,36,640]
def q0n24c10 : List (List Nat) := [[33,20,576,384],[33,68,528,384],[65,20,544,384],[129,20,544,320],[513,20,96,384]]
theorem q0n24c10_eq : shortlistM 10 sc0 q0n24 = q0n24c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n24c3 : List (List Nat) := [[12,80,544,384],[12,144,544,320],[12,528,96,384],[20,136,544,320],[20,520,96,384],[68,264,144,544]]
theorem q0n24c3_eq : shortlistM 3 sc0 q0n24 = q0n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n24_ok : split4 10 3 sc0 q0n24=true := by
  unfold split4; rw [q0n24c3_eq,q0n24c10_eq]; decide +kernel
def q0n25 : List Nat := [257,66,132,544]
def q0n25c10 : List (List Nat) := [[33,20,320,640],[129,20,288,576],[129,68,528,288],[513,20,288,192]]
theorem q0n25c10_eq : shortlistM 10 sc0 q0n25 = q0n25c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n25c3 : List (List Nat) := [[12,48,320,640],[12,528,288,192],[20,136,288,576],[20,520,288,192],[68,136,528,288],[68,264,48,640]]
theorem q0n25c3_eq : shortlistM 3 sc0 q0n25 = q0n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n25_ok : split4 10 3 sc0 q0n25=true := by
  unfold split4; rw [q0n25c3_eq,q0n25c10_eq]; decide +kernel
def q0n26 : List Nat := [257,130,36,576]
def q0n26c10 : List (List Nat) := [[33,20,320,640],[33,132,528,320],[33,516,80,384],[33,516,144,320],[65,20,288,640],[65,20,544,384],[65,132,528,288],[65,516,48,384],[65,516,144,288],[129,20,544,320],[129,516,48,320],[129,516,80,288],[513,132,48,320],[513,132,80,288]]
theorem q0n26c10_eq : shortlistM 10 sc0 q0n26 = q0n26c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n26c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,80,544,384],[12,144,544,320],[20,136,544,320],[132,520,48,320],[132,520,80,288],[516,136,48,320],[516,136,80,288]]
theorem q0n26c3_eq : shortlistM 3 sc0 q0n26 = q0n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n26_ok : split4 10 3 sc0 q0n26=true := by
  unfold split4; rw [q0n26c3_eq,q0n26c10_eq]; decide +kernel
def q0n27 : List Nat := [257,130,68,544]
def q0n27c10 : List (List Nat) := [[33,20,320,640],[33,132,528,320],[33,260,80,640],[33,260,528,192],[65,20,288,640],[65,132,528,288],[65,260,48,640],[513,20,288,192],[513,132,48,320],[513,132,80,288],[513,260,48,192]]
theorem q0n27c10_eq : shortlistM 10 sc0 q0n27 = q0n27c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n27c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,528,288,192],[20,136,288,576],[20,520,288,192],[132,264,48,576],[132,520,48,320],[132,520,80,288],[260,136,48,576],[260,520,48,192],[516,136,48,320],[516,136,80,288],[516,264,48,192]]
theorem q0n27c3_eq : shortlistM 3 sc0 q0n27 = q0n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n27_ok : split4 10 3 sc0 q0n27=true := by
  unfold split4; rw [q0n27c3_eq,q0n27c10_eq]; decide +kernel
def q0n28 : List Nat := [257,130,516,96]
def q0n28c10 : List (List Nat) := [[33,20,576,384],[33,260,80,640],[33,260,528,192],[65,20,288,640],[65,20,544,384],[65,260,48,640],[129,20,288,576],[129,260,48,576],[129,260,80,544],[513,20,288,192],[513,260,48,192]]
theorem q0n28c10_eq : shortlistM 10 sc0 q0n28 = q0n28c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n28c3 : List (List Nat) := [[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[260,520,48,192]]
theorem q0n28c3_eq : shortlistM 3 sc0 q0n28 = q0n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n28_ok : split4 10 3 sc0 q0n28=true := by
  unfold split4; rw [q0n28c3_eq,q0n28c10_eq]; decide +kernel
def q0n29 : List Nat := [257,514,36,192]
def q0n29c10 : List (List Nat) := [[33,132,272,576],[33,516,80,384],[65,132,272,544],[65,132,528,288],[65,516,144,288],[129,516,80,288],[129,516,272,96],[513,132,80,288],[513,132,272,96]]
theorem q0n29c10_eq : shortlistM 10 sc0 q0n29 = q0n29c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n29c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,272,96,640],[12,528,96,384],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[516,136,80,288],[516,136,272,96],[516,264,144,96]]
theorem q0n29c3_eq : shortlistM 3 sc0 q0n29 = q0n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n29_ok : split4 10 3 sc0 q0n29=true := by
  unfold split4; rw [q0n29c3_eq,q0n29c10_eq]; decide +kernel
def q0n30 : List Nat := [257,514,132,96]
def q0n30c10 : List (List Nat) := [[33,20,576,384],[33,516,272,192],[129,20,288,576],[129,36,272,576],[513,20,288,192],[513,36,272,192]]
theorem q0n30c10_eq : shortlistM 10 sc0 q0n30 = q0n30c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n30c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[36,264,528,192],[36,520,272,192],[516,264,48,192]]
theorem q0n30c3_eq : shortlistM 3 sc0 q0n30 = q0n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n30_ok : split4 10 3 sc0 q0n30=true := by
  unfold split4; rw [q0n30c3_eq,q0n30c10_eq]; decide +kernel
def q0n31 : List Nat := [513,66,36,384]
def q0n31c10 : List (List Nat) := [[33,20,320,640],[33,68,272,640],[65,20,288,640],[129,20,288,576],[257,20,96,640]]
theorem q0n31c10_eq : shortlistM 10 sc0 q0n31 = q0n31c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n31c3 : List (List Nat) := [[12,80,288,640],[12,144,288,576],[12,272,96,640],[20,136,288,576],[20,264,96,640],[68,520,144,288]]
theorem q0n31c3_eq : shortlistM 3 sc0 q0n31 = q0n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n31_ok : split4 10 3 sc0 q0n31=true := by
  unfold split4; rw [q0n31c3_eq,q0n31c10_eq]; decide +kernel
def q0n32 : List Nat := [513,66,132,288]
def q0n32c10 : List (List Nat) := [[33,20,576,384],[129,20,544,320],[129,68,272,544],[257,20,544,192]]
theorem q0n32c10_eq : shortlistM 10 sc0 q0n32 = q0n32c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n32c3 : List (List Nat) := [[12,48,576,384],[12,272,544,192],[20,136,544,320],[20,264,544,192],[68,136,272,544],[68,520,48,384]]
theorem q0n32c3_eq : shortlistM 3 sc0 q0n32 = q0n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n32_ok : split4 10 3 sc0 q0n32=true := by
  unfold split4; rw [q0n32c3_eq,q0n32c10_eq]; decide +kernel
def q0n33 : List Nat := [513,130,36,320]
def q0n33c10 : List (List Nat) := [[33,20,576,384],[33,132,272,576],[33,260,80,640],[33,260,144,576],[65,20,288,640],[65,20,544,384],[65,132,272,544],[65,260,48,640],[65,260,144,544],[129,20,288,576],[129,260,48,576],[129,260,80,544],[257,132,48,576],[257,132,80,544]]
theorem q0n33c10_eq : shortlistM 10 sc0 q0n33 = q0n33c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n33c3 : List (List Nat) := [[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[20,136,288,576],[132,264,48,576],[132,264,80,544],[260,136,48,576],[260,136,80,544]]
theorem q0n33c3_eq : shortlistM 3 sc0 q0n33 = q0n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n33_ok : split4 10 3 sc0 q0n33=true := by
  unfold split4; rw [q0n33c3_eq,q0n33c10_eq]; decide +kernel
def q0n34 : List Nat := [513,130,68,288]
def q0n34c10 : List (List Nat) := [[33,20,576,384],[33,132,272,576],[33,516,80,384],[33,516,272,192],[65,20,544,384],[65,132,272,544],[65,516,48,384],[257,20,544,192],[257,132,48,576],[257,132,80,544],[257,516,48,192]]
theorem q0n34c10_eq : shortlistM 10 sc0 q0n34 = q0n34c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n34c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,272,544,192],[20,136,544,320],[20,264,544,192],[132,264,48,576],[132,264,80,544],[132,520,48,320],[260,136,48,576],[260,136,80,544],[260,520,48,192],[516,136,48,320],[516,264,48,192]]
theorem q0n34c3_eq : shortlistM 3 sc0 q0n34 = q0n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n34_ok : split4 10 3 sc0 q0n34=true := by
  unfold split4; rw [q0n34c3_eq,q0n34c10_eq]; decide +kernel
def q0n35 : List Nat := [513,130,260,96]
def q0n35c10 : List (List Nat) := [[33,20,320,640],[33,516,80,384],[33,516,272,192],[65,20,288,640],[65,20,544,384],[65,516,48,384],[129,20,544,320],[129,516,48,320],[129,516,80,288],[257,20,544,192],[257,516,48,192]]
theorem q0n35c10_eq : shortlistM 10 sc0 q0n35 = q0n35c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n35c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,80,544,384],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[516,264,48,192]]
theorem q0n35c3_eq : shortlistM 3 sc0 q0n35 = q0n35c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n35_ok : split4 10 3 sc0 q0n35=true := by
  unfold split4; rw [q0n35c3_eq,q0n35c10_eq]; decide +kernel
def q0n36 : List Nat := [513,258,36,192]
def q0n36c10 : List (List Nat) := [[33,132,528,320],[33,260,80,640],[65,132,272,544],[65,132,528,288],[65,260,144,544],[129,260,80,544],[129,260,528,96],[257,132,80,544],[257,132,528,96]]
theorem q0n36c10_eq : shortlistM 10 sc0 q0n36 = q0n36c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n36c3 : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,544,320],[12,272,96,640],[12,528,96,384],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,136,80,544],[260,136,528,96],[260,520,144,96]]
theorem q0n36c3_eq : shortlistM 3 sc0 q0n36 = q0n36c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n36_ok : split4 10 3 sc0 q0n36=true := by
  unfold split4; rw [q0n36c3_eq,q0n36c10_eq]; decide +kernel
def q0n37 : List Nat := [513,258,132,96]
def q0n37c10 : List (List Nat) := [[33,20,320,640],[33,260,528,192],[129,20,544,320],[129,36,528,320],[257,20,544,192],[257,36,528,192]]
theorem q0n37c10_eq : shortlistM 10 sc0 q0n37 = q0n37c10 := by
  unfold shortlistM; rw [opts10_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac10_eq]; decide +kernel
def q0n37c3 : List (List Nat) := [[12,48,320,640],[12,272,544,192],[12,528,288,192],[20,264,544,192],[20,520,288,192],[36,264,528,192],[36,520,272,192],[260,520,48,192]]
theorem q0n37c3_eq : shortlistM 3 sc0 q0n37 = q0n37c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q0fuse, q0ac3_eq]; decide +kernel
theorem q0n37_ok : split4 10 3 sc0 q0n37=true := by
  unfold split4; rw [q0n37c3_eq,q0n37c10_eq]; decide +kernel
theorem q0neighbors : (okMatch 4 (domain 24)).filter (looseApart sc0) = [q0n0,q0n1,q0n2,q0n3,q0n4,q0n5,q0n6,q0n7,q0n8,q0n9,q0n10,q0n11,q0n12,q0n13,q0n14,q0n15,q0n16,q0n17,q0n18,q0n19,q0n20,q0n21,q0n22,q0n23,q0n24,q0n25,q0n26,q0n27,q0n28,q0n29,q0n30,q0n31,q0n32,q0n33,q0n34,q0n35,q0n36,q0n37] := by rw [opts24_eq]; decide +kernel
theorem q0ok : checkFirst4 10 24 3 sc0=true := by
  unfold checkFirst4; rw [q0neighbors]; simp only [List.all_cons,List.all_nil,q0n0_ok,q0n1_ok,q0n2_ok,q0n3_ok,q0n4_ok,q0n5_ok,q0n6_ok,q0n7_ok,q0n8_ok,q0n9_ok,q0n10_ok,q0n11_ok,q0n12_ok,q0n13_ok,q0n14_ok,q0n15_ok,q0n16_ok,q0n17_ok,q0n18_ok,q0n19_ok,q0n20_ok,q0n21_ok,q0n22_ok,q0n23_ok,q0n24_ok,q0n25_ok,q0n26_ok,q0n27_ok,q0n28_ok,q0n29_ok,q0n30_ok,q0n31_ok,q0n32_ok,q0n33_ok,q0n34_ok,q0n35_ok,q0n36_ok,q0n37_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X5X10X24
