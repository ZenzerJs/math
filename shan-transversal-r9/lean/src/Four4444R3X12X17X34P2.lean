import Four4444R3X12X17X34Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X17X34
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc2 : List Nat := [66,132,264,544]
def q2ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,136,96,768],[20,136,288,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,48,768],[68,136,528,288],[68,520,48,384],[68,520,144,288],[68,520,272,160],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,136,528,96],[260,520,48,192],[260,520,80,160],[260,520,144,96],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,136,272,96]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
def q2ac12 : List (List Nat) := [[33,18,192,768],[33,18,320,640],[33,18,576,384],[33,130,80,768],[33,130,272,576],[33,130,528,320],[33,258,80,640],[33,258,144,576],[33,258,528,192],[33,514,80,384],[33,514,144,320],[33,514,272,192],[65,18,160,768],[65,18,288,640],[65,130,48,768],[65,130,528,288],[65,258,48,640],[65,258,528,160],[65,514,48,384],[65,514,144,288],[65,514,272,160],[129,18,96,768],[129,18,288,576],[129,258,48,576],[129,258,528,96],[129,514,48,320],[129,514,80,288],[129,514,272,96],[257,18,96,640],[257,18,160,576],[257,130,48,576],[257,130,528,96],[257,514,48,192],[257,514,80,160],[257,514,144,96],[513,18,96,384],[513,18,160,320],[513,18,288,192],[513,130,48,320],[513,130,80,288],[513,130,272,96],[513,258,48,192],[513,258,80,160],[513,258,144,96]]
theorem q2ac12_eq : (opts12.filter (looseApart sc2)) = q2ac12 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [65,12,144,768]
def q2n0c3 : List (List Nat) := [[20,520,288,192],[68,520,48,384],[260,520,48,192]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n0c12 : List (List Nat) := [[257,514,48,192],[513,18,288,192],[513,258,48,192]]
theorem q2n0c12_eq : shortlistM 12 sc2 q2n0 = q2n0c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n0_ok : split4 3 12 sc2 q2n0=true := by
  unfold split4; rw [q2n0c12_eq,q2n0c3_eq]; decide +kernel
def q2n1 : List Nat := [65,12,272,640]
def q2n1c3 : List (List Nat) := [[20,520,160,320]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n1c12 : List (List Nat) := [[33,514,144,320]]
theorem q2n1c12_eq : shortlistM 12 sc2 q2n1 = q2n1c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n1_ok : split4 3 12 sc2 q2n1=true := by
  unfold split4; rw [q2n1c12_eq,q2n1c3_eq]; decide +kernel
def q2n2 : List Nat := [65,12,528,384]
def q2n2c3 : List (List Nat) := [[20,136,288,576],[260,136,48,576]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n2c12 : List (List Nat) := [[33,258,144,576],[129,18,288,576],[129,258,48,576]]
theorem q2n2c12_eq : shortlistM 12 sc2 q2n2 = q2n2c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n2_ok : split4 3 12 sc2 q2n2=true := by
  unfold split4; rw [q2n2c12_eq,q2n2c3_eq]; decide +kernel
def q2n3 : List Nat := [65,20,136,768]
def q2n3c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[68,520,48,384],[68,520,144,288],[260,72,48,640],[260,520,48,192],[516,72,48,384],[516,72,144,288]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n3c12 : List (List Nat) := [[33,18,576,384],[33,258,144,576],[129,18,288,576],[129,258,48,576],[257,130,48,576],[257,514,48,192],[513,18,288,192],[513,258,48,192]]
theorem q2n3c12_eq : shortlistM 12 sc2 q2n3 = q2n3c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n3_ok : split4 3 12 sc2 q2n3=true := by
  unfold split4; rw [q2n3c12_eq,q2n3c3_eq]; decide +kernel
def q2n4 : List Nat := [65,20,520,384]
def q2n4c3 : List (List Nat) := [[12,48,320,640],[12,144,288,576],[260,136,48,576]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n4c12 : List (List Nat) := [[33,18,320,640],[33,258,144,576],[33,514,144,320],[129,18,288,576],[129,258,48,576],[129,514,48,320],[257,18,96,640],[257,18,160,576],[257,130,48,576],[257,514,48,192],[257,514,144,96],[513,18,160,320],[513,18,288,192],[513,130,48,320],[513,258,48,192],[513,258,144,96]]
theorem q2n4c12_eq : shortlistM 12 sc2 q2n4 = q2n4c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n4_ok : split4 3 12 sc2 q2n4=true := by
  unfold split4; rw [q2n4c12_eq,q2n4c3_eq]; decide +kernel
def q2n5 : List Nat := [65,260,136,528]
def q2n5c3 : List (List Nat) := [[12,48,576,384],[12,144,288,576],[68,520,48,384],[68,520,144,288],[516,72,48,384],[516,72,144,288]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n5c12 : List (List Nat) := [[33,18,576,384],[33,258,144,576],[129,18,288,576],[129,258,48,576]]
theorem q2n5c12_eq : shortlistM 12 sc2 q2n5 = q2n5c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n5_ok : split4 3 12 sc2 q2n5=true := by
  unfold split4; rw [q2n5c12_eq,q2n5c3_eq]; decide +kernel
def q2n6 : List Nat := [65,260,520,144]
def q2n6c3 : List (List Nat) := [[516,136,80,288]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n6c12 : List (List Nat) := [[33,514,80,384],[129,514,80,288]]
theorem q2n6c12_eq : shortlistM 12 sc2 q2n6 = q2n6c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n6_ok : split4 3 12 sc2 q2n6=true := by
  unfold split4; rw [q2n6c12_eq,q2n6c3_eq]; decide +kernel
def q2n7 : List Nat := [65,516,136,272]
def q2n7c3 : List (List Nat) := [[260,520,144,96]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n7c12 : List (List Nat) := [[257,18,96,640],[257,514,144,96]]
theorem q2n7c12_eq : shortlistM 12 sc2 q2n7 = q2n7c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n7_ok : split4 3 12 sc2 q2n7=true := by
  unfold split4; rw [q2n7c12_eq,q2n7c3_eq]; decide +kernel
def q2n8 : List Nat := [129,12,80,768]
def q2n8c3 : List (List Nat) := [[20,520,288,192],[68,520,144,288],[260,520,48,192],[516,72,144,288]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n8c12 : List (List Nat) := [[33,130,272,576],[33,130,528,320],[33,258,144,576],[33,258,528,192],[33,514,144,320],[33,514,272,192]]
theorem q2n8c12_eq : shortlistM 12 sc2 q2n8 = q2n8c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n8_ok : split4 3 12 sc2 q2n8=true := by
  unfold split4; rw [q2n8c12_eq,q2n8c3_eq]; decide +kernel
def q2n9 : List Nat := [129,12,272,576]
def q2n9c3 : List (List Nat) := [[20,520,96,384],[36,520,80,384]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n9c12 : List (List Nat) := [[33,18,320,640],[33,130,80,768],[33,130,528,320],[33,514,80,384]]
theorem q2n9c12_eq : shortlistM 12 sc2 q2n9 = q2n9c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n9_ok : split4 3 12 sc2 q2n9=true := by
  unfold split4; rw [q2n9c12_eq,q2n9c3_eq]; decide +kernel
def q2n10 : List Nat := [129,12,528,320]
def q2n10c3 : List (List Nat) := [[20,72,288,640],[36,72,272,640],[36,520,80,384],[68,520,48,384],[260,72,48,640],[516,72,48,384]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n10c12 : List (List Nat) := [[33,18,576,384],[33,258,80,640]]
theorem q2n10c12_eq : shortlistM 12 sc2 q2n10 = q2n10c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n10_ok : split4 3 12 sc2 q2n10=true := by
  unfold split4; rw [q2n10c12_eq,q2n10c3_eq]; decide +kernel
def q2n11 : List Nat := [129,20,72,768]
def q2n11c3 : List (List Nat) := [[12,48,320,640],[12,528,288,192],[68,136,528,288],[260,136,48,576],[260,520,48,192],[516,136,48,320]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n11c12 : List (List Nat) := [[33,18,320,640],[33,130,528,320],[33,258,528,192],[257,130,48,576],[257,514,48,192],[513,18,288,192],[513,130,48,320],[513,258,48,192]]
theorem q2n11c12_eq : shortlistM 12 sc2 q2n11 = q2n11c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n11_ok : split4 3 12 sc2 q2n11=true := by
  unfold split4; rw [q2n11c12_eq,q2n11c3_eq]; decide +kernel
def q2n12 : List Nat := [129,20,520,320]
def q2n12c3 : List (List Nat) := [[12,48,192,768],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,272,96,640],[12,272,160,576],[36,72,272,640],[260,72,48,640],[516,72,48,384],[516,72,272,160]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n12c12 : List (List Nat) := [[33,18,192,768],[33,18,576,384],[33,258,80,640],[65,18,160,768],[65,18,288,640],[65,258,48,640],[257,18,96,640],[257,18,160,576]]
theorem q2n12c12_eq : shortlistM 12 sc2 q2n12 = q2n12c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n12_ok : split4 3 12 sc2 q2n12=true := by
  unfold split4; rw [q2n12c12_eq,q2n12c3_eq]; decide +kernel
def q2n13 : List Nat := [129,68,520,272]
def q2n13c3 : List (List Nat) := [[12,48,320,640],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,528,160,320]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n13c12 : List (List Nat) := [[33,18,320,640],[33,514,144,320],[257,18,96,640],[257,514,80,160],[257,514,144,96]]
theorem q2n13c12_eq : shortlistM 12 sc2 q2n13 = q2n13c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n13_ok : split4 3 12 sc2 q2n13=true := by
  unfold split4; rw [q2n13c12_eq,q2n13c3_eq]; decide +kernel
def q2n14 : List Nat := [129,260,72,528]
def q2n14c3 : List (List Nat) := [[20,136,288,576],[36,136,80,768],[68,136,48,768],[516,136,80,288]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n14c12 : List (List Nat) := []
theorem q2n14c12_eq : shortlistM 12 sc2 q2n14 = q2n14c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n14_ok : split4 3 12 sc2 q2n14=true := by
  unfold split4; rw [q2n14c12_eq,q2n14c3_eq]; decide +kernel
def q2n15 : List Nat := [129,260,520,80]
def q2n15c3 : List (List Nat) := [[12,144,288,576],[516,72,144,288]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n15c12 : List (List Nat) := [[33,258,144,576],[33,514,144,320],[65,514,144,288]]
theorem q2n15c12_eq : shortlistM 12 sc2 q2n15 = q2n15c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n15_ok : split4 3 12 sc2 q2n15=true := by
  unfold split4; rw [q2n15c12_eq,q2n15c3_eq]; decide +kernel
def q2n16 : List Nat := [129,516,72,272]
def q2n16c3 : List (List Nat) := [[12,48,320,640]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n16c12 : List (List Nat) := [[33,18,320,640],[33,130,80,768],[33,130,528,320],[33,258,80,640],[257,18,96,640],[257,130,528,96]]
theorem q2n16c12_eq : shortlistM 12 sc2 q2n16 = q2n16c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n16_ok : split4 3 12 sc2 q2n16=true := by
  unfold split4; rw [q2n16c12_eq,q2n16c3_eq]; decide +kernel
def q2n17 : List Nat := [257,12,80,640]
def q2n17c3 : List (List Nat) := []
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n17c12 : List (List Nat) := [[33,514,144,320],[33,514,272,192]]
theorem q2n17c12_eq : shortlistM 12 sc2 q2n17 = q2n17c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n17_ok : split4 3 12 sc2 q2n17=true := by
  unfold split4; rw [q2n17c12_eq,q2n17c3_eq]; decide +kernel
def q2n18 : List Nat := [257,12,144,576]
def q2n18c3 : List (List Nat) := []
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n18c12 : List (List Nat) := [[33,18,192,768]]
theorem q2n18c12_eq : shortlistM 12 sc2 q2n18 = q2n18c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n18_ok : split4 3 12 sc2 q2n18=true := by
  unfold split4; rw [q2n18c12_eq,q2n18c3_eq]; decide +kernel
def q2n19 : List Nat := [257,12,528,192]
def q2n19c3 : List (List Nat) := [[20,72,288,640],[36,72,144,768],[68,520,144,288],[516,72,144,288]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n19c12 : List (List Nat) := []
theorem q2n19c12_eq : shortlistM 12 sc2 q2n19 = q2n19c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n19_ok : split4 3 12 sc2 q2n19=true := by
  unfold split4; rw [q2n19c12_eq,q2n19c3_eq]; decide +kernel
def q2n20 : List Nat := [257,20,72,640]
def q2n20c3 : List (List Nat) := []
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n20c12 : List (List Nat) := [[33,18,192,768],[65,18,160,768],[513,18,160,320]]
theorem q2n20c12_eq : shortlistM 12 sc2 q2n20 = q2n20c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n20_ok : split4 3 12 sc2 q2n20=true := by
  unfold split4; rw [q2n20c12_eq,q2n20c3_eq]; decide +kernel
def q2n21 : List Nat := [257,20,136,576]
def q2n21c3 : List (List Nat) := []
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n21c12 : List (List Nat) := [[33,18,192,768],[129,18,96,768],[513,18,96,384]]
theorem q2n21c12_eq : shortlistM 12 sc2 q2n21 = q2n21c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n21_ok : split4 3 12 sc2 q2n21=true := by
  unfold split4; rw [q2n21c12_eq,q2n21c3_eq]; decide +kernel
def q2n22 : List Nat := [257,20,520,192]
def q2n22c3 : List (List Nat) := [[12,144,96,768],[36,72,144,768],[516,72,144,288]]
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n22c12 : List (List Nat) := [[33,18,320,640],[33,514,144,320],[65,18,160,768],[65,18,288,640],[65,514,144,288],[129,18,96,768],[513,18,96,384],[513,18,160,320]]
theorem q2n22c12_eq : shortlistM 12 sc2 q2n22 = q2n22c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n22_ok : split4 3 12 sc2 q2n22=true := by
  unfold split4; rw [q2n22c12_eq,q2n22c3_eq]; decide +kernel
def q2n23 : List Nat := [257,68,136,528]
def q2n23c3 : List (List Nat) := [[20,72,288,640],[36,72,144,768],[260,72,48,640],[516,72,144,288]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n23c12 : List (List Nat) := []
theorem q2n23c12_eq : shortlistM 12 sc2 q2n23 = q2n23c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n23_ok : split4 3 12 sc2 q2n23=true := by
  unfold split4; rw [q2n23c12_eq,q2n23c3_eq]; decide +kernel
def q2n24 : List Nat := [257,68,520,144]
def q2n24c3 : List (List Nat) := [[12,48,192,768]]
theorem q2n24c3_eq : shortlistM 3 sc2 q2n24 = q2n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n24c12 : List (List Nat) := [[33,18,192,768],[33,514,272,192],[65,18,160,768],[65,18,288,640],[65,514,272,160],[513,18,288,192]]
theorem q2n24c12_eq : shortlistM 12 sc2 q2n24 = q2n24c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n24_ok : split4 3 12 sc2 q2n24=true := by
  unfold split4; rw [q2n24c12_eq,q2n24c3_eq]; decide +kernel
def q2n25 : List Nat := [257,516,72,144]
def q2n25c3 : List (List Nat) := [[12,48,192,768],[68,136,48,768],[260,520,48,192]]
theorem q2n25c3_eq : shortlistM 3 sc2 q2n25 = q2n25c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n25c12 : List (List Nat) := [[33,18,192,768],[65,130,48,768],[65,258,48,640],[513,258,48,192]]
theorem q2n25c12_eq : shortlistM 12 sc2 q2n25 = q2n25c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n25_ok : split4 3 12 sc2 q2n25=true := by
  unfold split4; rw [q2n25c12_eq,q2n25c3_eq]; decide +kernel
def q2n26 : List Nat := [257,516,136,80]
def q2n26c3 : List (List Nat) := [[260,520,48,192],[260,520,144,96]]
theorem q2n26c3_eq : shortlistM 3 sc2 q2n26 = q2n26c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n26c12 : List (List Nat) := []
theorem q2n26c12_eq : shortlistM 12 sc2 q2n26 = q2n26c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n26_ok : split4 3 12 sc2 q2n26=true := by
  unfold split4; rw [q2n26c12_eq,q2n26c3_eq]; decide +kernel
def q2n27 : List Nat := [513,12,80,384]
def q2n27c3 : List (List Nat) := [[20,520,288,192],[260,520,48,192],[260,520,144,96]]
theorem q2n27c3_eq : shortlistM 3 sc2 q2n27 = q2n27c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n27c12 : List (List Nat) := [[33,258,144,576],[33,258,528,192],[65,130,528,288],[65,514,144,288],[129,18,288,576],[129,258,48,576],[129,258,528,96]]
theorem q2n27c12_eq : shortlistM 12 sc2 q2n27 = q2n27c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n27_ok : split4 3 12 sc2 q2n27=true := by
  unfold split4; rw [q2n27c12_eq,q2n27c3_eq]; decide +kernel
def q2n28 : List Nat := [513,12,144,320]
def q2n28c3 : List (List Nat) := [[20,520,288,192],[68,520,48,384],[260,520,48,192]]
theorem q2n28c3_eq : shortlistM 3 sc2 q2n28 = q2n28c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n28c12 : List (List Nat) := [[33,18,192,768],[65,18,160,768],[65,18,288,640],[65,258,48,640]]
theorem q2n28c12_eq : shortlistM 12 sc2 q2n28 = q2n28c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n28_ok : split4 3 12 sc2 q2n28=true := by
  unfold split4; rw [q2n28c12_eq,q2n28c3_eq]; decide +kernel
def q2n29 : List Nat := [513,12,272,192]
def q2n29c3 : List (List Nat) := [[20,520,96,384],[68,520,144,288]]
theorem q2n29c3_eq : shortlistM 3 sc2 q2n29 = q2n29c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n29c12 : List (List Nat) := [[129,18,96,768],[257,18,96,640],[257,514,144,96]]
theorem q2n29c12_eq : shortlistM 12 sc2 q2n29 = q2n29c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n29_ok : split4 3 12 sc2 q2n29=true := by
  unfold split4; rw [q2n29c12_eq,q2n29c3_eq]; decide +kernel
def q2n30 : List Nat := [513,20,72,384]
def q2n30c3 : List (List Nat) := [[12,48,192,768],[12,528,288,192],[260,136,48,576],[260,136,528,96],[260,520,48,192]]
theorem q2n30c3_eq : shortlistM 3 sc2 q2n30 = q2n30c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n30c12 : List (List Nat) := [[33,18,192,768],[33,258,528,192],[65,18,160,768],[65,18,288,640],[65,130,48,768],[65,130,528,288],[65,258,48,640],[65,258,528,160],[129,18,96,768],[129,18,288,576],[129,258,48,576],[129,258,528,96],[257,18,96,640],[257,18,160,576],[257,130,48,576],[257,130,528,96],[257,514,48,192]]
theorem q2n30c12_eq : shortlistM 12 sc2 q2n30 = q2n30c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n30_ok : split4 3 12 sc2 q2n30=true := by
  unfold split4; rw [q2n30c12_eq,q2n30c3_eq]; decide +kernel
def q2n31 : List Nat := [513,20,136,320]
def q2n31c3 : List (List Nat) := [[12,48,192,768],[12,48,576,384],[68,520,48,384],[260,72,48,640],[260,520,48,192],[516,72,48,384]]
theorem q2n31c3_eq : shortlistM 3 sc2 q2n31 = q2n31c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n31c12 : List (List Nat) := [[33,18,192,768],[33,18,576,384],[65,18,160,768],[65,18,288,640],[65,258,48,640],[129,18,96,768],[129,18,288,576],[129,258,48,576],[257,18,96,640],[257,18,160,576]]
theorem q2n31c12_eq : shortlistM 12 sc2 q2n31 = q2n31c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n31_ok : split4 3 12 sc2 q2n31=true := by
  unfold split4; rw [q2n31c12_eq,q2n31c3_eq]; decide +kernel
def q2n32 : List Nat := [513,68,136,272]
def q2n32c3 : List (List Nat) := [[12,144,96,768],[260,520,144,96]]
theorem q2n32c3_eq : shortlistM 3 sc2 q2n32 = q2n32c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n32c12 : List (List Nat) := [[129,18,96,768],[257,18,96,640],[257,514,144,96]]
theorem q2n32c12_eq : shortlistM 12 sc2 q2n32 = q2n32c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n32_ok : split4 3 12 sc2 q2n32=true := by
  unfold split4; rw [q2n32c12_eq,q2n32c3_eq]; decide +kernel
def q2n33 : List Nat := [513,260,72,144]
def q2n33c3 : List (List Nat) := [[68,136,48,768],[68,136,528,288]]
theorem q2n33c3_eq : shortlistM 3 sc2 q2n33 = q2n33c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n33c12 : List (List Nat) := []
theorem q2n33c12_eq : shortlistM 12 sc2 q2n33 = q2n33c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n33_ok : split4 3 12 sc2 q2n33=true := by
  unfold split4; rw [q2n33c12_eq,q2n33c3_eq]; decide +kernel
def q2n34 : List Nat := [513,260,136,80]
def q2n34c3 : List (List Nat) := [[12,144,288,576],[68,520,144,288],[516,72,144,288]]
theorem q2n34c3_eq : shortlistM 3 sc2 q2n34 = q2n34c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n34c12 : List (List Nat) := [[33,258,144,576],[65,514,144,288],[129,18,288,576],[129,258,48,576],[129,258,528,96]]
theorem q2n34c12_eq : shortlistM 12 sc2 q2n34 = q2n34c12 := by
  unfold shortlistM; rw [opts12_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac12_eq]; decide +kernel
theorem q2n34_ok : split4 3 12 sc2 q2n34=true := by
  unfold split4; rw [q2n34c12_eq,q2n34c3_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 34)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24,q2n25,q2n26,q2n27,q2n28,q2n29,q2n30,q2n31,q2n32,q2n33,q2n34] := by rw [opts34_eq]; decide +kernel
theorem q2ok : checkFirst4 3 34 12 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,q2n25_ok,q2n26_ok,q2n27_ok,q2n28_ok,q2n29_ok,q2n30_ok,q2n31_ok,q2n32_ok,q2n33_ok,q2n34_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X12X17X34
