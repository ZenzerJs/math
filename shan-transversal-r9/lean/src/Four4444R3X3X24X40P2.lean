import Four4444R3X3X24X40Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X3X24X40
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 B51Zero
def sc2 : List Nat := [65,130,260,544]
def q2ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,144,96,768],[12,144,288,576],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[12,528,288,192],[20,72,160,768],[20,72,288,640],[20,136,96,768],[20,136,288,576],[20,264,96,640],[20,264,160,576],[20,520,96,384],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,136,48,768],[68,136,528,288],[68,264,48,640],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,72,48,768],[132,72,528,288],[132,264,48,576],[132,264,528,96],[132,520,48,320],[132,520,80,288],[132,520,272,96],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,136,272,96],[516,264,48,192],[516,264,80,160],[516,264,144,96]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [129,18,68,768]
def q2n0c3 : List (List Nat) := [[12,48,320,640],[516,72,272,160],[516,136,48,320],[516,264,48,192]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n0_ok : split4 3 3 sc2 q2n0=true := by
  unfold split4; rw [q2n0c3_eq]; decide +kernel
def q2n1 : List Nat := [129,18,516,320]
def q2n1c3 : List (List Nat) := [[12,48,192,768],[20,72,160,768],[68,264,48,640]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n1_ok : split4 3 3 sc2 q2n1=true := by
  unfold split4; rw [q2n1c3_eq]; decide +kernel
def q2n2 : List Nat := [129,66,20,768]
def q2n2c3 : List (List Nat) := [[516,136,48,320],[516,264,48,192]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n2_ok : split4 3 3 sc2 q2n2=true := by
  unfold split4; rw [q2n2c3_eq]; decide +kernel
def q2n3 : List Nat := [129,66,516,272]
def q2n3c3 : List (List Nat) := []
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n3_ok : split4 3 3 sc2 q2n3=true := by
  unfold split4; rw [q2n3c3_eq]; decide +kernel
def q2n4 : List Nat := [129,258,20,576]
def q2n4c3 : List (List Nat) := [[516,136,48,320],[516,136,272,96]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n4_ok : split4 3 3 sc2 q2n4=true := by
  unfold split4; rw [q2n4c3_eq]; decide +kernel
def q2n5 : List Nat := [129,258,68,528]
def q2n5c3 : List (List Nat) := [[12,48,320,640],[12,272,96,640],[20,264,96,640],[20,520,160,320],[36,72,272,640],[36,520,144,320],[516,72,272,160],[516,136,48,320],[516,136,272,96],[516,264,144,96]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n5_ok : split4 3 3 sc2 q2n5=true := by
  unfold split4; rw [q2n5c3_eq]; decide +kernel
def q2n6 : List Nat := [129,258,516,80]
def q2n6c3 : List (List Nat) := [[20,72,160,768]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n6_ok : split4 3 3 sc2 q2n6=true := by
  unfold split4; rw [q2n6c3_eq]; decide +kernel
def q2n7 : List Nat := [129,514,20,320]
def q2n7c3 : List (List Nat) := []
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n7_ok : split4 3 3 sc2 q2n7=true := by
  unfold split4; rw [q2n7c3_eq]; decide +kernel
def q2n8 : List Nat := [129,514,68,272]
def q2n8c3 : List (List Nat) := [[36,520,144,320]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n8_ok : split4 3 3 sc2 q2n8=true := by
  unfold split4; rw [q2n8c3_eq]; decide +kernel
def q2n9 : List Nat := [257,18,68,640]
def q2n9c3 : List (List Nat) := [[12,528,160,320],[36,136,528,320],[36,264,144,576],[36,264,528,192],[36,520,144,320],[132,264,48,576],[132,520,48,320],[516,136,48,320],[516,264,48,192]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n9_ok : split4 3 3 sc2 q2n9=true := by
  unfold split4; rw [q2n9c3_eq]; decide +kernel
def q2n10 : List Nat := [257,18,132,576]
def q2n10c3 : List (List Nat) := [[20,264,96,640],[20,520,96,384],[68,264,48,640],[68,520,48,384],[516,72,48,384],[516,264,48,192]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n10_ok : split4 3 3 sc2 q2n10=true := by
  unfold split4; rw [q2n10c3_eq]; decide +kernel
def q2n11 : List Nat := [257,18,516,192]
def q2n11c3 : List (List Nat) := [[12,80,160,768],[20,72,160,768],[36,136,80,768],[68,136,48,768],[132,72,48,768]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n11_ok : split4 3 3 sc2 q2n11=true := by
  unfold split4; rw [q2n11c3_eq]; decide +kernel
def q2n12 : List Nat := [257,66,20,640]
def q2n12c3 : List (List Nat) := [[12,144,288,576],[12,528,288,192],[36,136,528,320],[36,264,144,576],[36,264,528,192],[36,520,144,320],[68,136,528,288],[68,520,144,288],[516,72,144,288],[516,136,48,320],[516,264,48,192]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n12_ok : split4 3 3 sc2 q2n12=true := by
  unfold split4; rw [q2n12c3_eq]; decide +kernel
def q2n13 : List Nat := [257,66,132,528]
def q2n13c3 : List (List Nat) := [[12,144,288,576],[20,136,288,576],[36,264,144,576],[68,520,144,288],[516,72,144,288],[516,136,80,288],[516,264,144,96]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n13_ok : split4 3 3 sc2 q2n13=true := by
  unfold split4; rw [q2n13c3_eq]; decide +kernel
def q2n14 : List Nat := [257,66,516,144]
def q2n14c3 : List (List Nat) := []
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n14_ok : split4 3 3 sc2 q2n14=true := by
  unfold split4; rw [q2n14c3_eq]; decide +kernel
def q2n15 : List Nat := [257,514,20,192]
def q2n15c3 : List (List Nat) := [[12,144,288,576],[36,520,144,320],[68,520,144,288],[132,520,48,320],[132,520,80,288],[516,72,144,288],[516,136,48,320],[516,136,80,288]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n15_ok : split4 3 3 sc2 q2n15=true := by
  unfold split4; rw [q2n15c3_eq]; decide +kernel
def q2n16 : List Nat := [257,514,68,144]
def q2n16c3 : List (List Nat) := []
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n16_ok : split4 3 3 sc2 q2n16=true := by
  unfold split4; rw [q2n16c3_eq]; decide +kernel
def q2n17 : List Nat := [257,514,132,80]
def q2n17c3 : List (List Nat) := [[12,144,288,576],[68,520,144,288],[516,72,144,288]]
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n17_ok : split4 3 3 sc2 q2n17=true := by
  unfold split4; rw [q2n17c3_eq]; decide +kernel
def q2n18 : List Nat := [513,18,68,384]
def q2n18c3 : List (List Nat) := [[12,48,320,640],[12,272,96,640],[12,272,160,576],[36,136,272,576],[132,264,48,576],[132,520,48,320],[132,520,272,96]]
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n18_ok : split4 3 3 sc2 q2n18=true := by
  unfold split4; rw [q2n18c3_eq]; decide +kernel
def q2n19 : List Nat := [513,18,132,320]
def q2n19c3 : List (List Nat) := [[12,48,576,384],[20,72,288,640],[20,264,96,640],[20,264,160,576],[20,520,96,384],[68,264,48,640],[68,520,48,384]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n19_ok : split4 3 3 sc2 q2n19=true := by
  unfold split4; rw [q2n19c3_eq]; decide +kernel
def q2n20 : List Nat := [513,66,20,384]
def q2n20c3 : List (List Nat) := [[36,136,272,576]]
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n20_ok : split4 3 3 sc2 q2n20=true := by
  unfold split4; rw [q2n20c3_eq]; decide +kernel
def q2n21 : List Nat := [513,66,132,272]
def q2n21c3 : List (List Nat) := []
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n21_ok : split4 3 3 sc2 q2n21=true := by
  unfold split4; rw [q2n21c3_eq]; decide +kernel
def q2n22 : List Nat := [513,258,20,192]
def q2n22c3 : List (List Nat) := [[516,136,48,320]]
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n22_ok : split4 3 3 sc2 q2n22=true := by
  unfold split4; rw [q2n22c3_eq]; decide +kernel
def q2n23 : List Nat := [513,258,68,144]
def q2n23c3 : List (List Nat) := [[12,272,96,640]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n23_ok : split4 3 3 sc2 q2n23=true := by
  unfold split4; rw [q2n23c3_eq]; decide +kernel
def q2n24 : List Nat := [513,258,132,80]
def q2n24c3 : List (List Nat) := []
theorem q2n24c3_eq : shortlistM 3 sc2 q2n24 = q2n24c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n24_ok : split4 3 3 sc2 q2n24=true := by
  unfold split4; rw [q2n24c3_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 40)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24] := by rw [opts40_eq]; decide +kernel
theorem q2ok : checkFirst4 3 40 3 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R3X3X24X40
