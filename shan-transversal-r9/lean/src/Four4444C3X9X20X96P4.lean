import Four4444C3X9X20X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc4 : List Nat := [129,258,12,528]
def q4ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,260,80,640],[34,260,144,576],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,260,48,640],[66,260,144,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q4ac9_eq : (opts9.filter (looseApart sc4)) = q4ac9 := by decide +kernel
def q4ac3 : List (List Nat) := [[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,72,48,768],[132,72,272,544],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,72,48,640],[260,72,144,544],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q4ac3_eq : (opts3.filter (looseApart sc4)) = q4ac3 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [257,10,160,576]
def q4n0c9 : List (List Nat) := [[34,20,192,768],[66,20,288,640],[514,20,288,192]]
theorem q4n0c9_eq : shortlistM 9 sc4 q4n0 = q4n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n0c3 : List (List Nat) := [[20,40,192,768],[20,520,288,192]]
theorem q4n0c3_eq : shortlistM 3 sc4 q4n0 = q4n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n0_ok : split4 9 3 sc4 q4n0=true := by
  unfold split4; rw [q4n0c3_eq,q4n0c9_eq]; decide +kernel
def q4n1 : List Nat := [257,10,544,192]
def q4n1c9 : List (List Nat) := [[34,20,320,640],[66,20,160,768],[514,20,160,320]]
theorem q4n1c9_eq : shortlistM 9 sc4 q4n1 = q4n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n1c3 : List (List Nat) := [[20,72,160,768],[20,520,160,320]]
theorem q4n1c3_eq : shortlistM 3 sc4 q4n1 = q4n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n1_ok : split4 9 3 sc4 q4n1=true := by
  unfold split4; rw [q4n1c3_eq,q4n1c9_eq]; decide +kernel
def q4n2 : List Nat := [257,34,72,640]
def q4n2c9 : List (List Nat) := [[66,132,48,768],[66,260,144,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[514,132,48,320],[514,260,48,192]]
theorem q4n2c9_eq : shortlistM 9 sc4 q4n2 = q4n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n2c3 : List (List Nat) := [[132,40,80,768],[132,264,48,576],[132,264,80,544],[132,520,48,320],[260,40,144,576],[260,136,48,576],[260,136,80,544],[260,520,48,192],[516,40,144,320],[516,136,48,320],[516,264,48,192]]
theorem q4n2c3_eq : shortlistM 3 sc4 q4n2 = q4n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n2_ok : split4 9 3 sc4 q4n2=true := by
  unfold split4; rw [q4n2c3_eq,q4n2c9_eq]; decide +kernel
def q4n3 : List Nat := [257,34,136,576]
def q4n3c9 : List (List Nat) := [[18,68,544,384],[130,68,48,768],[130,68,272,544],[514,68,48,384]]
theorem q4n3c9_eq : shortlistM 9 sc4 q4n3 = q4n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n3c3 : List (List Nat) := [[68,40,144,768],[68,40,272,640],[68,264,48,640],[68,264,144,544],[68,520,48,384]]
theorem q4n3c3_eq : shortlistM 3 sc4 q4n3 = q4n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n3_ok : split4 9 3 sc4 q4n3=true := by
  unfold split4; rw [q4n3c3_eq,q4n3c9_eq]; decide +kernel
def q4n4 : List Nat := [257,34,520,192]
def q4n4c9 : List (List Nat) := [[18,68,160,768],[18,260,160,576],[66,260,48,640],[130,68,48,768],[130,260,48,576],[514,68,48,384],[514,68,272,160],[514,260,80,160]]
theorem q4n4c9_eq : shortlistM 9 sc4 q4n4 = q4n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n4c3 : List (List Nat) := [[68,136,48,768],[260,72,48,640],[260,136,48,576]]
theorem q4n4c3_eq : shortlistM 3 sc4 q4n4 = q4n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n4_ok : split4 9 3 sc4 q4n4=true := by
  unfold split4; rw [q4n4c3_eq,q4n4c9_eq]; decide +kernel
def q4n5 : List Nat := [257,66,40,640]
def q4n5c9 : List (List Nat) := [[34,132,80,768],[34,260,144,576],[130,260,48,576],[130,260,80,544],[130,516,80,288],[514,132,80,288],[514,260,80,160]]
theorem q4n5c9_eq : shortlistM 9 sc4 q4n5 = q4n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n5c3 : List (List Nat) := [[132,72,48,768],[132,264,48,576],[132,264,80,544],[132,520,80,288],[260,72,144,544],[260,136,48,576],[260,136,80,544],[260,520,80,160],[516,72,144,288],[516,136,80,288],[516,264,80,160]]
theorem q4n5c3_eq : shortlistM 3 sc4 q4n5 = q4n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n5_ok : split4 9 3 sc4 q4n5=true := by
  unfold split4; rw [q4n5c3_eq,q4n5c9_eq]; decide +kernel
def q4n6 : List Nat := [257,66,136,544]
def q4n6c9 : List (List Nat) := [[18,36,576,384],[130,36,80,768],[130,36,272,576],[514,36,80,384]]
theorem q4n6c9_eq : shortlistM 9 sc4 q4n6 = q4n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n6c3 : List (List Nat) := [[36,72,144,768],[36,72,272,640],[36,264,80,640],[36,264,144,576],[36,520,80,384]]
theorem q4n6c3_eq : shortlistM 3 sc4 q4n6 = q4n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n6_ok : split4 9 3 sc4 q4n6=true := by
  unfold split4; rw [q4n6c3_eq,q4n6c9_eq]; decide +kernel
def q4n7 : List Nat := [257,66,520,160]
def q4n7c9 : List (List Nat) := [[18,36,192,768],[18,260,544,192],[34,260,80,640],[130,36,80,768],[130,260,80,544],[514,36,80,384],[514,36,272,192],[514,260,48,192]]
theorem q4n7c9_eq : shortlistM 9 sc4 q4n7 = q4n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n7c3 : List (List Nat) := [[36,136,80,768],[260,40,80,640],[260,136,80,544]]
theorem q4n7c3_eq : shortlistM 3 sc4 q4n7 = q4n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n7_ok : split4 9 3 sc4 q4n7=true := by
  unfold split4; rw [q4n7c3_eq,q4n7c9_eq]; decide +kernel
def q4n8 : List Nat := [257,130,40,576]
def q4n8c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[66,516,144,288],[514,68,144,288]]
theorem q4n8c9_eq : shortlistM 9 sc4 q4n8 = q4n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n8c3 : List (List Nat) := [[20,72,288,640],[68,520,144,288],[516,72,144,288],[516,136,80,288]]
theorem q4n8c3_eq : shortlistM 3 sc4 q4n8 = q4n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n8_ok : split4 9 3 sc4 q4n8=true := by
  unfold split4; rw [q4n8c3_eq,q4n8c9_eq]; decide +kernel
def q4n9 : List Nat := [257,130,72,544]
def q4n9c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[34,516,144,320],[514,36,144,320]]
theorem q4n9c9_eq : shortlistM 9 sc4 q4n9 = q4n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n9c3 : List (List Nat) := [[20,40,320,640],[36,520,144,320],[516,40,144,320],[516,136,48,320]]
theorem q4n9c3_eq : shortlistM 3 sc4 q4n9 = q4n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n9_ok : split4 9 3 sc4 q4n9=true := by
  unfold split4; rw [q4n9c3_eq,q4n9c9_eq]; decide +kernel
def q4n10 : List Nat := [257,514,40,192]
def q4n10c9 : List (List Nat) := [[18,68,160,768],[18,260,160,576],[34,132,80,768],[34,260,80,640],[66,20,160,768],[66,132,48,768],[66,260,48,640],[130,68,48,768],[130,260,48,576]]
theorem q4n10c9_eq : shortlistM 9 sc4 q4n10 = q4n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n10c3 : List (List Nat) := [[20,72,160,768],[68,136,48,768],[132,72,48,768],[260,72,48,640],[260,136,48,576],[260,520,80,160]]
theorem q4n10c3_eq : shortlistM 3 sc4 q4n10 = q4n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n10_ok : split4 9 3 sc4 q4n10=true := by
  unfold split4; rw [q4n10c3_eq,q4n10c9_eq]; decide +kernel
def q4n11 : List Nat := [257,514,72,160]
def q4n11c9 : List (List Nat) := [[18,36,192,768],[18,260,544,192],[34,20,192,768],[34,132,80,768],[34,260,80,640],[66,132,48,768],[66,260,48,640],[130,36,80,768],[130,260,80,544]]
theorem q4n11c9_eq : shortlistM 9 sc4 q4n11 = q4n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n11c3 : List (List Nat) := [[20,40,192,768],[36,136,80,768],[132,40,80,768],[260,40,80,640],[260,136,80,544],[260,520,48,192]]
theorem q4n11c3_eq : shortlistM 3 sc4 q4n11 = q4n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n11_ok : split4 9 3 sc4 q4n11=true := by
  unfold split4; rw [q4n11c3_eq,q4n11c9_eq]; decide +kernel
def q4n12 : List Nat := [513,10,160,320]
def q4n12c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[130,36,80,768],[514,20,288,192],[514,36,272,192]]
theorem q4n12c9_eq : shortlistM 9 sc4 q4n12 = q4n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n12c3 : List (List Nat) := [[20,520,288,192],[36,520,272,192]]
theorem q4n12c3_eq : shortlistM 3 sc4 q4n12 = q4n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n12_ok : split4 9 3 sc4 q4n12=true := by
  unfold split4; rw [q4n12c3_eq,q4n12c9_eq]; decide +kernel
def q4n13 : List Nat := [513,10,288,192]
def q4n13c9 : List (List Nat) := [[18,68,160,768],[34,20,320,640],[34,68,144,768],[34,68,272,640],[66,20,160,768],[130,68,48,768],[514,20,160,320],[514,68,272,160]]
theorem q4n13c9_eq : shortlistM 9 sc4 q4n13 = q4n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n13c3 : List (List Nat) := [[20,520,160,320],[68,520,272,160]]
theorem q4n13c3_eq : shortlistM 3 sc4 q4n13 = q4n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n13_ok : split4 9 3 sc4 q4n13=true := by
  unfold split4; rw [q4n13c3_eq,q4n13c9_eq]; decide +kernel
def q4n14 : List Nat := [513,34,72,384]
def q4n14c9 : List (List Nat) := [[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,260,48,640],[66,260,144,544],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320]]
theorem q4n14c9_eq : shortlistM 9 sc4 q4n14 = q4n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n14c3 : List (List Nat) := [[20,136,544,320],[20,264,544,192],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[36,520,144,320],[36,520,272,192],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[132,264,48,576],[132,264,80,544],[132,520,48,320],[260,136,48,576],[260,136,80,544],[260,520,48,192],[516,136,48,320],[516,264,48,192]]
theorem q4n14c3_eq : shortlistM 3 sc4 q4n14 = q4n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n14_ok : split4 9 3 sc4 q4n14=true := by
  unfold split4; rw [q4n14c3_eq,q4n14c9_eq]; decide +kernel
def q4n15 : List Nat := [513,34,136,320]
def q4n15c9 : List (List Nat) := [[18,36,192,768],[18,36,576,384],[18,68,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[514,36,80,384],[514,36,272,192],[514,68,48,384]]
theorem q4n15c9_eq : shortlistM 9 sc4 q4n15 = q4n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n15c3 : List (List Nat) := [[36,72,144,768],[36,72,272,640],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,272,192],[68,264,48,640],[68,264,144,544],[68,520,48,384],[132,72,48,768],[132,72,272,544],[132,264,48,576],[132,264,80,544]]
theorem q4n15c3_eq : shortlistM 3 sc4 q4n15 = q4n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n15_ok : split4 9 3 sc4 q4n15=true := by
  unfold split4; rw [q4n15c3_eq,q4n15c9_eq]; decide +kernel
def q4n16 : List Nat := [513,34,264,192]
def q4n16c9 : List (List Nat) := [[66,260,48,640],[514,68,48,384]]
theorem q4n16c9_eq : shortlistM 9 sc4 q4n16 = q4n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n16c3 : List (List Nat) := [[68,136,48,768],[68,520,48,384],[260,72,48,640],[260,136,48,576]]
theorem q4n16c3_eq : shortlistM 3 sc4 q4n16 = q4n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n16_ok : split4 9 3 sc4 q4n16=true := by
  unfold split4; rw [q4n16c3_eq,q4n16c9_eq]; decide +kernel
def q4n17 : List Nat := [513,66,40,384]
def q4n17c9 : List (List Nat) := [[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,260,80,640],[34,260,144,576],[130,20,288,576],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,80,288]]
theorem q4n17c9_eq : shortlistM 9 sc4 q4n17 = q4n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n17c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,144,288],[68,520,272,160],[132,264,48,576],[132,264,80,544],[132,520,80,288],[260,136,48,576],[260,136,80,544],[260,520,80,160],[516,136,80,288],[516,264,80,160]]
theorem q4n17c3_eq : shortlistM 3 sc4 q4n17 = q4n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n17_ok : split4 9 3 sc4 q4n17=true := by
  unfold split4; rw [q4n17c3_eq,q4n17c9_eq]; decide +kernel
def q4n18 : List Nat := [513,66,136,288]
def q4n18c9 : List (List Nat) := [[18,36,576,384],[18,68,160,768],[18,68,544,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[514,36,80,384],[514,68,48,384],[514,68,272,160]]
theorem q4n18c9_eq : shortlistM 9 sc4 q4n18 = q4n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n18c3 : List (List Nat) := [[36,264,80,640],[36,264,144,576],[36,520,80,384],[68,40,144,768],[68,40,272,640],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,264,48,576],[132,264,80,544]]
theorem q4n18c3_eq : shortlistM 3 sc4 q4n18 = q4n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n18_ok : split4 9 3 sc4 q4n18=true := by
  unfold split4; rw [q4n18c3_eq,q4n18c9_eq]; decide +kernel
def q4n19 : List Nat := [513,66,264,160]
def q4n19c9 : List (List Nat) := [[34,260,80,640],[514,36,80,384]]
theorem q4n19c9_eq : shortlistM 9 sc4 q4n19 = q4n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n19c3 : List (List Nat) := [[36,136,80,768],[36,520,80,384],[260,40,80,640],[260,136,80,544]]
theorem q4n19c3_eq : shortlistM 3 sc4 q4n19 = q4n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n19_ok : split4 9 3 sc4 q4n19=true := by
  unfold split4; rw [q4n19c3_eq,q4n19c9_eq]; decide +kernel
def q4n20 : List Nat := [513,130,40,320]
def q4n20c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[66,20,288,640],[66,516,144,288],[514,68,144,288],[514,132,80,288]]
theorem q4n20c9_eq : shortlistM 9 sc4 q4n20 = q4n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n20c3 : List (List Nat) := [[20,72,288,640],[68,520,144,288],[132,520,80,288],[516,72,144,288]]
theorem q4n20c3_eq : shortlistM 3 sc4 q4n20 = q4n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n20_ok : split4 9 3 sc4 q4n20=true := by
  unfold split4; rw [q4n20c3_eq,q4n20c9_eq]; decide +kernel
def q4n21 : List Nat := [513,130,72,288]
def q4n21c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,20,320,640],[34,516,144,320],[514,36,144,320],[514,132,48,320]]
theorem q4n21c9_eq : shortlistM 9 sc4 q4n21 = q4n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n21c3 : List (List Nat) := [[20,40,320,640],[36,520,144,320],[132,520,48,320],[516,40,144,320]]
theorem q4n21c3_eq : shortlistM 3 sc4 q4n21 = q4n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
theorem q4n21_ok : split4 9 3 sc4 q4n21=true := by
  unfold split4; rw [q4n21c3_eq,q4n21c9_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 20)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20,q4n21] := by rw [opts20_eq]; decide +kernel
theorem q4ok : checkFirst4 9 20 3 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,q4n21_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X96
