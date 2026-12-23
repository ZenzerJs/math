import Four4444C3X9X36X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc5 : List Nat := [129,258,72,528]
def q5ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[34,260,80,640],[34,260,144,576],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,260,48,640],[66,260,144,544],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q5ac9_eq : (opts9.filter (looseApart sc5)) = q5ac9 := by decide +kernel
def q5ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q5ac3_eq : (opts3.filter (looseApart sc5)) = q5ac3 := by decide +kernel
private theorem q5fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q5n0 : List Nat := [257,10,36,640]
def q5n0c9 : List (List Nat) := [[18,516,160,320],[34,516,144,320]]
theorem q5n0c9_eq : shortlistM 9 sc5 q5n0 = q5n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n0c3 : List (List Nat) := [[516,40,144,320],[516,264,80,160]]
theorem q5n0c3_eq : shortlistM 3 sc5 q5n0 = q5n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n0_ok : split4 9 3 sc5 q5n0=true := by
  unfold split4; rw [q5n0c3_eq,q5n0c9_eq]; decide +kernel
def q5n1 : List Nat := [257,10,132,544]
def q5n1c9 : List (List Nat) := [[18,36,320,640],[18,516,160,320],[34,20,320,640],[66,20,160,768],[66,20,288,640],[130,36,80,768],[130,516,48,320],[130,516,80,288],[514,20,160,320]]
theorem q5n1c9_eq : shortlistM 9 sc5 q5n1 = q5n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n1c3 : List (List Nat) := [[12,48,320,640],[12,80,160,768],[12,80,288,640],[20,40,320,640],[36,136,80,768],[516,136,48,320],[516,136,80,288]]
theorem q5n1c3_eq : shortlistM 3 sc5 q5n1 = q5n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n1_ok : split4 9 3 sc5 q5n1=true := by
  unfold split4; rw [q5n1c3_eq,q5n1c9_eq]; decide +kernel
def q5n2 : List Nat := [257,10,516,160]
def q5n2c9 : List (List Nat) := [[66,20,288,640]]
theorem q5n2c9_eq : shortlistM 9 sc5 q5n2 = q5n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n2c3 : List (List Nat) := [[12,80,288,640]]
theorem q5n2c3_eq : shortlistM 3 sc5 q5n2 = q5n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n2_ok : split4 9 3 sc5 q5n2=true := by
  unfold split4; rw [q5n2c3_eq,q5n2c9_eq]; decide +kernel
def q5n3 : List Nat := [257,34,12,640]
def q5n3c9 : List (List Nat) := [[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[514,260,80,160]]
theorem q5n3c9_eq : shortlistM 9 sc5 q5n3 = q5n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n3c3 : List (List Nat) := [[132,40,80,768],[132,264,80,544],[260,136,80,544],[260,520,80,160],[516,264,80,160]]
theorem q5n3c3_eq : shortlistM 3 sc5 q5n3 = q5n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n3_ok : split4 9 3 sc5 q5n3=true := by
  unfold split4; rw [q5n3c3_eq,q5n3c9_eq]; decide +kernel
def q5n4 : List Nat := [257,34,132,520]
def q5n4c9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,68,160,768],[18,68,288,640],[18,516,160,320],[18,516,288,192],[66,36,272,640],[66,260,48,640],[66,516,48,384],[66,516,272,160],[130,36,80,768],[130,68,48,768],[130,516,48,320],[130,516,80,288],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,260,48,192],[514,260,80,160]]
theorem q5n4c9_eq : shortlistM 9 sc5 q5n4 = q5n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n4c3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[12,80,288,640],[36,136,80,768],[68,40,272,640],[68,136,48,768],[260,40,80,640],[516,40,80,384],[516,40,272,192],[516,136,48,320],[516,136,80,288]]
theorem q5n4c3_eq : shortlistM 3 sc5 q5n4 = q5n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n4_ok : split4 9 3 sc5 q5n4=true := by
  unfold split4; rw [q5n4c3_eq,q5n4c9_eq]; decide +kernel
def q5n5 : List Nat := [257,34,516,136]
def q5n5c9 : List (List Nat) := [[18,36,576,384],[18,68,544,384],[66,36,272,640],[66,132,48,768],[66,132,272,544],[130,36,80,768],[130,36,272,576],[130,68,48,768],[130,68,272,544],[514,36,80,384],[514,68,48,384]]
theorem q5n5c9_eq : shortlistM 9 sc5 q5n5 = q5n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n5c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[36,264,80,640],[36,520,80,384],[68,40,272,640],[68,264,48,640],[68,520,48,384],[132,40,80,768],[132,40,272,576],[132,264,48,576],[132,264,80,544]]
theorem q5n5c3_eq : shortlistM 3 sc5 q5n5 = q5n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n5_ok : split4 9 3 sc5 q5n5=true := by
  unfold split4; rw [q5n5c3_eq,q5n5c9_eq]; decide +kernel
def q5n6 : List Nat := [257,130,12,544]
def q5n6c9 : List (List Nat) := [[18,516,160,320],[66,20,160,768],[514,20,160,320]]
theorem q5n6c9_eq : shortlistM 9 sc5 q5n6 = q5n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n6c3 : List (List Nat) := [[20,136,288,576],[20,520,160,320],[36,136,80,768],[516,136,48,320],[516,136,80,288]]
theorem q5n6c3_eq : shortlistM 3 sc5 q5n6 = q5n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n6_ok : split4 9 3 sc5 q5n6=true := by
  unfold split4; rw [q5n6c3_eq,q5n6c9_eq]; decide +kernel
def q5n7 : List Nat := [257,130,36,520]
def q5n7c9 : List (List Nat) := [[18,68,160,768],[18,68,544,384],[18,516,160,320],[34,516,80,384],[66,516,48,384],[66,516,272,160],[514,68,48,384],[514,68,272,160]]
theorem q5n7c9_eq : shortlistM 9 sc5 q5n7 = q5n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n7c3 : List (List Nat) := [[68,136,48,768],[68,136,272,544],[516,40,80,384],[516,136,48,320],[516,136,80,288]]
theorem q5n7c3_eq : shortlistM 3 sc5 q5n7 = q5n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n7_ok : split4 9 3 sc5 q5n7=true := by
  unfold split4; rw [q5n7c3_eq,q5n7c9_eq]; decide +kernel
def q5n8 : List Nat := [257,130,516,40]
def q5n8c9 : List (List Nat) := [[18,68,288,640],[18,132,288,576],[34,68,272,640],[34,132,80,768],[34,132,272,576],[66,20,288,640],[66,36,272,640],[66,132,48,768],[66,132,272,544],[514,132,80,288]]
theorem q5n8c9_eq : shortlistM 9 sc5 q5n8 = q5n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n8c3 : List (List Nat) := [[132,520,80,288]]
theorem q5n8c3_eq : shortlistM 3 sc5 q5n8 = q5n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n8_ok : split4 9 3 sc5 q5n8=true := by
  unfold split4; rw [q5n8c3_eq,q5n8c9_eq]; decide +kernel
def q5n9 : List Nat := [257,514,12,160]
def q5n9c9 : List (List Nat) := [[18,260,544,192]]
theorem q5n9c9_eq : shortlistM 9 sc5 q5n9 = q5n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n9c3 : List (List Nat) := [[20,520,288,192],[132,520,80,288],[260,136,80,544],[260,520,48,192]]
theorem q5n9c3_eq : shortlistM 3 sc5 q5n9 = q5n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n9_ok : split4 9 3 sc5 q5n9=true := by
  unfold split4; rw [q5n9c3_eq,q5n9c9_eq]; decide +kernel
def q5n10 : List Nat := [257,514,36,136]
def q5n10c9 : List (List Nat) := [[18,68,160,768],[18,68,544,384],[34,68,144,768],[34,132,80,768],[66,132,48,768],[66,132,272,544],[130,68,48,768],[130,68,272,544]]
theorem q5n10c9_eq : shortlistM 9 sc5 q5n10 = q5n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n10c3 : List (List Nat) := [[12,80,160,768],[12,80,544,384],[68,40,144,768],[68,264,144,544],[68,520,48,384],[68,520,272,160],[132,40,80,768],[132,264,80,544]]
theorem q5n10c3_eq : shortlistM 3 sc5 q5n10 = q5n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n10_ok : split4 9 3 sc5 q5n10=true := by
  unfold split4; rw [q5n10c3_eq,q5n10c9_eq]; decide +kernel
def q5n11 : List Nat := [257,514,132,40]
def q5n11c9 : List (List Nat) := [[18,68,160,768],[18,68,288,640],[34,68,144,768],[34,68,272,640],[34,260,80,640],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,260,48,640],[66,516,144,288],[66,516,272,160],[130,36,80,768],[130,68,48,768],[130,516,80,288]]
theorem q5n11c9_eq : shortlistM 9 sc5 q5n11 = q5n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n11c3 : List (List Nat) := [[12,80,160,768],[12,80,288,640],[36,136,80,768],[68,136,48,768],[516,136,80,288]]
theorem q5n11c3_eq : shortlistM 3 sc5 q5n11 = q5n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n11_ok : split4 9 3 sc5 q5n11=true := by
  unfold split4; rw [q5n11c3_eq,q5n11c9_eq]; decide +kernel
def q5n12 : List Nat := [513,10,36,384]
def q5n12c9 : List (List Nat) := [[18,68,160,768],[18,516,160,320],[34,68,144,768],[34,516,144,320],[66,20,160,768],[66,516,144,288],[66,516,272,160],[130,516,80,288],[514,20,160,320],[514,68,144,288],[514,68,272,160]]
theorem q5n12c9_eq : shortlistM 9 sc5 q5n12 = q5n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n12c3 : List (List Nat) := [[20,520,160,320],[68,520,144,288],[68,520,272,160],[516,136,80,288],[516,264,80,160]]
theorem q5n12c3_eq : shortlistM 3 sc5 q5n12 = q5n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n12_ok : split4 9 3 sc5 q5n12=true := by
  unfold split4; rw [q5n12c3_eq,q5n12c9_eq]; decide +kernel
def q5n13 : List Nat := [513,10,132,288]
def q5n13c9 : List (List Nat) := [[18,68,160,768],[18,516,160,320],[66,20,160,768],[66,516,272,160],[130,36,80,768],[130,68,48,768],[130,516,48,320],[514,20,160,320],[514,68,272,160]]
theorem q5n13c9_eq : shortlistM 9 sc5 q5n13 = q5n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n13c3 : List (List Nat) := [[12,80,160,768]]
theorem q5n13c3_eq : shortlistM 3 sc5 q5n13 = q5n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n13_ok : split4 9 3 sc5 q5n13=true := by
  unfold split4; rw [q5n13c3_eq,q5n13c9_eq]; decide +kernel
def q5n14 : List Nat := [513,10,260,160]
def q5n14c9 : List (List Nat) := [[66,20,288,640],[514,20,288,192]]
theorem q5n14c9_eq : shortlistM 9 sc5 q5n14 = q5n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n14c3 : List (List Nat) := [[12,80,288,640],[20,520,288,192]]
theorem q5n14c3_eq : shortlistM 3 sc5 q5n14 = q5n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n14_ok : split4 9 3 sc5 q5n14=true := by
  unfold split4; rw [q5n14c3_eq,q5n14c9_eq]; decide +kernel
def q5n15 : List Nat := [513,34,12,384]
def q5n15c9 : List (List Nat) := [[18,36,192,768],[18,68,160,768],[18,132,288,576],[18,260,160,576],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,516,272,160],[514,20,160,320],[514,20,288,192],[514,36,272,192],[514,68,272,160],[514,132,80,288],[514,260,80,160]]
theorem q5n15c9_eq : shortlistM 9 sc5 q5n15 = q5n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n15c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[20,520,160,320],[20,520,288,192],[36,136,80,768],[36,136,272,576],[36,520,272,192],[68,520,272,160],[132,520,80,288],[260,520,80,160],[516,136,80,288],[516,264,80,160]]
theorem q5n15c3_eq : shortlistM 3 sc5 q5n15 = q5n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n15_ok : split4 9 3 sc5 q5n15=true := by
  unfold split4; rw [q5n15c3_eq,q5n15c9_eq]; decide +kernel
def q5n16 : List Nat := [513,34,132,264]
def q5n16c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,260,48,640],[66,516,48,384],[66,516,144,288],[514,36,80,384],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q5n16c9_eq : shortlistM 9 sc5 q5n16 = q5n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n16c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[20,40,320,640],[36,136,80,768],[68,40,144,768],[68,40,272,640],[68,136,48,768],[260,40,80,640],[516,40,80,384],[516,40,144,320],[516,136,48,320],[516,136,80,288]]
theorem q5n16c3_eq : shortlistM 3 sc5 q5n16 = q5n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n16_ok : split4 9 3 sc5 q5n16=true := by
  unfold split4; rw [q5n16c3_eq,q5n16c9_eq]; decide +kernel
def q5n17 : List Nat := [513,34,260,136]
def q5n17c9 : List (List Nat) := [[18,36,192,768],[18,36,576,384],[18,68,160,768],[18,68,544,384],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160]]
theorem q5n17c9_eq : shortlistM 9 sc5 q5n17 = q5n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n17c3 : List (List Nat) := [[12,48,192,768],[12,48,576,384],[12,80,160,768],[12,80,544,384],[12,272,160,576],[12,272,544,192],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,264,48,576],[132,264,80,544]]
theorem q5n17c3_eq : shortlistM 3 sc5 q5n17 = q5n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n17_ok : split4 9 3 sc5 q5n17=true := by
  unfold split4; rw [q5n17c3_eq,q5n17c9_eq]; decide +kernel
def q5n18 : List Nat := [513,130,12,288]
def q5n18c9 : List (List Nat) := [[18,68,160,768],[18,132,544,320],[18,516,160,320],[34,132,80,768],[34,132,272,576],[66,20,160,768],[66,132,48,768],[66,132,272,544],[66,516,272,160],[514,20,160,320],[514,68,272,160],[514,132,48,320]]
theorem q5n18c9_eq : shortlistM 9 sc5 q5n18 = q5n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n18c3 : List (List Nat) := [[20,520,160,320],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,520,48,320]]
theorem q5n18c3_eq : shortlistM 3 sc5 q5n18 = q5n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n18_ok : split4 9 3 sc5 q5n18=true := by
  unfold split4; rw [q5n18c3_eq,q5n18c9_eq]; decide +kernel
def q5n19 : List Nat := [513,130,36,264]
def q5n19c9 : List (List Nat) := [[18,68,544,384],[34,68,144,768],[34,516,80,384],[34,516,144,320],[66,20,544,384],[66,516,48,384],[66,516,144,288],[514,68,48,384],[514,68,144,288]]
theorem q5n19c9_eq : shortlistM 9 sc5 q5n19 = q5n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n19c3 : List (List Nat) := [[20,136,544,320],[68,40,144,768],[68,136,48,768],[68,136,272,544],[68,520,48,384],[68,520,144,288],[516,40,80,384],[516,40,144,320],[516,136,48,320],[516,136,80,288]]
theorem q5n19c3_eq : shortlistM 3 sc5 q5n19 = q5n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n19_ok : split4 9 3 sc5 q5n19=true := by
  unfold split4; rw [q5n19c3_eq,q5n19c9_eq]; decide +kernel
def q5n20 : List Nat := [513,130,260,40]
def q5n20c9 : List (List Nat) := [[18,68,160,768],[18,68,288,640],[18,132,288,576],[34,68,144,768],[34,68,272,640],[34,132,80,768],[34,132,272,576],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,36,272,640],[66,132,48,768],[66,132,272,544],[66,516,144,288],[66,516,272,160],[514,68,144,288],[514,68,272,160],[514,132,80,288]]
theorem q5n20c9_eq : shortlistM 9 sc5 q5n20 = q5n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac9_eq]; decide +kernel
def q5n20c3 : List (List Nat) := [[68,520,144,288],[68,520,272,160],[132,520,80,288]]
theorem q5n20c3_eq : shortlistM 3 sc5 q5n20 = q5n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q5fuse, q5ac3_eq]; decide +kernel
theorem q5n20_ok : split4 9 3 sc5 q5n20=true := by
  unfold split4; rw [q5n20c3_eq,q5n20c9_eq]; decide +kernel
theorem q5neighbors : (okMatch 4 (domain 80)).filter (looseApart sc5) = [q5n0,q5n1,q5n2,q5n3,q5n4,q5n5,q5n6,q5n7,q5n8,q5n9,q5n10,q5n11,q5n12,q5n13,q5n14,q5n15,q5n16,q5n17,q5n18,q5n19,q5n20] := by rw [opts80_eq]; decide +kernel
theorem q5ok : checkFirst4 9 80 3 sc5=true := by
  unfold checkFirst4; rw [q5neighbors]; simp only [List.all_cons,List.all_nil,q5n0_ok,q5n1_ok,q5n2_ok,q5n3_ok,q5n4_ok,q5n5_ok,q5n6_ok,q5n7_ok,q5n8_ok,q5n9_ok,q5n10_ok,q5n11_ok,q5n12_ok,q5n13_ok,q5n14_ok,q5n15_ok,q5n16_ok,q5n17_ok,q5n18_ok,q5n19_ok,q5n20_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
