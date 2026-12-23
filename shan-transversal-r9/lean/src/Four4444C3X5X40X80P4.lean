import Four4444C3X5X40X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc4 : List Nat := [129,258,20,576]
def q4ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,544,320],[12,272,544,192],[12,528,160,320],[12,528,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,80,768],[36,136,528,320],[36,264,80,640],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,528,320],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q4ac3_eq : (opts3.filter (looseApart sc4)) = q4ac3 := by decide +kernel
def q4ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,272,544,192],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,72,528,384],[34,136,80,768],[34,136,528,320],[34,264,80,640],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,272,544],[130,72,528,288],[130,264,80,544],[130,520,48,320],[130,520,80,288],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q4ac5_eq : (opts5.filter (looseApart sc4)) = q4ac5 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [257,10,36,640]
def q4n0c3 : List (List Nat) := [[132,40,528,320],[132,72,272,544],[132,72,528,288],[132,520,48,320],[132,520,80,288],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,520,80,160],[516,40,144,320],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q4n0c3_eq : shortlistM 3 sc4 q4n0 = q4n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n0c5 : List (List Nat) := [[18,136,544,320],[18,520,160,320],[34,136,528,320],[34,520,144,320],[66,136,272,544],[66,136,528,288],[66,520,144,288],[66,520,272,160],[514,40,144,320],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q4n0c5_eq : shortlistM 5 sc4 q4n0 = q4n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n0_ok : split4 5 3 sc4 q4n0=true := by
  unfold split4; rw [q4n0c3_eq,q4n0c5_eq]; decide +kernel
def q4n1 : List Nat := [257,10,132,544]
def q4n1c3 : List (List Nat) := [[516,40,144,320],[516,72,272,160],[516,136,48,320],[516,264,80,160]]
theorem q4n1c3_eq : shortlistM 3 sc4 q4n1 = q4n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n1c5 : List (List Nat) := [[514,40,144,320],[514,72,272,160],[514,136,48,320],[514,264,80,160]]
theorem q4n1c5_eq : shortlistM 5 sc4 q4n1 = q4n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n1_ok : split4 5 3 sc4 q4n1=true := by
  unfold split4; rw [q4n1c3_eq,q4n1c5_eq]; decide +kernel
def q4n2 : List Nat := [257,10,516,160]
def q4n2c3 : List (List Nat) := [[132,40,528,320],[132,72,528,288],[132,520,48,320],[132,520,80,288]]
theorem q4n2c3_eq : shortlistM 3 sc4 q4n2 = q4n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n2c5 : List (List Nat) := [[130,40,528,320],[130,72,528,288],[130,520,48,320],[130,520,80,288]]
theorem q4n2c5_eq : shortlistM 5 sc4 q4n2 = q4n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n2_ok : split4 5 3 sc4 q4n2=true := by
  unfold split4; rw [q4n2c3_eq,q4n2c5_eq]; decide +kernel
def q4n3 : List Nat := [257,34,12,640]
def q4n3c3 : List (List Nat) := [[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q4n3c3_eq : shortlistM 3 sc4 q4n3 = q4n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n3c5 : List (List Nat) := [[18,40,192,768],[18,72,160,768],[18,136,544,320],[18,520,160,320],[18,520,288,192],[66,136,48,768],[66,136,272,544],[66,520,272,160],[130,40,80,768],[130,72,48,768],[130,72,272,544],[130,520,48,320],[130,520,80,288],[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q4n3c5_eq : shortlistM 5 sc4 q4n3 = q4n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n3_ok : split4 5 3 sc4 q4n3=true := by
  unfold split4; rw [q4n3c3_eq,q4n3c5_eq]; decide +kernel
def q4n4 : List Nat := [257,34,132,520]
def q4n4c3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[36,72,272,640],[36,136,80,768],[36,264,80,640],[68,40,272,640],[68,136,48,768],[68,264,48,640],[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q4n4c3_eq : shortlistM 3 sc4 q4n4 = q4n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n4c5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,80,160,768],[18,40,192,768],[18,40,320,640],[18,72,160,768],[66,40,272,640],[66,136,48,768],[66,264,48,640],[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q4n4c5_eq : shortlistM 5 sc4 q4n4 = q4n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n4_ok : split4 5 3 sc4 q4n4=true := by
  unfold split4; rw [q4n4c3_eq,q4n4c5_eq]; decide +kernel
def q4n5 : List Nat := [257,34,516,136]
def q4n5c3 : List (List Nat) := [[36,264,80,640]]
theorem q4n5c3_eq : shortlistM 3 sc4 q4n5 = q4n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n5c5 : List (List Nat) := [[18,40,320,640],[130,264,80,544]]
theorem q4n5c5_eq : shortlistM 5 sc4 q4n5 = q4n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n5_ok : split4 5 3 sc4 q4n5=true := by
  unfold split4; rw [q4n5c3_eq,q4n5c5_eq]; decide +kernel
def q4n6 : List Nat := [257,130,12,544]
def q4n6c3 : List (List Nat) := [[516,40,80,384],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q4n6c3_eq : shortlistM 3 sc4 q4n6 = q4n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n6c5 : List (List Nat) := [[514,40,80,384],[514,72,48,384],[514,72,272,160],[514,136,48,320]]
theorem q4n6c5_eq : shortlistM 5 sc4 q4n6 = q4n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n6_ok : split4 5 3 sc4 q4n6=true := by
  unfold split4; rw [q4n6c3_eq,q4n6c5_eq]; decide +kernel
def q4n7 : List Nat := [257,130,36,520]
def q4n7c3 : List (List Nat) := [[12,528,160,320],[68,136,272,544],[516,72,272,160],[516,136,48,320]]
theorem q4n7c3_eq : shortlistM 3 sc4 q4n7 = q4n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n7c5 : List (List Nat) := [[10,528,160,320],[18,136,544,320],[34,136,528,320],[66,136,272,544],[514,72,272,160],[514,136,48,320]]
theorem q4n7c5_eq : shortlistM 5 sc4 q4n7 = q4n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n7_ok : split4 5 3 sc4 q4n7=true := by
  unfold split4; rw [q4n7c3_eq,q4n7c5_eq]; decide +kernel
def q4n8 : List Nat := [257,130,516,40]
def q4n8c3 : List (List Nat) := [[12,48,320,640]]
theorem q4n8c3_eq : shortlistM 3 sc4 q4n8 = q4n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n8c5 : List (List Nat) := [[10,48,320,640]]
theorem q4n8c5_eq : shortlistM 5 sc4 q4n8 = q4n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n8_ok : split4 5 3 sc4 q4n8=true := by
  unfold split4; rw [q4n8c3_eq,q4n8c5_eq]; decide +kernel
def q4n9 : List Nat := [257,514,12,160]
def q4n9c3 : List (List Nat) := [[132,40,80,768],[132,72,48,768],[132,520,48,320],[132,520,80,288]]
theorem q4n9c3_eq : shortlistM 3 sc4 q4n9 = q4n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n9c5 : List (List Nat) := [[10,48,192,768],[18,40,192,768],[18,520,288,192],[130,40,80,768],[130,72,48,768],[130,520,48,320],[130,520,80,288]]
theorem q4n9c5_eq : shortlistM 5 sc4 q4n9 = q4n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n9_ok : split4 5 3 sc4 q4n9=true := by
  unfold split4; rw [q4n9c3_eq,q4n9c5_eq]; decide +kernel
def q4n10 : List Nat := [257,514,36,136]
def q4n10c3 : List (List Nat) := [[12,144,544,320],[260,72,144,544],[260,520,80,160]]
theorem q4n10c3_eq : shortlistM 3 sc4 q4n10 = q4n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n10c5 : List (List Nat) := [[10,144,544,320],[18,520,160,320],[34,520,144,320]]
theorem q4n10c5_eq : shortlistM 5 sc4 q4n10 = q4n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n10_ok : split4 5 3 sc4 q4n10=true := by
  unfold split4; rw [q4n10c3_eq,q4n10c5_eq]; decide +kernel
def q4n11 : List Nat := [257,514,132,40]
def q4n11c3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,80,160,768],[260,72,48,640]]
theorem q4n11c3_eq : shortlistM 3 sc4 q4n11 = q4n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n11c5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,80,160,768],[18,72,160,768],[130,72,48,768]]
theorem q4n11c5_eq : shortlistM 5 sc4 q4n11 = q4n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n11_ok : split4 5 3 sc4 q4n11=true := by
  unfold split4; rw [q4n11c3_eq,q4n11c5_eq]; decide +kernel
def q4n12 : List Nat := [513,10,36,384]
def q4n12c3 : List (List Nat) := [[12,144,544,320],[12,528,160,320],[68,136,272,544],[68,136,528,288],[68,264,144,544],[68,264,528,160],[132,72,272,544],[132,72,528,288],[132,264,80,544],[260,72,144,544],[260,72,528,160],[260,136,80,544],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,264,80,160]]
theorem q4n12c3_eq : shortlistM 3 sc4 q4n12 = q4n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n12c5 : List (List Nat) := [[18,136,544,320],[66,136,272,544],[66,136,528,288],[66,264,144,544],[66,264,528,160]]
theorem q4n12c5_eq : shortlistM 5 sc4 q4n12 = q4n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n12_ok : split4 5 3 sc4 q4n12=true := by
  unfold split4; rw [q4n12c3_eq,q4n12c5_eq]; decide +kernel
def q4n13 : List Nat := [513,10,132,288]
def q4n13c3 : List (List Nat) := [[516,40,272,192],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q4n13c3_eq : shortlistM 3 sc4 q4n13 = q4n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n13c5 : List (List Nat) := [[514,40,272,192],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q4n13c5_eq : shortlistM 5 sc4 q4n13 = q4n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n13_ok : split4 5 3 sc4 q4n13=true := by
  unfold split4; rw [q4n13c3_eq,q4n13c5_eq]; decide +kernel
def q4n14 : List Nat := [513,10,260,160]
def q4n14c3 : List (List Nat) := [[12,144,544,320],[12,528,288,192],[36,136,528,320],[36,520,144,320],[132,40,528,320],[132,72,528,288],[132,520,48,320],[132,520,80,288]]
theorem q4n14c3_eq : shortlistM 3 sc4 q4n14 = q4n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n14c5 : List (List Nat) := [[18,136,544,320],[18,520,288,192],[66,136,528,288],[66,520,144,288],[514,40,144,320],[514,72,144,288],[514,136,48,320],[514,136,80,288]]
theorem q4n14c5_eq : shortlistM 5 sc4 q4n14 = q4n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n14_ok : split4 5 3 sc4 q4n14=true := by
  unfold split4; rw [q4n14c3_eq,q4n14c5_eq]; decide +kernel
def q4n15 : List Nat := [513,34,12,384]
def q4n15c3 : List (List Nat) := [[68,136,272,544],[516,72,272,160],[516,136,80,288],[516,264,80,160]]
theorem q4n15c3_eq : shortlistM 3 sc4 q4n15 = q4n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n15c5 : List (List Nat) := [[18,72,160,768],[18,136,544,320],[18,264,544,192],[66,136,272,544],[130,72,272,544],[130,264,80,544]]
theorem q4n15c5_eq : shortlistM 5 sc4 q4n15 = q4n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n15_ok : split4 5 3 sc4 q4n15=true := by
  unfold split4; rw [q4n15c3_eq,q4n15c5_eq]; decide +kernel
def q4n16 : List Nat := [513,34,132,264]
def q4n16c3 : List (List Nat) := [[36,136,80,768],[516,40,272,192]]
theorem q4n16c3_eq : shortlistM 3 sc4 q4n16 = q4n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n16c5 : List (List Nat) := [[18,40,192,768]]
theorem q4n16c5_eq : shortlistM 5 sc4 q4n16 = q4n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n16_ok : split4 5 3 sc4 q4n16=true := by
  unfold split4; rw [q4n16c3_eq,q4n16c5_eq]; decide +kernel
def q4n17 : List Nat := [513,34,260,136]
def q4n17c3 : List (List Nat) := [[12,144,544,320],[36,264,80,640],[36,520,144,320],[68,264,144,544]]
theorem q4n17c3_eq : shortlistM 3 sc4 q4n17 = q4n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n17c5 : List (List Nat) := [[10,144,544,320],[18,40,320,640],[18,264,544,192],[66,264,144,544]]
theorem q4n17c5_eq : shortlistM 5 sc4 q4n17 = q4n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n17_ok : split4 5 3 sc4 q4n17=true := by
  unfold split4; rw [q4n17c3_eq,q4n17c5_eq]; decide +kernel
def q4n18 : List Nat := [513,130,12,288]
def q4n18c3 : List (List Nat) := [[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160]]
theorem q4n18c3_eq : shortlistM 3 sc4 q4n18 = q4n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n18c5 : List (List Nat) := [[10,80,544,384],[10,272,544,192],[18,72,544,384],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160]]
theorem q4n18c5_eq : shortlistM 5 sc4 q4n18 = q4n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n18_ok : split4 5 3 sc4 q4n18=true := by
  unfold split4; rw [q4n18c3_eq,q4n18c5_eq]; decide +kernel
def q4n19 : List Nat := [513,130,36,264]
def q4n19c3 : List (List Nat) := [[68,136,272,544],[132,40,528,320],[132,72,272,544]]
theorem q4n19c3_eq : shortlistM 3 sc4 q4n19 = q4n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n19c5 : List (List Nat) := [[18,136,544,320],[34,136,528,320],[66,136,272,544]]
theorem q4n19c5_eq : shortlistM 5 sc4 q4n19 = q4n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n19_ok : split4 5 3 sc4 q4n19=true := by
  unfold split4; rw [q4n19c3_eq,q4n19c5_eq]; decide +kernel
def q4n20 : List Nat := [513,130,260,40]
def q4n20c3 : List (List Nat) := [[12,48,320,640],[516,136,48,320]]
theorem q4n20c3_eq : shortlistM 3 sc4 q4n20 = q4n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac3_eq]; decide +kernel
def q4n20c5 : List (List Nat) := [[10,48,320,640],[18,136,544,320],[514,136,48,320]]
theorem q4n20c5_eq : shortlistM 5 sc4 q4n20 = q4n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac5_eq]; decide +kernel
theorem q4n20_ok : split4 5 3 sc4 q4n20=true := by
  unfold split4; rw [q4n20c3_eq,q4n20c5_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 80)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20] := by rw [opts80_eq]; decide +kernel
theorem q4ok : checkFirst4 5 80 3 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
