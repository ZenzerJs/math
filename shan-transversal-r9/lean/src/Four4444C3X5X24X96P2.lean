import Four4444C3X5X24X96Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc2 : List Nat := [129,66,36,768]
def q2ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,320,640],[20,40,576,384],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[68,40,272,640],[68,40,528,384],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
def q2ac5 : List (List Nat) := [[10,48,320,640],[10,48,576,384],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[10,528,160,320],[10,528,288,192],[18,40,320,640],[18,40,576,384],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,272,640],[34,72,528,384],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,144,576],[34,264,528,192],[34,520,80,384],[34,520,144,320],[34,520,272,192],[130,40,272,576],[130,40,528,320],[130,72,272,544],[130,72,528,288],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q2ac5_eq : (opts5.filter (looseApart sc2)) = q2ac5 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [257,10,20,640]
def q2n0c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,272,160,576],[12,272,544,192],[68,40,528,384],[68,264,528,160],[68,520,48,384],[68,520,272,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n0c5 : List (List Nat) := [[18,40,576,384],[18,72,544,384],[18,264,160,576],[18,264,544,192],[34,72,528,384],[34,264,528,192],[34,520,80,384],[34,520,272,192],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q2n0c5_eq : shortlistM 5 sc2 q2n0 = q2n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n0_ok : split4 5 3 sc2 q2n0=true := by
  unfold split4; rw [q2n0c3_eq,q2n0c5_eq]; decide +kernel
def q2n1 : List Nat := [257,10,132,528]
def q2n1c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,272,160,576],[68,40,272,640],[68,264,48,640],[68,520,48,384],[68,520,272,160],[260,40,80,640],[260,72,48,640],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n1c5 : List (List Nat) := [[130,40,272,576],[130,264,48,576],[130,520,48,320],[258,40,80,640],[258,72,48,640],[258,136,48,576],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q2n1c5_eq : shortlistM 5 sc2 q2n1 = q2n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n1_ok : split4 5 3 sc2 q2n1=true := by
  unfold split4; rw [q2n1c3_eq,q2n1c5_eq]; decide +kernel
def q2n2 : List Nat := [257,10,516,144]
def q2n2c3 : List (List Nat) := [[68,136,272,544],[68,264,48,640],[260,136,48,576],[260,136,80,544],[260,520,48,192]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n2c5 : List (List Nat) := [[18,136,544,320],[18,264,544,192],[34,136,272,576],[34,136,528,320],[34,264,80,640],[34,264,528,192],[34,520,272,192],[130,264,48,576],[130,264,80,544],[130,520,48,320],[258,136,48,576],[258,136,80,544],[258,520,48,192],[514,136,48,320],[514,264,48,192]]
theorem q2n2c5_eq : shortlistM 5 sc2 q2n2 = q2n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n2_ok : split4 5 3 sc2 q2n2=true := by
  unfold split4; rw [q2n2c3_eq,q2n2c5_eq]; decide +kernel
def q2n3 : List Nat := [257,18,12,640]
def q2n3c3 : List (List Nat) := [[20,40,576,384],[20,72,544,384],[20,264,160,576],[20,264,544,192],[68,40,528,384],[68,264,528,160],[68,520,48,384],[68,520,272,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n3c5 : List (List Nat) := [[10,48,576,384],[10,80,544,384],[10,272,160,576],[10,272,544,192],[34,72,528,384],[34,264,528,192],[34,520,80,384],[34,520,272,192],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q2n3c5_eq : shortlistM 5 sc2 q2n3 = q2n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n3_ok : split4 5 3 sc2 q2n3=true := by
  unfold split4; rw [q2n3c3_eq,q2n3c5_eq]; decide +kernel
def q2n4 : List Nat := [257,18,132,520]
def q2n4c3 : List (List Nat) := [[20,40,320,640],[20,40,576,384],[20,264,160,576],[68,40,272,640],[68,40,528,384],[68,264,48,640],[68,264,528,160],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,528,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n4c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,264,48,576],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,528,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q2n4c5_eq : shortlistM 5 sc2 q2n4 = q2n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n4_ok : split4 5 3 sc2 q2n4=true := by
  unfold split4; rw [q2n4c3_eq,q2n4c5_eq]; decide +kernel
def q2n5 : List Nat := [257,18,516,136]
def q2n5c3 : List (List Nat) := [[68,40,272,640],[68,264,144,544],[260,40,144,576],[260,40,528,192],[260,72,144,544]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n5c5 : List (List Nat) := [[10,144,544,320],[10,272,544,192],[34,72,272,640],[34,264,144,576],[34,264,528,192],[34,520,144,320],[34,520,272,192],[130,40,272,576],[130,40,528,320],[130,72,272,544],[258,40,144,576],[258,40,528,192],[258,72,144,544],[514,40,144,320],[514,40,272,192]]
theorem q2n5c5_eq : shortlistM 5 sc2 q2n5 = q2n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n5_ok : split4 5 3 sc2 q2n5=true := by
  unfold split4; rw [q2n5c3_eq,q2n5c5_eq]; decide +kernel
def q2n6 : List Nat := [257,130,12,528]
def q2n6c3 : List (List Nat) := [[132,72,272,544],[132,264,80,544],[132,520,80,288],[260,40,80,640],[260,72,48,640],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,272,160],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n6c5 : List (List Nat) := [[10,80,288,640],[10,80,544,384],[10,272,544,192],[34,72,272,640],[34,264,80,640],[34,520,80,384],[34,520,272,192],[258,40,80,640],[258,72,48,640],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,272,160],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q2n6c5_eq : shortlistM 5 sc2 q2n6 = q2n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n6_ok : split4 5 3 sc2 q2n6=true := by
  unfold split4; rw [q2n6c3_eq,q2n6c5_eq]; decide +kernel
def q2n7 : List Nat := [257,130,20,520]
def q2n7c3 : List (List Nat) := [[132,72,272,544],[132,72,528,288],[132,264,80,544],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n7c5 : List (List Nat) := [[18,72,288,640],[18,72,544,384],[18,264,544,192],[34,72,272,640],[34,72,528,384],[34,264,80,640],[34,264,528,192],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,264,48,192],[514,264,80,160]]
theorem q2n7c5_eq : shortlistM 5 sc2 q2n7 = q2n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n7_ok : split4 5 3 sc2 q2n7=true := by
  unfold split4; rw [q2n7c3_eq,q2n7c5_eq]; decide +kernel
def q2n8 : List Nat := [257,514,12,144]
def q2n8c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,528,160],[68,520,272,160],[132,264,48,576],[132,264,80,544],[132,520,80,288],[260,136,48,576],[260,136,80,544],[260,520,80,160],[516,136,80,288],[516,264,80,160]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n8c5 : List (List Nat) := [[34,136,272,576],[34,264,80,640],[258,136,48,576],[258,136,80,544],[258,520,80,160]]
theorem q2n8c5_eq : shortlistM 5 sc2 q2n8 = q2n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n8_ok : split4 5 3 sc2 q2n8=true := by
  unfold split4; rw [q2n8c3_eq,q2n8c5_eq]; decide +kernel
def q2n9 : List Nat := [257,514,20,136]
def q2n9c3 : List (List Nat) := [[12,144,288,576],[12,272,160,576],[68,40,272,640],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,72,272,544],[132,72,528,288],[260,40,144,576],[260,72,144,544],[260,72,528,160],[516,72,144,288],[516,72,272,160]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n9c5 : List (List Nat) := [[34,72,272,640],[34,264,144,576],[258,40,144,576],[258,72,144,544],[258,72,528,160]]
theorem q2n9c5_eq : shortlistM 5 sc2 q2n9 = q2n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n9_ok : split4 5 3 sc2 q2n9=true := by
  unfold split4; rw [q2n9c3_eq,q2n9c5_eq]; decide +kernel
def q2n10 : List Nat := [513,10,20,384]
def q2n10c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,528,160,320],[12,528,288,192],[68,40,272,640],[68,264,48,640],[68,264,528,160],[68,520,272,160],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,520,48,192],[260,520,80,160]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n10c5 : List (List Nat) := [[18,40,320,640],[18,72,288,640],[18,520,160,320],[18,520,288,192],[34,72,272,640],[34,264,80,640],[34,264,528,192],[34,520,272,192],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,520,48,192],[258,520,80,160]]
theorem q2n10c5_eq : shortlistM 5 sc2 q2n10 = q2n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n10_ok : split4 5 3 sc2 q2n10=true := by
  unfold split4; rw [q2n10c3_eq,q2n10c5_eq]; decide +kernel
def q2n11 : List Nat := [513,10,132,272]
def q2n11c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,528,160,320],[68,40,528,384],[68,264,48,640],[68,264,528,160],[68,520,48,384],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,72,48,384],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n11c5 : List (List Nat) := [[130,40,528,320],[130,264,48,576],[130,520,48,320],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,136,48,576],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,72,48,384],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q2n11c5_eq : shortlistM 5 sc2 q2n11 = q2n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n11_ok : split4 5 3 sc2 q2n11=true := by
  unfold split4; rw [q2n11c3_eq,q2n11c5_eq]; decide +kernel
def q2n12 : List Nat := [513,10,260,144]
def q2n12c3 : List (List Nat) := [[68,136,528,288],[68,520,48,384],[516,136,48,320],[516,136,80,288],[516,264,48,192]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n12c5 : List (List Nat) := [[18,136,288,576],[18,520,288,192],[34,136,272,576],[34,136,528,320],[34,264,528,192],[34,520,80,384],[34,520,272,192],[130,264,48,576],[130,520,48,320],[130,520,80,288],[258,136,48,576],[258,520,48,192],[514,136,48,320],[514,136,80,288],[514,264,48,192]]
theorem q2n12c5_eq : shortlistM 5 sc2 q2n12 = q2n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n12_ok : split4 5 3 sc2 q2n12=true := by
  unfold split4; rw [q2n12c3_eq,q2n12c5_eq]; decide +kernel
def q2n13 : List Nat := [513,18,12,384]
def q2n13c3 : List (List Nat) := [[20,40,320,640],[20,72,288,640],[20,520,160,320],[20,520,288,192],[68,40,272,640],[68,264,48,640],[68,264,528,160],[68,520,272,160],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,520,48,192],[260,520,80,160]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n13c5 : List (List Nat) := [[10,48,320,640],[10,80,288,640],[10,528,160,320],[10,528,288,192],[34,72,272,640],[34,264,80,640],[34,264,528,192],[34,520,272,192],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,520,48,192],[258,520,80,160]]
theorem q2n13c5_eq : shortlistM 5 sc2 q2n13 = q2n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n13_ok : split4 5 3 sc2 q2n13=true := by
  unfold split4; rw [q2n13c3_eq,q2n13c5_eq]; decide +kernel
def q2n14 : List Nat := [513,18,132,264]
def q2n14c3 : List (List Nat) := [[20,40,320,640],[20,40,576,384],[20,520,160,320],[68,40,272,640],[68,40,528,384],[68,520,48,384],[68,520,272,160],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,272,160]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n14c5 : List (List Nat) := [[130,40,272,576],[130,40,528,320],[130,520,48,320],[258,40,80,640],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,272,160]]
theorem q2n14c5_eq : shortlistM 5 sc2 q2n14 = q2n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n14_ok : split4 5 3 sc2 q2n14=true := by
  unfold split4; rw [q2n14c3_eq,q2n14c5_eq]; decide +kernel
def q2n15 : List Nat := [513,18,260,136]
def q2n15c3 : List (List Nat) := [[68,40,528,384],[68,520,144,288],[516,40,144,320],[516,40,272,192],[516,72,144,288]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n15c5 : List (List Nat) := [[10,144,288,576],[10,528,288,192],[34,72,528,384],[34,264,144,576],[34,264,528,192],[34,520,144,320],[34,520,272,192],[130,40,272,576],[130,40,528,320],[130,72,528,288],[258,40,144,576],[258,40,528,192],[514,40,144,320],[514,40,272,192],[514,72,144,288]]
theorem q2n15c5_eq : shortlistM 5 sc2 q2n15 = q2n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n15_ok : split4 5 3 sc2 q2n15=true := by
  unfold split4; rw [q2n15c3_eq,q2n15c5_eq]; decide +kernel
def q2n16 : List Nat := [513,130,12,272]
def q2n16c3 : List (List Nat) := [[132,72,528,288],[132,264,80,544],[132,520,80,288],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,528,160],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,72,48,384],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n16c5 : List (List Nat) := [[10,80,288,640],[10,80,544,384],[10,528,288,192],[34,72,528,384],[34,264,80,640],[34,264,528,192],[34,520,80,384],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,72,48,384],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q2n16c5_eq : shortlistM 5 sc2 q2n16 = q2n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n16_ok : split4 5 3 sc2 q2n16=true := by
  unfold split4; rw [q2n16c3_eq,q2n16c5_eq]; decide +kernel
def q2n17 : List Nat := [513,130,20,264]
def q2n17c3 : List (List Nat) := [[132,72,272,544],[132,72,528,288],[132,520,80,288],[260,40,80,640],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160]]
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n17c5 : List (List Nat) := [[18,72,288,640],[18,72,544,384],[18,520,288,192],[34,72,272,640],[34,72,528,384],[34,520,80,384],[34,520,272,192],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160]]
theorem q2n17c5_eq : shortlistM 5 sc2 q2n17 = q2n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n17_ok : split4 5 3 sc2 q2n17=true := by
  unfold split4; rw [q2n17c3_eq,q2n17c5_eq]; decide +kernel
def q2n18 : List Nat := [513,258,12,144]
def q2n18c3 : List (List Nat) := [[20,136,544,320],[20,520,160,320],[68,136,272,544],[68,136,528,288],[68,264,528,160],[68,520,48,384],[68,520,272,160],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,136,80,544],[260,520,80,160],[516,136,48,320],[516,136,80,288],[516,264,80,160]]
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n18c5 : List (List Nat) := [[34,136,528,320],[34,520,80,384],[514,136,48,320],[514,136,80,288],[514,264,80,160]]
theorem q2n18c5_eq : shortlistM 5 sc2 q2n18 = q2n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n18_ok : split4 5 3 sc2 q2n18=true := by
  unfold split4; rw [q2n18c3_eq,q2n18c5_eq]; decide +kernel
def q2n19 : List Nat := [513,258,20,136]
def q2n19c3 : List (List Nat) := [[12,144,544,320],[12,528,160,320],[68,40,528,384],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,40,528,320],[132,72,272,544],[132,72,528,288],[260,72,144,544],[260,72,528,160],[516,40,144,320],[516,72,144,288],[516,72,272,160]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
def q2n19c5 : List (List Nat) := [[34,72,528,384],[34,520,144,320],[514,40,144,320],[514,72,144,288],[514,72,272,160]]
theorem q2n19c5_eq : shortlistM 5 sc2 q2n19 = q2n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac5_eq]; decide +kernel
theorem q2n19_ok : split4 5 3 sc2 q2n19=true := by
  unfold split4; rw [q2n19c3_eq,q2n19c5_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 96)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19] := by rw [opts96_eq]; decide +kernel
theorem q2ok : checkFirst4 5 96 3 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X24X96
