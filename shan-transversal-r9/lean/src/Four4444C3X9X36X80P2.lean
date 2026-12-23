import Four4444C3X9X36X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc2 : List Nat := [129,18,72,768]
def q2ac9 : List (List Nat) := [[34,20,320,640],[34,20,576,384],[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[66,20,288,640],[66,20,544,384],[66,36,272,640],[66,36,528,384],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q2ac9_eq : (opts9.filter (looseApart sc2)) = q2ac9 := by decide +kernel
def q2ac3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,320,640],[20,40,576,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,264,528,192],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,272,640],[68,40,528,384],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,40,528,192],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q2ac3_eq : (opts3.filter (looseApart sc2)) = q2ac3 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [257,10,36,640]
def q2n0c9 : List (List Nat) := [[34,68,528,384],[34,516,80,384],[258,68,528,160],[258,516,80,160]]
theorem q2n0c9_eq : shortlistM 9 sc2 q2n0 = q2n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n0c3 : List (List Nat) := [[68,40,528,384],[516,40,80,384]]
theorem q2n0c3_eq : shortlistM 3 sc2 q2n0 = q2n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n0_ok : split4 9 3 sc2 q2n0=true := by
  unfold split4; rw [q2n0c3_eq,q2n0c9_eq]; decide +kernel
def q2n1 : List Nat := [257,10,132,544]
def q2n1c9 : List (List Nat) := [[130,36,528,320],[130,68,528,288],[130,260,48,576],[130,516,48,320],[130,516,80,288],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,516,48,192],[258,516,80,160],[514,260,48,192],[514,260,80,160]]
theorem q2n1c9_eq : shortlistM 9 sc2 q2n1 = q2n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n1c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,528,160,320],[12,528,288,192],[36,136,528,320],[68,136,528,288],[260,40,80,640],[260,40,528,192],[260,136,48,576],[516,136,48,320],[516,136,80,288]]
theorem q2n1c3_eq : shortlistM 3 sc2 q2n1 = q2n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n1_ok : split4 9 3 sc2 q2n1=true := by
  unfold split4; rw [q2n1c3_eq,q2n1c9_eq]; decide +kernel
def q2n2 : List Nat := [257,10,516,160]
def q2n2c9 : List (List Nat) := [[130,260,48,576],[514,260,48,192]]
theorem q2n2c9_eq : shortlistM 9 sc2 q2n2 = q2n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n2c3 : List (List Nat) := [[12,48,320,640],[260,520,48,192]]
theorem q2n2c3_eq : shortlistM 3 sc2 q2n2 = q2n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n2_ok : split4 9 3 sc2 q2n2=true := by
  unfold split4; rw [q2n2c3_eq,q2n2c9_eq]; decide +kernel
def q2n3 : List Nat := [257,34,12,640]
def q2n3c9 : List (List Nat) := [[258,20,160,576],[258,516,80,160],[514,20,160,320]]
theorem q2n3c9_eq : shortlistM 9 sc2 q2n3 = q2n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n3c3 : List (List Nat) := [[20,136,544,320],[20,520,160,320],[36,136,528,320]]
theorem q2n3c3_eq : shortlistM 3 sc2 q2n3 = q2n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n3_ok : split4 9 3 sc2 q2n3=true := by
  unfold split4; rw [q2n3c3_eq,q2n3c9_eq]; decide +kernel
def q2n4 : List Nat := [257,34,132,520]
def q2n4c9 : List (List Nat) := [[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,36,80,640],[258,36,144,576],[258,516,80,160],[514,20,160,320],[514,36,144,320]]
theorem q2n4c9_eq : shortlistM 9 sc2 q2n4 = q2n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n4c3 : List (List Nat) := [[12,48,320,640],[12,80,288,640],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[20,40,320,640],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[516,40,144,320],[516,136,48,320],[516,136,80,288]]
theorem q2n4c3_eq : shortlistM 3 sc2 q2n4 = q2n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n4_ok : split4 9 3 sc2 q2n4=true := by
  unfold split4; rw [q2n4c3_eq,q2n4c9_eq]; decide +kernel
def q2n5 : List Nat := [257,34,516,136]
def q2n5c9 : List (List Nat) := [[66,36,272,640],[130,36,272,576],[130,36,528,320],[258,36,144,576],[514,36,144,320]]
theorem q2n5c9_eq : shortlistM 9 sc2 q2n5 = q2n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n5c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[36,520,144,320]]
theorem q2n5c3_eq : shortlistM 3 sc2 q2n5 = q2n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n5_ok : split4 9 3 sc2 q2n5=true := by
  unfold split4; rw [q2n5c3_eq,q2n5c9_eq]; decide +kernel
def q2n6 : List Nat := [257,130,12,544]
def q2n6c9 : List (List Nat) := [[34,132,528,320],[34,260,528,192],[66,132,528,288],[66,260,528,160],[258,132,48,576],[258,516,48,192],[258,516,80,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q2n6c9_eq : shortlistM 9 sc2 q2n6 = q2n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n6c3 : List (List Nat) := [[132,40,528,320],[132,264,48,576],[132,520,48,320],[132,520,80,288],[260,40,528,192],[260,136,48,576],[260,520,48,192],[260,520,80,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q2n6c3_eq : shortlistM 3 sc2 q2n6 = q2n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n6_ok : split4 9 3 sc2 q2n6=true := by
  unfold split4; rw [q2n6c3_eq,q2n6c9_eq]; decide +kernel
def q2n7 : List Nat := [257,130,36,520]
def q2n7c9 : List (List Nat) := [[34,516,144,320],[258,516,80,160]]
theorem q2n7c9_eq : shortlistM 9 sc2 q2n7 = q2n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n7c3 : List (List Nat) := [[516,40,144,320],[516,136,48,320],[516,136,80,288],[516,264,80,160]]
theorem q2n7c3_eq : shortlistM 3 sc2 q2n7 = q2n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n7_ok : split4 9 3 sc2 q2n7=true := by
  unfold split4; rw [q2n7c3_eq,q2n7c9_eq]; decide +kernel
def q2n8 : List Nat := [257,130,516,40]
def q2n8c9 : List (List Nat) := [[34,132,272,576],[34,132,528,320],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,528,160],[258,132,48,576],[514,132,48,320]]
theorem q2n8c9_eq : shortlistM 9 sc2 q2n8 = q2n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n8c3 : List (List Nat) := [[132,520,48,320]]
theorem q2n8c3_eq : shortlistM 3 sc2 q2n8 = q2n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n8_ok : split4 9 3 sc2 q2n8=true := by
  unfold split4; rw [q2n8c3_eq,q2n8c9_eq]; decide +kernel
def q2n9 : List Nat := [257,514,12,160]
def q2n9c9 : List (List Nat) := [[258,20,544,192],[258,132,48,576],[258,516,48,192]]
theorem q2n9c9_eq : shortlistM 9 sc2 q2n9 = q2n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n9c3 : List (List Nat) := [[20,136,288,576],[20,136,544,320],[20,264,544,192],[20,520,288,192],[132,264,48,576],[132,520,48,320],[260,136,48,576],[260,520,48,192],[516,136,48,320],[516,264,48,192]]
theorem q2n9c3_eq : shortlistM 3 sc2 q2n9 = q2n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n9_ok : split4 9 3 sc2 q2n9=true := by
  unfold split4; rw [q2n9c3_eq,q2n9c9_eq]; decide +kernel
def q2n10 : List Nat := [257,514,36,136]
def q2n10c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[258,68,144,544],[258,68,528,160]]
theorem q2n10c9_eq : shortlistM 9 sc2 q2n10 = q2n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n10c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[68,40,272,640],[68,40,528,384],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320]]
theorem q2n10c3_eq : shortlistM 3 sc2 q2n10 = q2n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n10_ok : split4 9 3 sc2 q2n10=true := by
  unfold split4; rw [q2n10c3_eq,q2n10c9_eq]; decide +kernel
def q2n11 : List Nat := [257,514,132,40]
def q2n11c9 : List (List Nat) := [[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,516,48,320],[258,20,160,576],[258,68,48,640],[258,68,528,160]]
theorem q2n11c9_eq : shortlistM 9 sc2 q2n11 = q2n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n11c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,272,160,576],[12,528,160,320],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[68,136,272,544],[68,136,528,288],[260,136,48,576],[516,136,48,320]]
theorem q2n11c3_eq : shortlistM 3 sc2 q2n11 = q2n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n11_ok : split4 9 3 sc2 q2n11=true := by
  unfold split4; rw [q2n11c3_eq,q2n11c9_eq]; decide +kernel
def q2n12 : List Nat := [513,10,36,384]
def q2n12c9 : List (List Nat) := [[34,68,272,640],[34,260,80,640],[514,68,272,160],[514,260,80,160]]
theorem q2n12c9_eq : shortlistM 9 sc2 q2n12 = q2n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n12c3 : List (List Nat) := [[68,40,272,640],[260,40,80,640]]
theorem q2n12c3_eq : shortlistM 3 sc2 q2n12 = q2n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n12_ok : split4 9 3 sc2 q2n12=true := by
  unfold split4; rw [q2n12c3_eq,q2n12c9_eq]; decide +kernel
def q2n13 : List Nat := [513,10,132,288]
def q2n13c9 : List (List Nat) := [[130,36,272,576],[130,68,272,544],[130,260,48,576],[130,260,80,544],[130,516,48,320],[258,516,48,192],[258,516,80,160],[514,36,80,384],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,260,48,192],[514,260,80,160]]
theorem q2n13c9_eq : shortlistM 9 sc2 q2n13 = q2n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n13c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,272,160,576],[12,272,544,192],[36,136,272,576],[68,136,272,544],[260,136,48,576],[260,136,80,544],[516,40,80,384],[516,40,272,192],[516,136,48,320]]
theorem q2n13c3_eq : shortlistM 3 sc2 q2n13 = q2n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n13_ok : split4 9 3 sc2 q2n13=true := by
  unfold split4; rw [q2n13c3_eq,q2n13c9_eq]; decide +kernel
def q2n14 : List Nat := [513,10,260,160]
def q2n14c9 : List (List Nat) := [[130,516,48,320],[258,516,48,192]]
theorem q2n14c9_eq : shortlistM 9 sc2 q2n14 = q2n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n14c3 : List (List Nat) := [[12,48,576,384],[516,264,48,192]]
theorem q2n14c3_eq : shortlistM 3 sc2 q2n14 = q2n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n14_ok : split4 9 3 sc2 q2n14=true := by
  unfold split4; rw [q2n14c3_eq,q2n14c9_eq]; decide +kernel
def q2n15 : List Nat := [513,34,12,384]
def q2n15c9 : List (List Nat) := [[258,20,160,576],[514,20,160,320],[514,260,80,160]]
theorem q2n15c9_eq : shortlistM 9 sc2 q2n15 = q2n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n15c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[36,136,272,576]]
theorem q2n15c3_eq : shortlistM 3 sc2 q2n15 = q2n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n15_ok : split4 9 3 sc2 q2n15=true := by
  unfold split4; rw [q2n15c3_eq,q2n15c9_eq]; decide +kernel
def q2n16 : List Nat := [513,34,132,264]
def q2n16c9 : List (List Nat) := [[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,260,48,576],[130,260,80,544],[258,20,160,576],[258,36,144,576],[514,20,160,320],[514,36,80,384],[514,36,144,320],[514,260,80,160]]
theorem q2n16c9_eq : shortlistM 9 sc2 q2n16 = q2n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n16c3 : List (List Nat) := [[12,48,576,384],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[20,40,576,384],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[260,40,144,576],[260,136,48,576],[260,136,80,544]]
theorem q2n16c3_eq : shortlistM 3 sc2 q2n16 = q2n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n16_ok : split4 9 3 sc2 q2n16=true := by
  unfold split4; rw [q2n16c3_eq,q2n16c9_eq]; decide +kernel
def q2n17 : List Nat := [513,34,260,136]
def q2n17c9 : List (List Nat) := [[66,36,528,384],[130,36,272,576],[130,36,528,320],[258,36,144,576],[514,36,144,320]]
theorem q2n17c9_eq : shortlistM 9 sc2 q2n17 = q2n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n17c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[36,264,144,576]]
theorem q2n17c3_eq : shortlistM 3 sc2 q2n17 = q2n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n17_ok : split4 9 3 sc2 q2n17=true := by
  unfold split4; rw [q2n17c3_eq,q2n17c9_eq]; decide +kernel
def q2n18 : List Nat := [513,130,12,288]
def q2n18c9 : List (List Nat) := [[34,132,272,576],[34,516,272,192],[66,132,272,544],[66,516,272,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,132,48,320],[514,260,48,192],[514,260,80,160]]
theorem q2n18c9_eq : shortlistM 9 sc2 q2n18 = q2n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n18c3 : List (List Nat) := [[132,40,272,576],[132,264,48,576],[132,264,80,544],[132,520,48,320],[260,136,48,576],[260,136,80,544],[260,520,48,192],[260,520,80,160],[516,40,272,192],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q2n18c3_eq : shortlistM 3 sc2 q2n18 = q2n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n18_ok : split4 9 3 sc2 q2n18=true := by
  unfold split4; rw [q2n18c3_eq,q2n18c9_eq]; decide +kernel
def q2n19 : List Nat := [513,130,36,264]
def q2n19c9 : List (List Nat) := [[34,260,144,576],[514,260,80,160]]
theorem q2n19c9_eq : shortlistM 9 sc2 q2n19 = q2n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n19c3 : List (List Nat) := [[260,40,144,576],[260,136,48,576],[260,136,80,544],[260,520,80,160]]
theorem q2n19c3_eq : shortlistM 3 sc2 q2n19 = q2n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n19_ok : split4 9 3 sc2 q2n19=true := by
  unfold split4; rw [q2n19c3_eq,q2n19c9_eq]; decide +kernel
def q2n20 : List Nat := [513,130,260,40]
def q2n20c9 : List (List Nat) := [[34,132,272,576],[34,132,528,320],[66,132,272,544],[66,132,528,288],[66,516,48,384],[66,516,272,160],[258,132,48,576],[514,132,48,320]]
theorem q2n20c9_eq : shortlistM 9 sc2 q2n20 = q2n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n20c3 : List (List Nat) := [[132,264,48,576]]
theorem q2n20c3_eq : shortlistM 3 sc2 q2n20 = q2n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n20_ok : split4 9 3 sc2 q2n20=true := by
  unfold split4; rw [q2n20c3_eq,q2n20c9_eq]; decide +kernel
def q2n21 : List Nat := [513,258,12,160]
def q2n21c9 : List (List Nat) := [[514,20,288,192],[514,132,48,320],[514,260,48,192]]
theorem q2n21c9_eq : shortlistM 9 sc2 q2n21 = q2n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n21c3 : List (List Nat) := [[20,136,288,576],[20,136,544,320],[20,264,544,192],[20,520,288,192],[132,264,48,576],[132,520,48,320],[260,136,48,576],[260,520,48,192],[516,136,48,320],[516,264,48,192]]
theorem q2n21c3_eq : shortlistM 3 sc2 q2n21 = q2n21c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n21_ok : split4 9 3 sc2 q2n21=true := by
  unfold split4; rw [q2n21c3_eq,q2n21c9_eq]; decide +kernel
def q2n22 : List Nat := [513,258,36,136]
def q2n22c9 : List (List Nat) := [[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[514,68,144,288],[514,68,272,160]]
theorem q2n22c9_eq : shortlistM 9 sc2 q2n22 = q2n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n22c3 : List (List Nat) := [[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,528,160,320],[68,40,272,640],[68,40,528,384],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320]]
theorem q2n22c3_eq : shortlistM 3 sc2 q2n22 = q2n22c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n22_ok : split4 9 3 sc2 q2n22=true := by
  unfold split4; rw [q2n22c3_eq,q2n22c9_eq]; decide +kernel
def q2n23 : List Nat := [513,258,132,40]
def q2n23c9 : List (List Nat) := [[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,516,48,320],[514,20,160,320],[514,68,48,384],[514,68,272,160]]
theorem q2n23c9_eq : shortlistM 9 sc2 q2n23 = q2n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n23c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,272,160,576],[12,528,160,320],[20,136,288,576],[20,136,544,320],[36,136,272,576],[36,136,528,320],[68,136,272,544],[68,136,528,288],[260,136,48,576],[516,136,48,320]]
theorem q2n23c3_eq : shortlistM 3 sc2 q2n23 = q2n23c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac3_eq]; decide +kernel
theorem q2n23_ok : split4 9 3 sc2 q2n23=true := by
  unfold split4; rw [q2n23c3_eq,q2n23c9_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 80)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23] := by rw [opts80_eq]; decide +kernel
theorem q2ok : checkFirst4 9 80 3 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
