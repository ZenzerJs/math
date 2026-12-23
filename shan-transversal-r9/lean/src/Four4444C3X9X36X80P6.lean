import Four4444C3X9X36X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc6 : List Nat := [129,258,520,80]
def q6ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[34,260,144,576],[34,260,528,192],[34,516,144,320],[34,516,272,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,516,48,320],[514,20,160,320],[514,20,288,192],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,260,48,192]]
theorem q6ac9_eq : (opts9.filter (looseApart sc6)) = q6ac9 := by decide +kernel
def q6ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,144,576],[36,264,528,192],[68,40,144,768],[68,40,272,640],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[132,40,272,576],[132,40,528,320],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,48,576],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,264,48,192]]
theorem q6ac3_eq : (opts3.filter (looseApart sc6)) = q6ac3 := by decide +kernel
private theorem q6fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q6n0 : List Nat := [257,10,36,640]
def q6n0c9 : List (List Nat) := [[18,132,544,320],[18,516,160,320],[34,132,528,320],[34,516,144,320],[66,132,48,768],[66,132,272,544],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,272,160],[130,516,48,320],[514,132,48,320]]
theorem q6n0c9_eq : shortlistM 9 sc6 q6n0 = q6n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n0c3 : List (List Nat) := [[132,72,48,768],[132,72,272,544],[260,72,144,544],[260,72,528,160],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q6n0c3_eq : shortlistM 3 sc6 q6n0 = q6n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n0_ok : split4 9 3 sc6 q6n0=true := by
  unfold split4; rw [q6n0c3_eq,q6n0c9_eq]; decide +kernel
def q6n1 : List Nat := [257,10,132,544]
def q6n1c9 : List (List Nat) := [[34,20,320,640],[34,516,144,320],[66,20,160,768],[66,20,288,640],[66,36,144,768],[66,260,48,640],[66,516,144,288],[130,516,48,320],[514,20,160,320],[514,36,144,320]]
theorem q6n1c9_eq : shortlistM 9 sc6 q6n1 = q6n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n1c3 : List (List Nat) := [[12,48,320,640],[20,40,320,640],[20,72,160,768],[20,72,288,640],[36,72,144,768],[260,72,48,640],[516,40,144,320],[516,72,144,288]]
theorem q6n1c3_eq : shortlistM 3 sc6 q6n1 = q6n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n1_ok : split4 9 3 sc6 q6n1=true := by
  unfold split4; rw [q6n1c3_eq,q6n1c9_eq]; decide +kernel
def q6n2 : List Nat := [257,10,516,160]
def q6n2c9 : List (List Nat) := [[66,20,288,640],[66,20,544,384],[66,36,528,384],[66,132,528,288],[66,260,48,640]]
theorem q6n2c9_eq : shortlistM 9 sc6 q6n2 = q6n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n2c3 : List (List Nat) := [[20,72,288,640],[20,72,544,384],[36,72,528,384],[132,72,528,288],[260,72,48,640]]
theorem q6n2c3_eq : shortlistM 3 sc6 q6n2 = q6n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n2_ok : split4 9 3 sc6 q6n2=true := by
  unfold split4; rw [q6n2c3_eq,q6n2c9_eq]; decide +kernel
def q6n3 : List Nat := [257,34,12,640]
def q6n3c9 : List (List Nat) := [[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[66,132,48,768],[66,132,272,544],[66,516,48,384],[66,516,272,160],[130,260,48,576],[130,516,48,320],[514,132,48,320],[514,260,48,192]]
theorem q6n3c9_eq : shortlistM 9 sc6 q6n3 = q6n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n3c3 : List (List Nat) := [[132,72,48,768],[132,72,272,544],[260,136,48,576],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q6n3c3_eq : shortlistM 3 sc6 q6n3 = q6n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n3_ok : split4 9 3 sc6 q6n3=true := by
  unfold split4; rw [q6n3c3_eq,q6n3c9_eq]; decide +kernel
def q6n4 : List Nat := [257,34,516,136]
def q6n4c9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[66,36,272,640],[66,260,48,640],[130,36,272,576],[130,260,48,576],[514,68,48,384],[514,132,48,320]]
theorem q6n4c9_eq : shortlistM 9 sc6 q6n4 = q6n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n4c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[36,72,272,640],[68,40,272,640],[68,264,48,640],[132,40,272,576],[132,264,48,576],[260,72,48,640]]
theorem q6n4c3_eq : shortlistM 3 sc6 q6n4 = q6n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n4_ok : split4 9 3 sc6 q6n4=true := by
  unfold split4; rw [q6n4c3_eq,q6n4c9_eq]; decide +kernel
def q6n5 : List Nat := [257,130,12,544]
def q6n5c9 : List (List Nat) := [[18,516,160,320]]
theorem q6n5c9_eq : shortlistM 9 sc6 q6n5 = q6n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n5c3 : List (List Nat) := []
theorem q6n5c3_eq : shortlistM 3 sc6 q6n5 = q6n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n5_ok : split4 9 3 sc6 q6n5=true := by
  unfold split4; rw [q6n5c3_eq,q6n5c9_eq]; decide +kernel
def q6n6 : List Nat := [257,130,516,40]
def q6n6c9 : List (List Nat) := [[18,132,288,576],[18,132,544,320],[34,132,528,320],[66,132,528,288],[514,132,48,320]]
theorem q6n6c9_eq : shortlistM 9 sc6 q6n6 = q6n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n6c3 : List (List Nat) := [[132,72,528,288],[132,264,48,576]]
theorem q6n6c3_eq : shortlistM 3 sc6 q6n6 = q6n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n6_ok : split4 9 3 sc6 q6n6=true := by
  unfold split4; rw [q6n6c3_eq,q6n6c9_eq]; decide +kernel
def q6n7 : List Nat := [257,514,12,160]
def q6n7c9 : List (List Nat) := [[18,260,544,192],[66,20,544,384]]
theorem q6n7c9_eq : shortlistM 9 sc6 q6n7 = q6n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n7c3 : List (List Nat) := [[20,72,544,384]]
theorem q6n7c3_eq : shortlistM 3 sc6 q6n7 = q6n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n7_ok : split4 9 3 sc6 q6n7=true := by
  unfold split4; rw [q6n7c3_eq,q6n7c9_eq]; decide +kernel
def q6n8 : List Nat := [257,514,36,136]
def q6n8c9 : List (List Nat) := []
theorem q6n8c9_eq : shortlistM 9 sc6 q6n8 = q6n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n8c3 : List (List Nat) := []
theorem q6n8c3_eq : shortlistM 3 sc6 q6n8 = q6n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n8_ok : split4 9 3 sc6 q6n8=true := by
  unfold split4; rw [q6n8c3_eq,q6n8c9_eq]; decide +kernel
def q6n9 : List Nat := [257,514,132,40]
def q6n9c9 : List (List Nat) := [[34,516,144,320],[66,516,144,288],[130,516,48,320]]
theorem q6n9c9_eq : shortlistM 9 sc6 q6n9 = q6n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n9c3 : List (List Nat) := [[516,72,144,288],[516,136,48,320],[516,264,48,192]]
theorem q6n9c3_eq : shortlistM 3 sc6 q6n9 = q6n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n9_ok : split4 9 3 sc6 q6n9=true := by
  unfold split4; rw [q6n9c3_eq,q6n9c9_eq]; decide +kernel
def q6n10 : List Nat := [513,10,36,384]
def q6n10c9 : List (List Nat) := [[34,68,144,768],[34,132,528,320],[34,516,144,320],[66,132,528,288],[66,260,528,160],[66,516,144,288],[66,516,272,160],[130,68,528,288],[514,68,144,288],[514,68,272,160]]
theorem q6n10c9_eq : shortlistM 9 sc6 q6n10 = q6n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n10c3 : List (List Nat) := [[12,528,160,320],[68,136,528,288],[68,264,528,160],[132,72,528,288],[260,72,528,160],[516,72,144,288],[516,72,272,160]]
theorem q6n10c3_eq : shortlistM 3 sc6 q6n10 = q6n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n10_ok : split4 9 3 sc6 q6n10=true := by
  unfold split4; rw [q6n10c3_eq,q6n10c9_eq]; decide +kernel
def q6n11 : List Nat := [513,10,132,288]
def q6n11c9 : List (List Nat) := [[66,20,160,768],[66,516,48,384],[130,68,48,768],[130,516,48,320],[514,20,160,320],[514,68,48,384]]
theorem q6n11c9_eq : shortlistM 9 sc6 q6n11 = q6n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n11c3 : List (List Nat) := [[20,72,160,768],[516,72,48,384]]
theorem q6n11c3_eq : shortlistM 3 sc6 q6n11 = q6n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n11_ok : split4 9 3 sc6 q6n11=true := by
  unfold split4; rw [q6n11c3_eq,q6n11c9_eq]; decide +kernel
def q6n12 : List Nat := [513,10,260,160]
def q6n12c9 : List (List Nat) := [[66,20,288,640],[66,20,544,384],[66,36,528,384],[66,132,528,288],[514,20,288,192]]
theorem q6n12c9_eq : shortlistM 9 sc6 q6n12 = q6n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n12c3 : List (List Nat) := [[12,528,288,192],[20,72,288,640],[20,72,544,384],[36,72,528,384],[132,72,528,288]]
theorem q6n12c3_eq : shortlistM 3 sc6 q6n12 = q6n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n12_ok : split4 9 3 sc6 q6n12=true := by
  unfold split4; rw [q6n12c3_eq,q6n12c9_eq]; decide +kernel
def q6n13 : List Nat := [513,34,12,384]
def q6n13c9 : List (List Nat) := [[66,516,272,160],[130,36,272,576],[514,36,272,192],[514,68,272,160]]
theorem q6n13c9_eq : shortlistM 9 sc6 q6n13 = q6n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n13c3 : List (List Nat) := [[36,136,272,576],[516,72,272,160]]
theorem q6n13c3_eq : shortlistM 3 sc6 q6n13 = q6n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n13_ok : split4 9 3 sc6 q6n13=true := by
  unfold split4; rw [q6n13c3_eq,q6n13c9_eq]; decide +kernel
def q6n14 : List Nat := [513,34,132,264]
def q6n14c9 : List (List Nat) := [[66,36,144,768],[66,516,48,384],[66,516,144,288],[130,68,48,768],[130,516,48,320],[514,20,288,192],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,260,48,192]]
theorem q6n14c9_eq : shortlistM 9 sc6 q6n14 = q6n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n14c3 : List (List Nat) := [[12,48,192,768],[20,40,192,768],[36,72,144,768],[68,40,144,768],[68,136,48,768],[516,40,144,320],[516,72,48,384],[516,72,144,288],[516,136,48,320]]
theorem q6n14c3_eq : shortlistM 3 sc6 q6n14 = q6n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n14_ok : split4 9 3 sc6 q6n14=true := by
  unfold split4; rw [q6n14c3_eq,q6n14c9_eq]; decide +kernel
def q6n15 : List Nat := [513,34,260,136]
def q6n15c9 : List (List Nat) := [[66,36,272,640],[514,36,272,192],[514,68,48,384],[514,68,272,160],[514,132,48,320]]
theorem q6n15c9_eq : shortlistM 9 sc6 q6n15 = q6n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n15c3 : List (List Nat) := [[12,48,320,640],[12,48,576,384],[12,272,160,576],[36,72,272,640],[68,40,272,640],[68,264,48,640],[132,40,272,576],[132,264,48,576]]
theorem q6n15c3_eq : shortlistM 3 sc6 q6n15 = q6n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n15_ok : split4 9 3 sc6 q6n15=true := by
  unfold split4; rw [q6n15c3_eq,q6n15c9_eq]; decide +kernel
def q6n16 : List Nat := [513,130,12,288]
def q6n16c9 : List (List Nat) := [[18,36,576,384],[18,68,160,768],[18,68,544,384],[18,132,544,320],[18,516,160,320],[66,132,48,768],[66,516,48,384],[514,68,48,384],[514,132,48,320]]
theorem q6n16c9_eq : shortlistM 9 sc6 q6n16 = q6n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n16c3 : List (List Nat) := [[132,72,48,768],[132,264,48,576],[516,72,48,384]]
theorem q6n16c3_eq : shortlistM 3 sc6 q6n16 = q6n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n16_ok : split4 9 3 sc6 q6n16=true := by
  unfold split4; rw [q6n16c3_eq,q6n16c9_eq]; decide +kernel
def q6n17 : List Nat := [513,130,36,264]
def q6n17c9 : List (List Nat) := [[34,68,144,768],[34,68,528,384],[34,132,528,320],[34,516,144,320],[66,132,48,768],[66,132,528,288],[66,516,48,384],[66,516,144,288],[514,68,48,384],[514,68,144,288],[514,132,48,320]]
theorem q6n17c9_eq : shortlistM 9 sc6 q6n17 = q6n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n17c3 : List (List Nat) := [[68,40,144,768],[68,40,528,384],[68,136,48,768],[68,136,528,288],[132,40,528,320],[132,72,48,768],[132,72,528,288],[516,40,144,320],[516,72,48,384],[516,72,144,288],[516,136,48,320]]
theorem q6n17c3_eq : shortlistM 3 sc6 q6n17 = q6n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n17_ok : split4 9 3 sc6 q6n17=true := by
  unfold split4; rw [q6n17c3_eq,q6n17c9_eq]; decide +kernel
def q6n18 : List Nat := [513,130,260,40]
def q6n18c9 : List (List Nat) := [[34,132,528,320],[66,132,528,288],[514,132,48,320]]
theorem q6n18c9_eq : shortlistM 9 sc6 q6n18 = q6n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac9_eq]; decide +kernel
def q6n18c3 : List (List Nat) := [[12,528,160,320],[12,528,288,192],[36,136,528,320],[36,264,528,192],[68,136,528,288],[68,264,528,160],[132,72,528,288],[132,264,48,576],[516,136,48,320],[516,264,48,192]]
theorem q6n18c3_eq : shortlistM 3 sc6 q6n18 = q6n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
theorem q6n18_ok : split4 9 3 sc6 q6n18=true := by
  unfold split4; rw [q6n18c3_eq,q6n18c9_eq]; decide +kernel
theorem q6neighbors : (okMatch 4 (domain 80)).filter (looseApart sc6) = [q6n0,q6n1,q6n2,q6n3,q6n4,q6n5,q6n6,q6n7,q6n8,q6n9,q6n10,q6n11,q6n12,q6n13,q6n14,q6n15,q6n16,q6n17,q6n18] := by rw [opts80_eq]; decide +kernel
theorem q6ok : checkFirst4 9 80 3 sc6=true := by
  unfold checkFirst4; rw [q6neighbors]; simp only [List.all_cons,List.all_nil,q6n0_ok,q6n1_ok,q6n2_ok,q6n3_ok,q6n4_ok,q6n5_ok,q6n6_ok,q6n7_ok,q6n8_ok,q6n9_ok,q6n10_ok,q6n11_ok,q6n12_ok,q6n13_ok,q6n14_ok,q6n15_ok,q6n16_ok,q6n17_ok,q6n18_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X36X80
