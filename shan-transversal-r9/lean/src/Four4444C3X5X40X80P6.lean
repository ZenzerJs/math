import Four4444C3X5X40X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc6 : List Nat := [129,258,516,80]
def q6ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[12,528,160,320],[12,528,288,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,144,576],[36,264,528,192],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,40,528,384],[68,136,48,768],[68,136,272,544],[68,136,528,288],[68,264,48,640],[68,264,144,544],[68,264,528,160],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,272,576],[132,40,528,320],[132,72,48,768],[132,72,272,544],[132,72,528,288],[132,264,48,576],[132,520,48,320],[260,40,144,576],[260,40,528,192],[260,72,48,640],[260,72,144,544],[260,72,528,160],[260,136,48,576],[260,520,48,192]]
theorem q6ac3_eq : (opts3.filter (looseApart sc6)) = q6ac3 := by decide +kernel
def q6ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,72,528,384],[34,136,272,576],[34,136,528,320],[34,264,144,576],[34,264,528,192],[34,520,144,320],[34,520,272,192],[66,40,144,768],[66,40,272,640],[66,40,528,384],[66,136,48,768],[66,136,272,544],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[66,520,272,160],[130,40,272,576],[130,40,528,320],[130,72,48,768],[130,72,272,544],[130,72,528,288],[130,264,48,576],[130,520,48,320],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,264,48,192]]
theorem q6ac5_eq : (opts5.filter (looseApart sc6)) = q6ac5 := by decide +kernel
private theorem q6fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q6n0 : List Nat := [257,10,36,640]
def q6n0c3 : List (List Nat) := [[132,72,48,768],[132,520,48,320],[260,72,528,160]]
theorem q6n0c3_eq : shortlistM 3 sc6 q6n0 = q6n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n0c5 : List (List Nat) := [[18,72,160,768],[18,136,544,320],[18,520,160,320],[34,136,528,320],[66,136,48,768],[130,72,48,768],[130,520,48,320],[514,136,48,320]]
theorem q6n0c5_eq : shortlistM 5 sc6 q6n0 = q6n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n0_ok : split4 5 3 sc6 q6n0=true := by
  unfold split4; rw [q6n0c3_eq,q6n0c5_eq]; decide +kernel
def q6n1 : List Nat := [257,10,132,544]
def q6n1c3 : List (List Nat) := [[12,48,320,640],[20,40,320,640],[20,72,160,768],[20,72,288,640],[260,72,48,640]]
theorem q6n1c3_eq : shortlistM 3 sc6 q6n1 = q6n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n1c5 : List (List Nat) := [[18,40,320,640],[18,72,160,768],[18,72,288,640],[130,72,48,768]]
theorem q6n1c5_eq : shortlistM 5 sc6 q6n1 = q6n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n1_ok : split4 5 3 sc6 q6n1=true := by
  unfold split4; rw [q6n1c3_eq,q6n1c5_eq]; decide +kernel
def q6n2 : List Nat := [257,34,12,640]
def q6n2c3 : List (List Nat) := [[132,72,48,768],[132,72,272,544],[260,136,48,576]]
theorem q6n2c3_eq : shortlistM 3 sc6 q6n2 = q6n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n2c5 : List (List Nat) := [[10,272,160,576],[18,72,160,768],[66,136,48,768],[66,136,272,544],[66,520,272,160],[130,72,48,768],[130,72,272,544],[514,72,272,160]]
theorem q6n2c5_eq : shortlistM 5 sc6 q6n2 = q6n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n2_ok : split4 5 3 sc6 q6n2=true := by
  unfold split4; rw [q6n2c3_eq,q6n2c5_eq]; decide +kernel
def q6n3 : List Nat := [257,34,132,520]
def q6n3c3 : List (List Nat) := [[36,72,272,640],[68,40,272,640],[68,136,48,768],[68,264,48,640],[260,72,48,640]]
theorem q6n3c3_eq : shortlistM 3 sc6 q6n3 = q6n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n3c5 : List (List Nat) := [[66,40,272,640],[66,136,48,768],[66,264,48,640],[130,72,48,768]]
theorem q6n3c5_eq : shortlistM 5 sc6 q6n3 = q6n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n3_ok : split4 5 3 sc6 q6n3=true := by
  unfold split4; rw [q6n3c3_eq,q6n3c5_eq]; decide +kernel
def q6n4 : List Nat := [257,130,12,544]
def q6n4c3 : List (List Nat) := [[20,72,160,768]]
theorem q6n4c3_eq : shortlistM 3 sc6 q6n4 = q6n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n4c5 : List (List Nat) := [[18,72,160,768]]
theorem q6n4c5_eq : shortlistM 5 sc6 q6n4 = q6n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n4_ok : split4 5 3 sc6 q6n4=true := by
  unfold split4; rw [q6n4c3_eq,q6n4c5_eq]; decide +kernel
def q6n5 : List Nat := [257,130,36,520]
def q6n5c3 : List (List Nat) := [[68,136,48,768]]
theorem q6n5c3_eq : shortlistM 3 sc6 q6n5 = q6n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n5c5 : List (List Nat) := [[66,136,48,768]]
theorem q6n5c5_eq : shortlistM 5 sc6 q6n5 = q6n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n5_ok : split4 5 3 sc6 q6n5=true := by
  unfold split4; rw [q6n5c3_eq,q6n5c5_eq]; decide +kernel
def q6n6 : List Nat := [257,514,12,160]
def q6n6c3 : List (List Nat) := [[20,72,544,384],[132,72,272,544]]
theorem q6n6c3_eq : shortlistM 3 sc6 q6n6 = q6n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n6c5 : List (List Nat) := [[10,272,544,192],[18,72,544,384],[130,72,272,544]]
theorem q6n6c5_eq : shortlistM 5 sc6 q6n6 = q6n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n6_ok : split4 5 3 sc6 q6n6=true := by
  unfold split4; rw [q6n6c3_eq,q6n6c5_eq]; decide +kernel
def q6n7 : List Nat := [257,514,36,136]
def q6n7c3 : List (List Nat) := [[68,520,48,384],[132,520,48,320]]
theorem q6n7c3_eq : shortlistM 3 sc6 q6n7 = q6n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n7c5 : List (List Nat) := [[34,520,144,320],[66,520,48,384],[130,520,48,320]]
theorem q6n7c5_eq : shortlistM 5 sc6 q6n7 = q6n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n7_ok : split4 5 3 sc6 q6n7=true := by
  unfold split4; rw [q6n7c3_eq,q6n7c5_eq]; decide +kernel
def q6n8 : List Nat := [257,514,132,40]
def q6n8c3 : List (List Nat) := []
theorem q6n8c3_eq : shortlistM 3 sc6 q6n8 = q6n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n8c5 : List (List Nat) := []
theorem q6n8c5_eq : shortlistM 5 sc6 q6n8 = q6n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n8_ok : split4 5 3 sc6 q6n8=true := by
  unfold split4; rw [q6n8c3_eq,q6n8c5_eq]; decide +kernel
def q6n9 : List Nat := [513,10,36,384]
def q6n9c3 : List (List Nat) := [[12,528,160,320],[20,72,160,768],[68,136,48,768],[68,136,528,288],[68,264,528,160],[132,72,48,768],[132,72,528,288],[260,72,528,160]]
theorem q6n9c3_eq : shortlistM 3 sc6 q6n9 = q6n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n9c5 : List (List Nat) := [[130,72,48,768],[130,72,528,288],[514,136,48,320]]
theorem q6n9c5_eq : shortlistM 5 sc6 q6n9 = q6n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n9_ok : split4 5 3 sc6 q6n9=true := by
  unfold split4; rw [q6n9c3_eq,q6n9c5_eq]; decide +kernel
def q6n10 : List Nat := [513,10,132,288]
def q6n10c3 : List (List Nat) := [[20,72,160,768]]
theorem q6n10c3_eq : shortlistM 3 sc6 q6n10 = q6n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n10c5 : List (List Nat) := [[18,72,160,768]]
theorem q6n10c5_eq : shortlistM 5 sc6 q6n10 = q6n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n10_ok : split4 5 3 sc6 q6n10=true := by
  unfold split4; rw [q6n10c3_eq,q6n10c5_eq]; decide +kernel
def q6n11 : List Nat := [513,10,260,160]
def q6n11c3 : List (List Nat) := [[12,528,288,192],[20,72,288,640],[132,72,528,288]]
theorem q6n11c3_eq : shortlistM 3 sc6 q6n11 = q6n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n11c5 : List (List Nat) := [[18,72,288,640],[130,72,528,288]]
theorem q6n11c5_eq : shortlistM 5 sc6 q6n11 = q6n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n11_ok : split4 5 3 sc6 q6n11=true := by
  unfold split4; rw [q6n11c3_eq,q6n11c5_eq]; decide +kernel
def q6n12 : List Nat := [513,34,12,384]
def q6n12c3 : List (List Nat) := [[20,72,160,768],[20,136,288,576],[20,264,160,576],[36,136,272,576],[68,136,48,768],[132,72,48,768],[132,264,48,576],[260,136,48,576]]
theorem q6n12c3_eq : shortlistM 3 sc6 q6n12 = q6n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n12c5 : List (List Nat) := [[130,72,48,768],[130,264,48,576],[514,72,272,160]]
theorem q6n12c5_eq : shortlistM 5 sc6 q6n12 = q6n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n12_ok : split4 5 3 sc6 q6n12=true := by
  unfold split4; rw [q6n12c3_eq,q6n12c5_eq]; decide +kernel
def q6n13 : List Nat := [513,34,132,264]
def q6n13c3 : List (List Nat) := [[68,136,48,768]]
theorem q6n13c3_eq : shortlistM 3 sc6 q6n13 = q6n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n13c5 : List (List Nat) := [[66,136,48,768]]
theorem q6n13c5_eq : shortlistM 5 sc6 q6n13 = q6n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n13_ok : split4 5 3 sc6 q6n13=true := by
  unfold split4; rw [q6n13c3_eq,q6n13c5_eq]; decide +kernel
def q6n14 : List Nat := [513,34,260,136]
def q6n14c3 : List (List Nat) := [[36,264,144,576],[68,264,48,640],[132,264,48,576]]
theorem q6n14c3_eq : shortlistM 3 sc6 q6n14 = q6n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n14c5 : List (List Nat) := [[66,264,48,640],[130,264,48,576]]
theorem q6n14c5_eq : shortlistM 5 sc6 q6n14 = q6n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n14_ok : split4 5 3 sc6 q6n14=true := by
  unfold split4; rw [q6n14c3_eq,q6n14c5_eq]; decide +kernel
def q6n15 : List Nat := [513,130,12,288]
def q6n15c3 : List (List Nat) := [[20,40,576,384],[20,72,160,768],[20,72,544,384],[132,72,48,768]]
theorem q6n15c3_eq : shortlistM 3 sc6 q6n15 = q6n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n15c5 : List (List Nat) := [[10,48,576,384],[18,40,576,384],[18,72,160,768],[18,72,544,384],[514,72,48,384]]
theorem q6n15c5_eq : shortlistM 5 sc6 q6n15 = q6n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n15_ok : split4 5 3 sc6 q6n15=true := by
  unfold split4; rw [q6n15c3_eq,q6n15c5_eq]; decide +kernel
def q6n16 : List Nat := [513,130,36,264]
def q6n16c3 : List (List Nat) := [[68,40,528,384],[68,136,48,768],[68,520,48,384],[132,72,48,768]]
theorem q6n16c3_eq : shortlistM 3 sc6 q6n16 = q6n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n16c5 : List (List Nat) := [[34,72,528,384],[66,40,528,384],[66,136,48,768],[66,520,48,384],[514,72,48,384]]
theorem q6n16c5_eq : shortlistM 5 sc6 q6n16 = q6n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n16_ok : split4 5 3 sc6 q6n16=true := by
  unfold split4; rw [q6n16c3_eq,q6n16c5_eq]; decide +kernel
def q6n17 : List Nat := [513,130,260,40]
def q6n17c3 : List (List Nat) := []
theorem q6n17c3_eq : shortlistM 3 sc6 q6n17 = q6n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac3_eq]; decide +kernel
def q6n17c5 : List (List Nat) := []
theorem q6n17c5_eq : shortlistM 5 sc6 q6n17 = q6n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q6fuse, q6ac5_eq]; decide +kernel
theorem q6n17_ok : split4 5 3 sc6 q6n17=true := by
  unfold split4; rw [q6n17c3_eq,q6n17c5_eq]; decide +kernel
theorem q6neighbors : (okMatch 4 (domain 80)).filter (looseApart sc6) = [q6n0,q6n1,q6n2,q6n3,q6n4,q6n5,q6n6,q6n7,q6n8,q6n9,q6n10,q6n11,q6n12,q6n13,q6n14,q6n15,q6n16,q6n17] := by rw [opts80_eq]; decide +kernel
theorem q6ok : checkFirst4 5 80 3 sc6=true := by
  unfold checkFirst4; rw [q6neighbors]; simp only [List.all_cons,List.all_nil,q6n0_ok,q6n1_ok,q6n2_ok,q6n3_ok,q6n4_ok,q6n5_ok,q6n6_ok,q6n7_ok,q6n8_ok,q6n9_ok,q6n10_ok,q6n11_ok,q6n12_ok,q6n13_ok,q6n14_ok,q6n15_ok,q6n16_ok,q6n17_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
