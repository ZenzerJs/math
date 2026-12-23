import Four4444C3X5X40X80Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc3 : List Nat := [129,66,260,528]
def q3ac3 : List (List Nat) := [[12,48,192,768],[12,48,320,640],[12,48,576,384],[12,80,160,768],[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,160,576],[12,272,544,192],[20,40,192,768],[20,40,320,640],[20,40,576,384],[20,72,160,768],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[20,520,288,192],[36,72,144,768],[36,72,272,640],[36,136,80,768],[36,136,272,576],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,144,320],[36,520,272,192],[68,40,144,768],[68,40,272,640],[68,136,48,768],[68,136,272,544],[68,264,48,640],[68,264,144,544],[68,520,48,384],[68,520,144,288],[68,520,272,160],[132,40,80,768],[132,40,272,576],[132,72,48,768],[132,72,272,544],[132,264,48,576],[132,264,80,544],[132,520,48,320],[132,520,80,288],[516,40,80,384],[516,40,144,320],[516,40,272,192],[516,72,48,384],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288],[516,264,48,192],[516,264,80,160]]
theorem q3ac3_eq : (opts3.filter (looseApart sc3)) = q3ac3 := by decide +kernel
def q3ac5 : List (List Nat) := [[10,48,192,768],[10,48,320,640],[10,48,576,384],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,288,576],[10,144,544,320],[10,272,160,576],[10,272,544,192],[18,40,192,768],[18,40,320,640],[18,40,576,384],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,288,576],[18,136,544,320],[18,264,160,576],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,272,640],[34,136,80,768],[34,136,272,576],[34,264,80,640],[34,264,144,576],[34,520,80,384],[34,520,144,320],[34,520,272,192],[130,40,80,768],[130,40,272,576],[130,72,48,768],[130,72,272,544],[130,264,48,576],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,40,272,192],[514,72,48,384],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q3ac5_eq : (opts5.filter (looseApart sc3)) = q3ac5 := by decide +kernel
private theorem q3fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q3n0 : List Nat := [257,10,36,640]
def q3n0c3 : List (List Nat) := [[12,272,160,576],[12,272,544,192],[20,136,544,320],[20,264,160,576],[20,264,544,192],[20,520,160,320],[68,136,272,544],[68,520,272,160],[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,264,48,192],[516,264,80,160]]
theorem q3n0c3_eq : shortlistM 3 sc3 q3n0 = q3n0c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n0c5 : List (List Nat) := [[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[130,520,48,320],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,264,48,192],[514,264,80,160]]
theorem q3n0c5_eq : shortlistM 5 sc3 q3n0 = q3n0c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n0_ok : split4 5 3 sc3 q3n0=true := by
  unfold split4; rw [q3n0c3_eq,q3n0c5_eq]; decide +kernel
def q3n1 : List Nat := [257,10,132,544]
def q3n1c3 : List (List Nat) := [[12,272,160,576],[20,520,160,320],[36,136,272,576],[68,520,272,160],[516,72,272,160],[516,136,48,320]]
theorem q3n1c3_eq : shortlistM 3 sc3 q3n1 = q3n1c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n1c5 : List (List Nat) := [[18,520,160,320],[34,136,272,576],[514,72,272,160],[514,136,48,320]]
theorem q3n1c5_eq : shortlistM 5 sc3 q3n1 = q3n1c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n1_ok : split4 5 3 sc3 q3n1=true := by
  unfold split4; rw [q3n1c3_eq,q3n1c5_eq]; decide +kernel
def q3n2 : List Nat := [257,10,516,160]
def q3n2c3 : List (List Nat) := [[12,272,544,192],[36,520,272,192],[68,136,272,544]]
theorem q3n2c3_eq : shortlistM 3 sc3 q3n2 = q3n2c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n2c5 : List (List Nat) := [[34,520,272,192],[258,136,80,544],[258,520,48,192]]
theorem q3n2c5_eq : shortlistM 5 sc3 q3n2 = q3n2c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n2_ok : split4 5 3 sc3 q3n2=true := by
  unfold split4; rw [q3n2c3_eq,q3n2c5_eq]; decide +kernel
def q3n3 : List Nat := [257,34,12,640]
def q3n3c3 : List (List Nat) := [[20,72,160,768],[20,136,544,320],[20,520,160,320],[68,40,144,768],[68,136,48,768],[68,136,272,544],[68,264,144,544],[68,520,272,160],[132,40,80,768],[132,72,48,768],[132,72,272,544],[132,264,80,544],[132,520,48,320],[516,40,144,320],[516,72,272,160],[516,136,48,320],[516,264,80,160]]
theorem q3n3c3_eq : shortlistM 3 sc3 q3n3 = q3n3c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n3c5 : List (List Nat) := [[514,40,144,320],[514,72,272,160],[514,136,48,320],[514,264,80,160]]
theorem q3n3c5_eq : shortlistM 5 sc3 q3n3 = q3n3c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n3_ok : split4 5 3 sc3 q3n3=true := by
  unfold split4; rw [q3n3c3_eq,q3n3c5_eq]; decide +kernel
def q3n4 : List Nat := [257,34,132,520]
def q3n4c3 : List (List Nat) := [[516,40,80,384],[516,72,48,384],[516,72,272,160],[516,136,48,320]]
theorem q3n4c3_eq : shortlistM 3 sc3 q3n4 = q3n4c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n4c5 : List (List Nat) := [[514,40,80,384],[514,72,48,384],[514,72,272,160],[514,136,48,320]]
theorem q3n4c5_eq : shortlistM 5 sc3 q3n4 = q3n4c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n4_ok : split4 5 3 sc3 q3n4=true := by
  unfold split4; rw [q3n4c3_eq,q3n4c5_eq]; decide +kernel
def q3n5 : List Nat := [257,34,516,136]
def q3n5c3 : List (List Nat) := [[36,72,144,768],[68,40,144,768],[68,264,144,544],[132,40,80,768],[132,72,48,768],[132,72,272,544],[132,264,80,544]]
theorem q3n5c3_eq : shortlistM 3 sc3 q3n5 = q3n5c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n5c5 : List (List Nat) := [[130,40,80,768],[130,72,48,768],[130,72,272,544],[130,264,80,544]]
theorem q3n5c5_eq : shortlistM 5 sc3 q3n5 = q3n5c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n5_ok : split4 5 3 sc3 q3n5=true := by
  unfold split4; rw [q3n5c3_eq,q3n5c5_eq]; decide +kernel
def q3n6 : List Nat := [257,130,12,544]
def q3n6c3 : List (List Nat) := [[20,40,320,640],[20,72,160,768],[20,72,288,640],[36,72,144,768],[36,72,272,640],[36,136,80,768],[68,40,144,768],[68,40,272,640],[68,136,48,768],[516,40,144,320],[516,72,144,288],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q3n6c3_eq : shortlistM 3 sc3 q3n6 = q3n6c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n6c5 : List (List Nat) := [[10,48,320,640],[10,80,160,768],[10,80,288,640],[18,40,320,640],[18,72,160,768],[18,72,288,640],[34,72,144,768],[34,72,272,640],[34,136,80,768],[514,40,144,320],[514,72,144,288],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q3n6c5_eq : shortlistM 5 sc3 q3n6 = q3n6c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n6_ok : split4 5 3 sc3 q3n6=true := by
  unfold split4; rw [q3n6c3_eq,q3n6c5_eq]; decide +kernel
def q3n7 : List Nat := [257,130,36,520]
def q3n7c3 : List (List Nat) := [[516,40,272,192],[516,72,272,160],[516,136,48,320],[516,136,80,288]]
theorem q3n7c3_eq : shortlistM 3 sc3 q3n7 = q3n7c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n7c5 : List (List Nat) := [[514,40,272,192],[514,72,272,160],[514,136,48,320],[514,136,80,288]]
theorem q3n7c5_eq : shortlistM 5 sc3 q3n7 = q3n7c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n7_ok : split4 5 3 sc3 q3n7=true := by
  unfold split4; rw [q3n7c3_eq,q3n7c5_eq]; decide +kernel
def q3n8 : List Nat := [257,130,516,40]
def q3n8c3 : List (List Nat) := [[36,72,144,768],[36,72,272,640],[36,136,80,768],[68,136,48,768],[132,72,48,768]]
theorem q3n8c3_eq : shortlistM 3 sc3 q3n8 = q3n8c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n8c5 : List (List Nat) := [[34,72,144,768],[34,72,272,640],[34,136,80,768],[258,72,48,640]]
theorem q3n8c5_eq : shortlistM 5 sc3 q3n8 = q3n8c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n8_ok : split4 5 3 sc3 q3n8=true := by
  unfold split4; rw [q3n8c3_eq,q3n8c5_eq]; decide +kernel
def q3n9 : List Nat := [257,514,12,160]
def q3n9c3 : List (List Nat) := [[68,40,272,640],[132,520,80,288]]
theorem q3n9c3_eq : shortlistM 3 sc3 q3n9 = q3n9c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n9c5 : List (List Nat) := [[10,80,288,640]]
theorem q3n9c5_eq : shortlistM 5 sc3 q3n9 = q3n9c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n9_ok : split4 5 3 sc3 q3n9=true := by
  unfold split4; rw [q3n9c3_eq,q3n9c5_eq]; decide +kernel
def q3n10 : List Nat := [257,514,36,136]
def q3n10c3 : List (List Nat) := [[132,40,272,576],[132,72,272,544],[132,264,48,576],[132,264,80,544]]
theorem q3n10c3_eq : shortlistM 3 sc3 q3n10 = q3n10c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n10c5 : List (List Nat) := [[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544]]
theorem q3n10c5_eq : shortlistM 5 sc3 q3n10 = q3n10c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n10_ok : split4 5 3 sc3 q3n10=true := by
  unfold split4; rw [q3n10c3_eq,q3n10c5_eq]; decide +kernel
def q3n11 : List Nat := [257,514,132,40]
def q3n11c3 : List (List Nat) := [[36,72,272,640]]
theorem q3n11c3_eq : shortlistM 3 sc3 q3n11 = q3n11c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n11c5 : List (List Nat) := [[34,72,272,640]]
theorem q3n11c5_eq : shortlistM 5 sc3 q3n11 = q3n11c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n11_ok : split4 5 3 sc3 q3n11=true := by
  unfold split4; rw [q3n11c3_eq,q3n11c5_eq]; decide +kernel
def q3n12 : List Nat := [513,10,36,384]
def q3n12c3 : List (List Nat) := [[20,136,288,576],[20,264,160,576],[20,520,160,320],[20,520,288,192],[68,520,272,160]]
theorem q3n12c3_eq : shortlistM 3 sc3 q3n12 = q3n12c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n12c5 : List (List Nat) := [[18,136,288,576],[18,264,160,576],[18,520,160,320],[18,520,288,192],[34,136,272,576],[34,520,272,192],[130,264,48,576],[130,520,48,320],[130,520,80,288],[258,136,48,576],[258,520,48,192],[258,520,80,160],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]]
theorem q3n12c5_eq : shortlistM 5 sc3 q3n12 = q3n12c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n12_ok : split4 5 3 sc3 q3n12=true := by
  unfold split4; rw [q3n12c3_eq,q3n12c5_eq]; decide +kernel
def q3n13 : List Nat := [513,10,132,288]
def q3n13c3 : List (List Nat) := [[12,272,160,576],[20,520,160,320],[68,520,272,160]]
theorem q3n13c3_eq : shortlistM 3 sc3 q3n13 = q3n13c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n13c5 : List (List Nat) := [[18,520,160,320],[130,40,272,576],[130,520,48,320]]
theorem q3n13c5_eq : shortlistM 5 sc3 q3n13 = q3n13c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n13_ok : split4 5 3 sc3 q3n13=true := by
  unfold split4; rw [q3n13c3_eq,q3n13c5_eq]; decide +kernel
def q3n14 : List Nat := [513,34,12,384]
def q3n14c3 : List (List Nat) := [[20,520,160,320],[68,136,48,768],[68,520,144,288],[68,520,272,160],[132,520,48,320],[132,520,80,288]]
theorem q3n14c3_eq : shortlistM 3 sc3 q3n14 = q3n14c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n14c5 : List (List Nat) := [[18,520,160,320],[514,136,48,320],[514,136,80,288],[514,264,80,160]]
theorem q3n14c5_eq : shortlistM 5 sc3 q3n14 = q3n14c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n14_ok : split4 5 3 sc3 q3n14=true := by
  unfold split4; rw [q3n14c3_eq,q3n14c5_eq]; decide +kernel
def q3n15 : List Nat := [513,34,132,264]
def q3n15c3 : List (List Nat) := [[36,520,80,384],[36,520,144,320],[68,520,48,384],[516,40,80,384],[516,40,144,320],[516,72,48,384],[516,136,48,320]]
theorem q3n15c3_eq : shortlistM 3 sc3 q3n15 = q3n15c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n15c5 : List (List Nat) := [[514,40,80,384],[514,40,144,320],[514,72,48,384],[514,136,48,320]]
theorem q3n15c5_eq : shortlistM 5 sc3 q3n15 = q3n15c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n15_ok : split4 5 3 sc3 q3n15=true := by
  unfold split4; rw [q3n15c3_eq,q3n15c5_eq]; decide +kernel
def q3n16 : List Nat := [513,130,12,288]
def q3n16c3 : List (List Nat) := [[68,40,144,768]]
theorem q3n16c3_eq : shortlistM 3 sc3 q3n16 = q3n16c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n16c5 : List (List Nat) := [[10,80,160,768],[514,40,144,320]]
theorem q3n16c5_eq : shortlistM 5 sc3 q3n16 = q3n16c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n16_ok : split4 5 3 sc3 q3n16=true := by
  unfold split4; rw [q3n16c3_eq,q3n16c5_eq]; decide +kernel
def q3n17 : List Nat := [513,130,36,264]
def q3n17c3 : List (List Nat) := [[516,40,144,320],[516,72,144,288],[516,136,48,320],[516,136,80,288]]
theorem q3n17c3_eq : shortlistM 3 sc3 q3n17 = q3n17c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n17c5 : List (List Nat) := [[514,40,144,320],[514,72,144,288],[514,136,48,320],[514,136,80,288]]
theorem q3n17c5_eq : shortlistM 5 sc3 q3n17 = q3n17c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n17_ok : split4 5 3 sc3 q3n17=true := by
  unfold split4; rw [q3n17c3_eq,q3n17c5_eq]; decide +kernel
def q3n18 : List Nat := [513,258,12,160]
def q3n18c3 : List (List Nat) := [[20,520,288,192],[36,520,272,192],[68,40,272,640],[68,520,144,288]]
theorem q3n18c3_eq : shortlistM 3 sc3 q3n18 = q3n18c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n18c5 : List (List Nat) := [[10,80,288,640],[10,272,544,192],[18,520,288,192],[34,520,272,192]]
theorem q3n18c5_eq : shortlistM 5 sc3 q3n18 = q3n18c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n18_ok : split4 5 3 sc3 q3n18=true := by
  unfold split4; rw [q3n18c3_eq,q3n18c5_eq]; decide +kernel
def q3n19 : List Nat := [513,258,36,136]
def q3n19c3 : List (List Nat) := [[20,264,160,576],[20,264,544,192],[68,264,144,544],[68,520,272,160],[516,40,272,192],[516,72,272,160],[516,264,48,192],[516,264,80,160]]
theorem q3n19c3_eq : shortlistM 3 sc3 q3n19 = q3n19c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n19c5 : List (List Nat) := [[10,272,160,576],[10,272,544,192],[34,264,144,576],[34,520,272,192],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544]]
theorem q3n19c5_eq : shortlistM 5 sc3 q3n19 = q3n19c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n19_ok : split4 5 3 sc3 q3n19=true := by
  unfold split4; rw [q3n19c3_eq,q3n19c5_eq]; decide +kernel
def q3n20 : List Nat := [513,258,132,40]
def q3n20c3 : List (List Nat) := [[36,72,272,640],[68,520,272,160],[516,72,272,160]]
theorem q3n20c3_eq : shortlistM 3 sc3 q3n20 = q3n20c3 := by
  unfold shortlistM; rw [opts3_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac3_eq]; decide +kernel
def q3n20c5 : List (List Nat) := [[34,72,272,640],[514,72,272,160]]
theorem q3n20c5_eq : shortlistM 5 sc3 q3n20 = q3n20c5 := by
  unfold shortlistM; rw [opts5_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac5_eq]; decide +kernel
theorem q3n20_ok : split4 5 3 sc3 q3n20=true := by
  unfold split4; rw [q3n20c3_eq,q3n20c5_eq]; decide +kernel
theorem q3neighbors : (okMatch 4 (domain 80)).filter (looseApart sc3) = [q3n0,q3n1,q3n2,q3n3,q3n4,q3n5,q3n6,q3n7,q3n8,q3n9,q3n10,q3n11,q3n12,q3n13,q3n14,q3n15,q3n16,q3n17,q3n18,q3n19,q3n20] := by rw [opts80_eq]; decide +kernel
theorem q3ok : checkFirst4 5 80 3 sc3=true := by
  unfold checkFirst4; rw [q3neighbors]; simp only [List.all_cons,List.all_nil,q3n0_ok,q3n1_ok,q3n2_ok,q3n3_ok,q3n4_ok,q3n5_ok,q3n6_ok,q3n7_ok,q3n8_ok,q3n9_ok,q3n10_ok,q3n11_ok,q3n12_ok,q3n13_ok,q3n14_ok,q3n15_ok,q3n16_ok,q3n17_ok,q3n18_ok,q3n19_ok,q3n20_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X5X40X80
