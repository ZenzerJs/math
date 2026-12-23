import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc3 : List Nat := [129,66,40,768]
def q3ac9 : List (List Nat) := [[18,36,320,640],[18,36,576,384],[18,68,288,640],[18,68,544,384],[18,132,288,576],[18,132,544,320],[18,260,160,576],[18,260,544,192],[18,516,160,320],[18,516,288,192],[34,20,320,640],[34,20,576,384],[34,68,272,640],[34,68,528,384],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[130,20,288,576],[130,20,544,320],[130,36,272,576],[130,36,528,320],[130,68,272,544],[130,68,528,288],[130,260,48,576],[130,260,80,544],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,20,544,192],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,48,576],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q3ac9_eq : (opts9.filter (looseApart sc3)) = q3ac9 := by decide +kernel
def q3ac33 : List (List Nat) := [[10,20,320,640],[10,20,576,384],[10,68,272,640],[10,68,528,384],[10,132,272,576],[10,132,528,320],[10,260,80,640],[10,260,144,576],[10,260,528,192],[10,516,80,384],[10,516,144,320],[10,516,272,192],[18,12,320,640],[18,12,576,384],[18,68,264,640],[18,68,520,384],[18,132,264,576],[18,132,520,320],[18,260,72,640],[18,260,136,576],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[130,12,272,576],[130,12,528,320],[130,20,264,576],[130,20,520,320],[130,68,264,528],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,12,80,640],[258,12,144,576],[258,12,528,192],[258,20,72,640],[258,20,136,576],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,20,264,192],[514,68,136,272],[514,68,264,144],[514,132,72,272],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q3ac33_eq : (opts33.filter (looseApart sc3)) = q3ac33 := by decide +kernel
private theorem q3fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q3n0 : List Nat := [12,48,320,640]
def q3n0c9 : List (List Nat) := [[34,20,576,384],[258,20,160,576]]
theorem q3n0c9_eq : shortlistM 9 sc3 q3n0 = q3n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n0c33 : List (List Nat) := [[10,20,576,384]]
theorem q3n0c33_eq : shortlistM 33 sc3 q3n0 = q3n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n0_ok : split4 33 9 sc3 q3n0=true := by
  unfold split4; rw [q3n0c9_eq,q3n0c33_eq]; decide +kernel
def q3n1 : List Nat := [12,48,576,384]
def q3n1c9 : List (List Nat) := [[34,20,320,640],[514,20,160,320]]
theorem q3n1c9_eq : shortlistM 9 sc3 q3n1 = q3n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n1c33 : List (List Nat) := [[10,20,320,640]]
theorem q3n1c33_eq : shortlistM 33 sc3 q3n1 = q3n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n1_ok : split4 33 9 sc3 q3n1=true := by
  unfold split4; rw [q3n1c9_eq,q3n1c33_eq]; decide +kernel
def q3n2 : List Nat := [12,80,288,640]
def q3n2c9 : List (List Nat) := [[258,20,544,192]]
theorem q3n2c9_eq : shortlistM 9 sc3 q3n2 = q3n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n2c33 : List (List Nat) := [[258,20,520,192],[514,20,264,192]]
theorem q3n2c33_eq : shortlistM 33 sc3 q3n2 = q3n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n2_ok : split4 33 9 sc3 q3n2=true := by
  unfold split4; rw [q3n2c9_eq,q3n2c33_eq]; decide +kernel
def q3n3 : List Nat := [12,80,544,384]
def q3n3c9 : List (List Nat) := [[514,20,288,192]]
theorem q3n3c9_eq : shortlistM 9 sc3 q3n3 = q3n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n3c33 : List (List Nat) := [[258,20,520,192],[514,20,264,192]]
theorem q3n3c33_eq : shortlistM 33 sc3 q3n3 = q3n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n3_ok : split4 33 9 sc3 q3n3=true := by
  unfold split4; rw [q3n3c9_eq,q3n3c33_eq]; decide +kernel
def q3n4 : List Nat := [12,144,288,576]
def q3n4c9 : List (List Nat) := [[34,260,528,192],[258,20,544,192],[258,36,528,192],[258,68,528,160],[514,260,48,192],[514,260,80,160]]
theorem q3n4c9_eq : shortlistM 9 sc3 q3n4 = q3n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n4c33 : List (List Nat) := [[258,20,520,192],[258,68,136,528],[514,20,264,192],[514,260,136,80]]
theorem q3n4c33_eq : shortlistM 33 sc3 q3n4 = q3n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n4_ok : split4 33 9 sc3 q3n4=true := by
  unfold split4; rw [q3n4c9_eq,q3n4c33_eq]; decide +kernel
def q3n5 : List Nat := [12,144,544,320]
def q3n5c9 : List (List Nat) := [[34,516,272,192],[258,516,48,192],[258,516,80,160],[514,20,288,192],[514,36,272,192],[514,68,272,160]]
theorem q3n5c9_eq : shortlistM 9 sc3 q3n5 = q3n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n5c33 : List (List Nat) := [[258,20,520,192],[258,516,136,80],[514,20,264,192],[514,68,136,272]]
theorem q3n5c33_eq : shortlistM 33 sc3 q3n5 = q3n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n5_ok : split4 33 9 sc3 q3n5=true := by
  unfold split4; rw [q3n5c9_eq,q3n5c33_eq]; decide +kernel
def q3n6 : List Nat := [12,272,160,576]
def q3n6c9 : List (List Nat) := [[34,132,528,320],[514,132,48,320]]
theorem q3n6c9_eq : shortlistM 9 sc3 q3n6 = q3n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n6c33 : List (List Nat) := [[10,132,528,320],[514,20,136,320]]
theorem q3n6c33_eq : shortlistM 33 sc3 q3n6 = q3n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n6_ok : split4 33 9 sc3 q3n6=true := by
  unfold split4; rw [q3n6c9_eq,q3n6c33_eq]; decide +kernel
def q3n7 : List Nat := [12,272,544,192]
def q3n7c9 : List (List Nat) := [[258,516,80,160],[514,20,160,320]]
theorem q3n7c9_eq : shortlistM 9 sc3 q3n7 = q3n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n7c33 : List (List Nat) := [[258,516,136,80],[514,20,136,320]]
theorem q3n7c33_eq : shortlistM 33 sc3 q3n7 = q3n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n7_ok : split4 33 9 sc3 q3n7=true := by
  unfold split4; rw [q3n7c9_eq,q3n7c33_eq]; decide +kernel
def q3n8 : List Nat := [12,528,160,320]
def q3n8c9 : List (List Nat) := [[34,132,272,576],[258,132,48,576]]
theorem q3n8c9_eq : shortlistM 9 sc3 q3n8 = q3n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n8c33 : List (List Nat) := [[10,132,272,576],[258,20,136,576]]
theorem q3n8c33_eq : shortlistM 33 sc3 q3n8 = q3n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n8_ok : split4 33 9 sc3 q3n8=true := by
  unfold split4; rw [q3n8c9_eq,q3n8c33_eq]; decide +kernel
def q3n9 : List Nat := [12,528,288,192]
def q3n9c9 : List (List Nat) := [[258,20,160,576],[514,260,80,160]]
theorem q3n9c9_eq : shortlistM 9 sc3 q3n9 = q3n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n9c33 : List (List Nat) := [[258,20,136,576],[514,260,136,80]]
theorem q3n9c33_eq : shortlistM 33 sc3 q3n9 = q3n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n9_ok : split4 33 9 sc3 q3n9=true := by
  unfold split4; rw [q3n9c9_eq,q3n9c33_eq]; decide +kernel
def q3n10 : List Nat := [20,72,288,640]
def q3n10c9 : List (List Nat) := [[18,68,544,384],[34,68,528,384]]
theorem q3n10c9_eq : shortlistM 9 sc3 q3n10 = q3n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n10c33 : List (List Nat) := [[18,12,576,384],[18,68,520,384],[258,12,528,192]]
theorem q3n10c33_eq : shortlistM 33 sc3 q3n10 = q3n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n10_ok : split4 33 9 sc3 q3n10=true := by
  unfold split4; rw [q3n10c9_eq,q3n10c33_eq]; decide +kernel
def q3n11 : List Nat := [20,72,544,384]
def q3n11c9 : List (List Nat) := [[18,68,288,640],[34,68,272,640]]
theorem q3n11c9_eq : shortlistM 9 sc3 q3n11 = q3n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n11c33 : List (List Nat) := [[18,12,320,640],[18,68,264,640],[514,12,272,192]]
theorem q3n11c33_eq : shortlistM 33 sc3 q3n11 = q3n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n11_ok : split4 33 9 sc3 q3n11=true := by
  unfold split4; rw [q3n11c9_eq,q3n11c33_eq]; decide +kernel
def q3n12 : List Nat := [20,136,288,576]
def q3n12c9 : List (List Nat) := [[34,260,528,192],[258,36,528,192],[258,68,528,160]]
theorem q3n12c9_eq : shortlistM 9 sc3 q3n12 = q3n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n12c33 : List (List Nat) := [[258,12,528,192]]
theorem q3n12c33_eq : shortlistM 33 sc3 q3n12 = q3n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n12_ok : split4 33 9 sc3 q3n12=true := by
  unfold split4; rw [q3n12c9_eq,q3n12c33_eq]; decide +kernel
def q3n13 : List Nat := [20,136,544,320]
def q3n13c9 : List (List Nat) := [[34,516,272,192],[514,36,272,192],[514,68,272,160]]
theorem q3n13c9_eq : shortlistM 9 sc3 q3n13 = q3n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n13c33 : List (List Nat) := [[514,12,272,192]]
theorem q3n13c33_eq : shortlistM 33 sc3 q3n13 = q3n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n13_ok : split4 33 9 sc3 q3n13=true := by
  unfold split4; rw [q3n13c9_eq,q3n13c33_eq]; decide +kernel
def q3n14 : List Nat := [20,264,160,576]
def q3n14c9 : List (List Nat) := [[18,36,320,640],[18,132,544,320],[34,132,528,320],[258,36,528,192],[514,132,48,320]]
theorem q3n14c9_eq : shortlistM 9 sc3 q3n14 = q3n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n14c33 : List (List Nat) := [[18,12,320,640],[18,132,520,320],[258,12,528,192]]
theorem q3n14c33_eq : shortlistM 33 sc3 q3n14 = q3n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n14_ok : split4 33 9 sc3 q3n14=true := by
  unfold split4; rw [q3n14c9_eq,q3n14c33_eq]; decide +kernel
def q3n15 : List Nat := [20,264,544,192]
def q3n15c9 : List (List Nat) := [[18,68,288,640],[18,516,160,320],[258,516,80,160],[514,68,144,288]]
theorem q3n15c9_eq : shortlistM 9 sc3 q3n15 = q3n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n15c33 : List (List Nat) := [[18,12,320,640],[258,12,80,640],[258,12,144,576],[258,68,520,144],[258,516,72,144],[514,12,144,320]]
theorem q3n15c33_eq : shortlistM 33 sc3 q3n15 = q3n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n15_ok : split4 33 9 sc3 q3n15=true := by
  unfold split4; rw [q3n15c9_eq,q3n15c33_eq]; decide +kernel
def q3n16 : List Nat := [20,520,160,320]
def q3n16c9 : List (List Nat) := [[18,36,576,384],[18,132,288,576],[34,132,272,576],[258,132,48,576],[514,36,272,192]]
theorem q3n16c9_eq : shortlistM 9 sc3 q3n16 = q3n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n16c33 : List (List Nat) := [[18,12,576,384],[18,132,264,576],[514,12,272,192]]
theorem q3n16c33_eq : shortlistM 33 sc3 q3n16 = q3n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n16_ok : split4 33 9 sc3 q3n16=true := by
  unfold split4; rw [q3n16c9_eq,q3n16c33_eq]; decide +kernel
def q3n17 : List Nat := [20,520,288,192]
def q3n17c9 : List (List Nat) := [[18,68,544,384],[18,260,160,576],[258,68,144,544],[514,260,80,160]]
theorem q3n17c9_eq : shortlistM 9 sc3 q3n17 = q3n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n17c33 : List (List Nat) := [[18,12,576,384],[258,12,144,576],[514,12,80,384],[514,12,144,320],[514,68,264,144],[514,260,72,144]]
theorem q3n17c33_eq : shortlistM 33 sc3 q3n17 = q3n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n17_ok : split4 33 9 sc3 q3n17=true := by
  unfold split4; rw [q3n17c9_eq,q3n17c33_eq]; decide +kernel
def q3n18 : List Nat := [36,72,272,640]
def q3n18c9 : List (List Nat) := []
theorem q3n18c9_eq : shortlistM 9 sc3 q3n18 = q3n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n18c33 : List (List Nat) := [[258,68,136,528]]
theorem q3n18c33_eq : shortlistM 33 sc3 q3n18 = q3n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n18_ok : split4 33 9 sc3 q3n18=true := by
  unfold split4; rw [q3n18c9_eq,q3n18c33_eq]; decide +kernel
def q3n19 : List Nat := [36,72,528,384]
def q3n19c9 : List (List Nat) := []
theorem q3n19c9_eq : shortlistM 9 sc3 q3n19 = q3n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n19c33 : List (List Nat) := [[514,68,136,272]]
theorem q3n19c33_eq : shortlistM 33 sc3 q3n19 = q3n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n19_ok : split4 33 9 sc3 q3n19=true := by
  unfold split4; rw [q3n19c9_eq,q3n19c33_eq]; decide +kernel
def q3n20 : List Nat := [36,136,272,576]
def q3n20c9 : List (List Nat) := [[34,132,528,320],[258,68,528,160]]
theorem q3n20c9_eq : shortlistM 9 sc3 q3n20 = q3n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n20c33 : List (List Nat) := [[10,132,528,320],[258,132,72,528]]
theorem q3n20c33_eq : shortlistM 33 sc3 q3n20 = q3n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n20_ok : split4 33 9 sc3 q3n20=true := by
  unfold split4; rw [q3n20c9_eq,q3n20c33_eq]; decide +kernel
def q3n21 : List Nat := [36,136,528,320]
def q3n21c9 : List (List Nat) := [[34,132,272,576],[514,68,272,160]]
theorem q3n21c9_eq : shortlistM 9 sc3 q3n21 = q3n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n21c33 : List (List Nat) := [[10,132,272,576],[514,132,72,272]]
theorem q3n21c33_eq : shortlistM 33 sc3 q3n21 = q3n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n21_ok : split4 33 9 sc3 q3n21=true := by
  unfold split4; rw [q3n21c9_eq,q3n21c33_eq]; decide +kernel
def q3n22 : List Nat := [36,264,80,640]
def q3n22c9 : List (List Nat) := [[258,68,144,544],[258,132,48,576]]
theorem q3n22c9_eq : shortlistM 9 sc3 q3n22 = q3n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n22c33 : List (List Nat) := [[258,12,144,576],[258,68,520,144],[258,132,72,528],[258,516,72,144]]
theorem q3n22c33_eq : shortlistM 33 sc3 q3n22 = q3n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n22_ok : split4 33 9 sc3 q3n22=true := by
  unfold split4; rw [q3n22c9_eq,q3n22c33_eq]; decide +kernel
def q3n23 : List Nat := [36,264,144,576]
def q3n23c9 : List (List Nat) := [[258,68,528,160],[258,132,80,544],[258,516,80,160],[514,132,80,288],[514,260,80,160]]
theorem q3n23c9_eq : shortlistM 9 sc3 q3n23 = q3n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n23c33 : List (List Nat) := [[258,68,136,528],[258,132,520,80],[258,516,136,80],[514,260,136,80]]
theorem q3n23c33_eq : shortlistM 33 sc3 q3n23 = q3n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n23_ok : split4 33 9 sc3 q3n23=true := by
  unfold split4; rw [q3n23c9_eq,q3n23c33_eq]; decide +kernel
def q3n24 : List Nat := [36,264,528,192]
def q3n24c9 : List (List Nat) := [[18,132,288,576],[18,260,160,576],[258,20,160,576],[258,68,144,544],[258,132,80,544],[258,516,80,160],[514,68,144,288],[514,132,80,288],[514,260,80,160]]
theorem q3n24c9_eq : shortlistM 9 sc3 q3n24 = q3n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n24c33 : List (List Nat) := [[10,260,144,576],[18,260,136,576],[258,12,144,576],[258,20,136,576],[258,68,520,144],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,260,72,144],[514,260,136,80]]
theorem q3n24c33_eq : shortlistM 33 sc3 q3n24 = q3n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n24_ok : split4 33 9 sc3 q3n24=true := by
  unfold split4; rw [q3n24c9_eq,q3n24c33_eq]; decide +kernel
def q3n25 : List Nat := [36,520,80,384]
def q3n25c9 : List (List Nat) := [[514,68,144,288],[514,132,48,320]]
theorem q3n25c9_eq : shortlistM 9 sc3 q3n25 = q3n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n25c33 : List (List Nat) := [[514,12,144,320],[514,68,264,144],[514,132,72,272],[514,260,72,144]]
theorem q3n25c33_eq : shortlistM 33 sc3 q3n25 = q3n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n25_ok : split4 33 9 sc3 q3n25=true := by
  unfold split4; rw [q3n25c9_eq,q3n25c33_eq]; decide +kernel
def q3n26 : List Nat := [36,520,144,320]
def q3n26c9 : List (List Nat) := [[258,132,80,544],[258,516,80,160],[514,68,272,160],[514,132,80,288],[514,260,80,160]]
theorem q3n26c9_eq : shortlistM 9 sc3 q3n26 = q3n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n26c33 : List (List Nat) := [[258,516,136,80],[514,68,136,272],[514,132,264,80],[514,260,136,80]]
theorem q3n26c33_eq : shortlistM 33 sc3 q3n26 = q3n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n26_ok : split4 33 9 sc3 q3n26=true := by
  unfold split4; rw [q3n26c9_eq,q3n26c33_eq]; decide +kernel
def q3n27 : List Nat := [36,520,272,192]
def q3n27c9 : List (List Nat) := [[18,132,544,320],[18,516,160,320],[258,68,144,544],[258,132,80,544],[258,516,80,160],[514,20,160,320],[514,68,144,288],[514,132,80,288],[514,260,80,160]]
theorem q3n27c9_eq : shortlistM 9 sc3 q3n27 = q3n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n27c33 : List (List Nat) := [[10,516,144,320],[18,516,136,320],[258,516,72,144],[258,516,136,80],[514,12,144,320],[514,20,136,320],[514,68,264,144],[514,132,264,80],[514,260,72,144],[514,260,136,80]]
theorem q3n27c33_eq : shortlistM 33 sc3 q3n27 = q3n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n27_ok : split4 33 9 sc3 q3n27=true := by
  unfold split4; rw [q3n27c9_eq,q3n27c33_eq]; decide +kernel
def q3n28 : List Nat := [68,136,272,544]
def q3n28c9 : List (List Nat) := [[514,36,144,320]]
theorem q3n28c9_eq : shortlistM 9 sc3 q3n28 = q3n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n28c33 : List (List Nat) := [[10,516,144,320],[258,516,72,144],[514,12,144,320]]
theorem q3n28c33_eq : shortlistM 33 sc3 q3n28 = q3n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n28_ok : split4 33 9 sc3 q3n28=true := by
  unfold split4; rw [q3n28c9_eq,q3n28c33_eq]; decide +kernel
def q3n29 : List Nat := [68,136,528,288]
def q3n29c9 : List (List Nat) := [[258,36,144,576]]
theorem q3n29c9_eq : shortlistM 9 sc3 q3n29 = q3n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n29c33 : List (List Nat) := [[10,260,144,576],[258,12,144,576],[514,260,72,144]]
theorem q3n29c33_eq : shortlistM 33 sc3 q3n29 = q3n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n29_ok : split4 33 9 sc3 q3n29=true := by
  unfold split4; rw [q3n29c9_eq,q3n29c33_eq]; decide +kernel
def q3n30 : List Nat := [68,264,48,640]
def q3n30c9 : List (List Nat) := []
theorem q3n30c9_eq : shortlistM 9 sc3 q3n30 = q3n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n30c33 : List (List Nat) := [[10,20,576,384],[18,12,576,384],[258,12,144,576]]
theorem q3n30c33_eq : shortlistM 33 sc3 q3n30 = q3n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n30_ok : split4 33 9 sc3 q3n30=true := by
  unfold split4; rw [q3n30c9_eq,q3n30c33_eq]; decide +kernel
def q3n31 : List Nat := [68,264,144,544]
def q3n31c9 : List (List Nat) := [[18,516,288,192],[258,36,80,640],[258,36,528,192],[258,516,48,192],[514,20,288,192],[514,36,272,192]]
theorem q3n31c9_eq : shortlistM 9 sc3 q3n31 = q3n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n31c33 : List (List Nat) := [[258,20,520,192],[258,516,136,80]]
theorem q3n31c33_eq : shortlistM 33 sc3 q3n31 = q3n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n31_ok : split4 33 9 sc3 q3n31=true := by
  unfold split4; rw [q3n31c9_eq,q3n31c33_eq]; decide +kernel
def q3n32 : List Nat := [68,264,528,160]
def q3n32c9 : List (List Nat) := [[18,132,288,576],[258,36,144,576],[258,132,48,576]]
theorem q3n32c9_eq : shortlistM 9 sc3 q3n32 = q3n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n32c33 : List (List Nat) := [[10,132,272,576],[258,12,144,576],[258,20,136,576]]
theorem q3n32c33_eq : shortlistM 33 sc3 q3n32 = q3n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n32_ok : split4 33 9 sc3 q3n32=true := by
  unfold split4; rw [q3n32c9_eq,q3n32c33_eq]; decide +kernel
def q3n33 : List Nat := [68,520,48,384]
def q3n33c9 : List (List Nat) := []
theorem q3n33c9_eq : shortlistM 9 sc3 q3n33 = q3n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n33c33 : List (List Nat) := [[10,20,320,640],[18,12,320,640],[514,12,144,320]]
theorem q3n33c33_eq : shortlistM 33 sc3 q3n33 = q3n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n33_ok : split4 33 9 sc3 q3n33=true := by
  unfold split4; rw [q3n33c9_eq,q3n33c33_eq]; decide +kernel
def q3n34 : List Nat := [68,520,144,288]
def q3n34c9 : List (List Nat) := [[18,260,544,192],[258,20,544,192],[258,36,528,192],[514,36,80,384],[514,36,272,192],[514,260,48,192]]
theorem q3n34c9_eq : shortlistM 9 sc3 q3n34 = q3n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n34c33 : List (List Nat) := [[514,20,264,192],[514,260,136,80]]
theorem q3n34c33_eq : shortlistM 33 sc3 q3n34 = q3n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n34_ok : split4 33 9 sc3 q3n34=true := by
  unfold split4; rw [q3n34c9_eq,q3n34c33_eq]; decide +kernel
def q3n35 : List Nat := [68,520,272,160]
def q3n35c9 : List (List Nat) := [[18,132,544,320],[514,36,144,320],[514,132,48,320]]
theorem q3n35c9_eq : shortlistM 9 sc3 q3n35 = q3n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n35c33 : List (List Nat) := [[10,132,528,320],[514,12,144,320],[514,20,136,320]]
theorem q3n35c33_eq : shortlistM 33 sc3 q3n35 = q3n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n35_ok : split4 33 9 sc3 q3n35=true := by
  unfold split4; rw [q3n35c9_eq,q3n35c33_eq]; decide +kernel
def q3n36 : List Nat := [132,72,272,544]
def q3n36c9 : List (List Nat) := [[130,36,528,320]]
theorem q3n36c9_eq : shortlistM 9 sc3 q3n36 = q3n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n36c33 : List (List Nat) := [[130,12,528,320],[130,20,520,320],[130,68,264,528],[130,516,264,80],[258,68,136,528],[258,516,136,80],[514,20,136,320]]
theorem q3n36c33_eq : shortlistM 33 sc3 q3n36 = q3n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n36_ok : split4 33 9 sc3 q3n36=true := by
  unfold split4; rw [q3n36c9_eq,q3n36c33_eq]; decide +kernel
def q3n37 : List Nat := [132,72,528,288]
def q3n37c9 : List (List Nat) := [[130,36,272,576]]
theorem q3n37c9_eq : shortlistM 9 sc3 q3n37 = q3n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n37c33 : List (List Nat) := [[130,12,272,576],[130,20,264,576],[130,68,520,272],[130,260,520,80],[258,20,136,576],[514,68,136,272],[514,260,136,80]]
theorem q3n37c33_eq : shortlistM 33 sc3 q3n37 = q3n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n37_ok : split4 33 9 sc3 q3n37=true := by
  unfold split4; rw [q3n37c9_eq,q3n37c33_eq]; decide +kernel
def q3n38 : List Nat := [132,264,48,576]
def q3n38c9 : List (List Nat) := [[130,36,528,320],[258,36,80,640],[258,68,528,160],[258,516,80,160],[514,20,160,320],[514,260,80,160]]
theorem q3n38c9_eq : shortlistM 9 sc3 q3n38 = q3n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n38c33 : List (List Nat) := [[130,12,528,320],[130,20,520,320],[130,260,520,80],[258,12,80,640]]
theorem q3n38c33_eq : shortlistM 33 sc3 q3n38 = q3n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n38_ok : split4 33 9 sc3 q3n38=true := by
  unfold split4; rw [q3n38c9_eq,q3n38c33_eq]; decide +kernel
def q3n39 : List Nat := [132,264,80,544]
def q3n39c9 : List (List Nat) := [[130,36,272,576],[130,36,528,320],[130,516,48,320],[258,36,144,576],[258,36,528,192],[258,516,48,192],[514,36,144,320],[514,36,272,192]]
theorem q3n39c9_eq : shortlistM 9 sc3 q3n39 = q3n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n39c33 : List (List Nat) := [[130,12,272,576],[130,12,528,320],[130,20,520,320],[130,68,520,272],[130,516,72,272],[258,12,144,576],[258,12,528,192],[258,20,520,192],[258,68,520,144],[258,516,72,144],[514,12,144,320],[514,12,272,192]]
theorem q3n39c33_eq : shortlistM 33 sc3 q3n39 = q3n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n39_ok : split4 33 9 sc3 q3n39=true := by
  unfold split4; rw [q3n39c9_eq,q3n39c33_eq]; decide +kernel
def q3n40 : List Nat := [132,520,48,320]
def q3n40c9 : List (List Nat) := [[130,36,272,576],[258,20,160,576],[258,516,80,160],[514,36,80,384],[514,68,272,160],[514,260,80,160]]
theorem q3n40c9_eq : shortlistM 9 sc3 q3n40 = q3n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n40c33 : List (List Nat) := [[130,12,272,576],[130,20,264,576],[130,516,264,80],[514,12,80,384]]
theorem q3n40c33_eq : shortlistM 33 sc3 q3n40 = q3n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n40_ok : split4 33 9 sc3 q3n40=true := by
  unfold split4; rw [q3n40c9_eq,q3n40c33_eq]; decide +kernel
def q3n41 : List Nat := [132,520,80,288]
def q3n41c9 : List (List Nat) := [[130,36,272,576],[130,36,528,320],[130,260,48,576],[258,36,144,576],[258,36,528,192],[514,36,144,320],[514,36,272,192],[514,260,48,192]]
theorem q3n41c9_eq : shortlistM 9 sc3 q3n41 = q3n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n41c33 : List (List Nat) := [[130,12,272,576],[130,12,528,320],[130,20,264,576],[130,68,264,528],[130,260,72,528],[258,12,144,576],[258,12,528,192],[514,12,144,320],[514,12,272,192],[514,20,264,192],[514,68,264,144],[514,260,72,144]]
theorem q3n41c33_eq : shortlistM 33 sc3 q3n41 = q3n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n41_ok : split4 33 9 sc3 q3n41=true := by
  unfold split4; rw [q3n41c9_eq,q3n41c33_eq]; decide +kernel
def q3n42 : List Nat := [260,72,48,640]
def q3n42c9 : List (List Nat) := [[34,20,576,384],[34,68,528,384]]
theorem q3n42c9_eq : shortlistM 9 sc3 q3n42 = q3n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n42c33 : List (List Nat) := [[10,20,576,384],[10,68,528,384],[18,12,576,384],[18,68,520,384],[18,132,264,576],[130,20,264,576],[130,68,264,528]]
theorem q3n42c33_eq : shortlistM 33 sc3 q3n42 = q3n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n42_ok : split4 33 9 sc3 q3n42=true := by
  unfold split4; rw [q3n42c9_eq,q3n42c33_eq]; decide +kernel
def q3n43 : List Nat := [260,72,144,544]
def q3n43c9 : List (List Nat) := [[18,516,288,192],[34,516,272,192],[130,68,528,288],[130,516,80,288],[258,36,528,192],[514,20,288,192],[514,36,272,192]]
theorem q3n43c9_eq : shortlistM 9 sc3 q3n43 = q3n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n43c33 : List (List Nat) := [[18,516,264,192],[130,68,264,528],[130,68,520,272],[130,516,264,80],[258,20,520,192],[258,68,136,528],[258,516,136,80],[514,20,264,192],[514,68,136,272]]
theorem q3n43c33_eq : shortlistM 33 sc3 q3n43 = q3n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n43_ok : split4 33 9 sc3 q3n43=true := by
  unfold split4; rw [q3n43c9_eq,q3n43c33_eq]; decide +kernel
def q3n44 : List Nat := [260,72,528,160]
def q3n44c9 : List (List Nat) := [[18,132,288,576],[34,132,272,576],[130,20,288,576],[130,36,272,576]]
theorem q3n44c9_eq : shortlistM 9 sc3 q3n44 = q3n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n44c33 : List (List Nat) := [[10,132,272,576],[18,132,264,576],[130,12,272,576],[130,20,264,576],[258,20,136,576]]
theorem q3n44c33_eq : shortlistM 33 sc3 q3n44 = q3n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n44_ok : split4 33 9 sc3 q3n44=true := by
  unfold split4; rw [q3n44c9_eq,q3n44c33_eq]; decide +kernel
def q3n45 : List Nat := [260,136,48,576]
def q3n45c9 : List (List Nat) := [[34,132,528,320],[130,36,528,320],[130,68,528,288]]
theorem q3n45c9_eq : shortlistM 9 sc3 q3n45 = q3n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n45c33 : List (List Nat) := [[10,132,528,320],[130,12,528,320],[130,68,264,528]]
theorem q3n45c33_eq : shortlistM 33 sc3 q3n45 = q3n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n45_ok : split4 33 9 sc3 q3n45=true := by
  unfold split4; rw [q3n45c9_eq,q3n45c33_eq]; decide +kernel
def q3n46 : List Nat := [260,136,80,544]
def q3n46c9 : List (List Nat) := [[34,516,144,320],[34,516,272,192],[130,36,272,576],[130,36,528,320],[130,68,528,288],[258,36,144,576],[258,36,528,192],[514,36,144,320],[514,36,272,192],[514,68,144,288]]
theorem q3n46c9_eq : shortlistM 9 sc3 q3n46 = q3n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n46c33 : List (List Nat) := [[10,516,144,320],[10,516,272,192],[130,12,272,576],[130,12,528,320],[130,68,264,528],[130,68,520,272],[130,516,72,272],[258,12,144,576],[258,12,528,192],[258,68,520,144],[258,516,72,144],[514,12,144,320],[514,12,272,192],[514,68,264,144]]
theorem q3n46c33_eq : shortlistM 33 sc3 q3n46 = q3n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n46_ok : split4 33 9 sc3 q3n46=true := by
  unfold split4; rw [q3n46c9_eq,q3n46c33_eq]; decide +kernel
def q3n47 : List Nat := [260,520,48,192]
def q3n47c9 : List (List Nat) := [[18,132,288,576],[130,20,288,576],[130,516,80,288],[514,68,144,288],[514,132,80,288]]
theorem q3n47c9_eq : shortlistM 9 sc3 q3n47 = q3n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n47c33 : List (List Nat) := [[10,20,576,384],[10,516,80,384],[10,516,144,320],[18,12,576,384],[18,132,264,576],[130,20,264,576],[130,516,264,80],[258,12,144,576],[514,12,80,384],[514,12,144,320],[514,68,264,144],[514,132,264,80]]
theorem q3n47c33_eq : shortlistM 33 sc3 q3n47 = q3n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n47_ok : split4 33 9 sc3 q3n47=true := by
  unfold split4; rw [q3n47c9_eq,q3n47c33_eq]; decide +kernel
def q3n48 : List Nat := [260,520,80,160]
def q3n48c9 : List (List Nat) := [[18,132,288,576],[34,132,272,576],[34,132,528,320],[130,20,288,576],[130,36,272,576],[130,36,528,320],[258,36,144,576],[258,36,528,192],[258,132,48,576],[514,20,288,192],[514,36,144,320],[514,36,272,192],[514,132,48,320]]
theorem q3n48c9_eq : shortlistM 9 sc3 q3n48 = q3n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n48c33 : List (List Nat) := [[10,132,272,576],[10,132,528,320],[18,132,264,576],[130,12,272,576],[130,12,528,320],[130,20,264,576],[258,12,144,576],[258,12,528,192],[514,12,144,320],[514,12,272,192],[514,20,264,192]]
theorem q3n48c33_eq : shortlistM 33 sc3 q3n48 = q3n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n48_ok : split4 33 9 sc3 q3n48=true := by
  unfold split4; rw [q3n48c9_eq,q3n48c33_eq]; decide +kernel
def q3n49 : List Nat := [516,72,48,384]
def q3n49c9 : List (List Nat) := [[34,20,320,640],[34,68,272,640]]
theorem q3n49c9_eq : shortlistM 9 sc3 q3n49 = q3n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n49c33 : List (List Nat) := [[10,20,320,640],[10,68,272,640],[18,12,320,640],[18,68,264,640],[18,132,520,320],[130,20,520,320],[130,68,520,272]]
theorem q3n49c33_eq : shortlistM 33 sc3 q3n49 = q3n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n49_ok : split4 33 9 sc3 q3n49=true := by
  unfold split4; rw [q3n49c9_eq,q3n49c33_eq]; decide +kernel
def q3n50 : List Nat := [516,72,144,288]
def q3n50c9 : List (List Nat) := [[18,260,544,192],[34,260,528,192],[130,68,272,544],[130,260,80,544],[258,20,544,192],[258,36,528,192],[514,36,272,192]]
theorem q3n50c9_eq : shortlistM 9 sc3 q3n50 = q3n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n50c33 : List (List Nat) := [[18,260,520,192],[130,68,264,528],[130,68,520,272],[130,260,520,80],[258,20,520,192],[258,68,136,528],[514,20,264,192],[514,68,136,272],[514,260,136,80]]
theorem q3n50c33_eq : shortlistM 33 sc3 q3n50 = q3n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n50_ok : split4 33 9 sc3 q3n50=true := by
  unfold split4; rw [q3n50c9_eq,q3n50c33_eq]; decide +kernel
def q3n51 : List Nat := [516,72,272,160]
def q3n51c9 : List (List Nat) := [[18,132,544,320],[34,132,528,320],[130,20,544,320],[130,36,528,320]]
theorem q3n51c9_eq : shortlistM 9 sc3 q3n51 = q3n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n51c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[130,12,528,320],[130,20,520,320],[514,20,136,320]]
theorem q3n51c33_eq : shortlistM 33 sc3 q3n51 = q3n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n51_ok : split4 33 9 sc3 q3n51=true := by
  unfold split4; rw [q3n51c9_eq,q3n51c33_eq]; decide +kernel
def q3n52 : List Nat := [516,136,48,320]
def q3n52c9 : List (List Nat) := [[34,132,272,576],[130,36,272,576],[130,68,272,544]]
theorem q3n52c9_eq : shortlistM 9 sc3 q3n52 = q3n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n52c33 : List (List Nat) := [[10,132,272,576],[130,12,272,576],[130,68,520,272]]
theorem q3n52c33_eq : shortlistM 33 sc3 q3n52 = q3n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n52_ok : split4 33 9 sc3 q3n52=true := by
  unfold split4; rw [q3n52c9_eq,q3n52c33_eq]; decide +kernel
def q3n53 : List Nat := [516,136,80,288]
def q3n53c9 : List (List Nat) := [[34,260,144,576],[34,260,528,192],[130,36,272,576],[130,36,528,320],[130,68,272,544],[258,36,144,576],[258,36,528,192],[258,68,144,544],[514,36,144,320],[514,36,272,192]]
theorem q3n53c9_eq : shortlistM 9 sc3 q3n53 = q3n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n53c33 : List (List Nat) := [[10,260,144,576],[10,260,528,192],[130,12,272,576],[130,12,528,320],[130,68,264,528],[130,68,520,272],[130,260,72,528],[258,12,144,576],[258,12,528,192],[258,68,520,144],[514,12,144,320],[514,12,272,192],[514,68,264,144],[514,260,72,144]]
theorem q3n53c33_eq : shortlistM 33 sc3 q3n53 = q3n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n53_ok : split4 33 9 sc3 q3n53=true := by
  unfold split4; rw [q3n53c9_eq,q3n53c33_eq]; decide +kernel
def q3n54 : List Nat := [516,264,48,192]
def q3n54c9 : List (List Nat) := [[18,132,544,320],[130,20,544,320],[130,260,80,544],[258,68,144,544],[258,132,80,544]]
theorem q3n54c9_eq : shortlistM 9 sc3 q3n54 = q3n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n54c33 : List (List Nat) := [[10,20,320,640],[10,260,80,640],[10,260,144,576],[18,12,320,640],[18,132,520,320],[130,20,520,320],[130,260,520,80],[258,12,80,640],[258,12,144,576],[258,68,520,144],[258,132,520,80],[514,12,144,320]]
theorem q3n54c33_eq : shortlistM 33 sc3 q3n54 = q3n54c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n54_ok : split4 33 9 sc3 q3n54=true := by
  unfold split4; rw [q3n54c9_eq,q3n54c33_eq]; decide +kernel
def q3n55 : List Nat := [516,264,80,160]
def q3n55c9 : List (List Nat) := [[18,132,544,320],[34,132,272,576],[34,132,528,320],[130,20,544,320],[130,36,272,576],[130,36,528,320],[258,20,544,192],[258,36,144,576],[258,36,528,192],[258,132,48,576],[514,36,144,320],[514,36,272,192],[514,132,48,320]]
theorem q3n55c9_eq : shortlistM 9 sc3 q3n55 = q3n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac9_eq]; decide +kernel
def q3n55c33 : List (List Nat) := [[10,132,272,576],[10,132,528,320],[18,132,520,320],[130,12,272,576],[130,12,528,320],[130,20,520,320],[258,12,144,576],[258,12,528,192],[258,20,520,192],[514,12,144,320],[514,12,272,192]]
theorem q3n55c33_eq : shortlistM 33 sc3 q3n55 = q3n55c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q3fuse, q3ac33_eq]; decide +kernel
theorem q3n55_ok : split4 33 9 sc3 q3n55=true := by
  unfold split4; rw [q3n55c9_eq,q3n55c33_eq]; decide +kernel
theorem q3neighbors : (okMatch 4 (domain 3)).filter (looseApart sc3) = [q3n0,q3n1,q3n2,q3n3,q3n4,q3n5,q3n6,q3n7,q3n8,q3n9,q3n10,q3n11,q3n12,q3n13,q3n14,q3n15,q3n16,q3n17,q3n18,q3n19,q3n20,q3n21,q3n22,q3n23,q3n24,q3n25,q3n26,q3n27,q3n28,q3n29,q3n30,q3n31,q3n32,q3n33,q3n34,q3n35,q3n36,q3n37,q3n38,q3n39,q3n40,q3n41,q3n42,q3n43,q3n44,q3n45,q3n46,q3n47,q3n48,q3n49,q3n50,q3n51,q3n52,q3n53,q3n54,q3n55] := by rw [opts3_eq]; decide +kernel
theorem q3ok : checkFirst4 33 3 9 sc3=true := by
  unfold checkFirst4; rw [q3neighbors]; simp only [List.all_cons,List.all_nil,q3n0_ok,q3n1_ok,q3n2_ok,q3n3_ok,q3n4_ok,q3n5_ok,q3n6_ok,q3n7_ok,q3n8_ok,q3n9_ok,q3n10_ok,q3n11_ok,q3n12_ok,q3n13_ok,q3n14_ok,q3n15_ok,q3n16_ok,q3n17_ok,q3n18_ok,q3n19_ok,q3n20_ok,q3n21_ok,q3n22_ok,q3n23_ok,q3n24_ok,q3n25_ok,q3n26_ok,q3n27_ok,q3n28_ok,q3n29_ok,q3n30_ok,q3n31_ok,q3n32_ok,q3n33_ok,q3n34_ok,q3n35_ok,q3n36_ok,q3n37_ok,q3n38_ok,q3n39_ok,q3n40_ok,q3n41_ok,q3n42_ok,q3n43_ok,q3n44_ok,q3n45_ok,q3n46_ok,q3n47_ok,q3n48_ok,q3n49_ok,q3n50_ok,q3n51_ok,q3n52_ok,q3n53_ok,q3n54_ok,q3n55_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
