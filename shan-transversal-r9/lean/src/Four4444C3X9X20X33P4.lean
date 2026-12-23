import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc4 : List Nat := [129,66,264,544]
def q4ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,36,576,384],[18,68,160,768],[18,68,288,640],[18,132,288,576],[18,260,160,576],[18,516,160,320],[18,516,288,192],[34,20,192,768],[34,20,320,640],[34,20,576,384],[34,68,144,768],[34,68,272,640],[34,68,528,384],[34,132,80,768],[34,132,272,576],[34,132,528,320],[34,260,80,640],[34,260,144,576],[34,260,528,192],[34,516,80,384],[34,516,144,320],[34,516,272,192],[130,20,288,576],[130,36,80,768],[130,36,272,576],[130,36,528,320],[130,68,48,768],[130,68,528,288],[130,260,48,576],[130,516,48,320],[130,516,80,288],[258,20,160,576],[258,36,80,640],[258,36,144,576],[258,36,528,192],[258,68,48,640],[258,68,528,160],[258,132,48,576],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q4ac9_eq : (opts9.filter (looseApart sc4)) = q4ac9 := by decide +kernel
def q4ac33 : List (List Nat) := [[10,20,192,768],[10,20,320,640],[10,20,576,384],[10,68,144,768],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,272,576],[10,132,528,320],[10,260,80,640],[10,260,144,576],[10,260,528,192],[10,516,80,384],[10,516,144,320],[10,516,272,192],[18,12,192,768],[18,12,320,640],[18,12,576,384],[18,68,136,768],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,136,576],[18,260,520,192],[18,516,72,384],[18,516,136,320],[130,12,80,768],[130,12,272,576],[130,12,528,320],[130,20,72,768],[130,20,520,320],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[258,12,80,640],[258,12,144,576],[258,12,528,192],[258,20,72,640],[258,20,136,576],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,68,136,272],[514,132,72,272],[514,260,72,144],[514,260,136,80]]
theorem q4ac33_eq : (opts33.filter (looseApart sc4)) = q4ac33 := by decide +kernel
private theorem q4fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q4n0 : List Nat := [12,48,192,768]
def q4n0c9 : List (List Nat) := [[34,516,80,384],[34,516,144,320],[130,516,80,288],[514,68,144,288]]
theorem q4n0c9_eq : shortlistM 9 sc4 q4n0 = q4n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n0c33 : List (List Nat) := [[10,516,80,384],[10,516,144,320],[18,68,520,384],[18,516,72,384],[18,516,136,320],[130,20,520,320],[514,20,72,384],[514,20,136,320]]
theorem q4n0c33_eq : shortlistM 33 sc4 q4n0 = q4n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n0_ok : split4 33 9 sc4 q4n0=true := by
  unfold split4; rw [q4n0c9_eq,q4n0c33_eq]; decide +kernel
def q4n1 : List Nat := [12,48,320,640]
def q4n1c9 : List (List Nat) := [[34,68,528,384],[258,68,528,160],[514,68,272,160]]
theorem q4n1c9_eq : shortlistM 9 sc4 q4n1 = q4n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n1c33 : List (List Nat) := [[10,68,528,384]]
theorem q4n1c33_eq : shortlistM 33 sc4 q4n1 = q4n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n1_ok : split4 33 9 sc4 q4n1=true := by
  unfold split4; rw [q4n1c9_eq,q4n1c33_eq]; decide +kernel
def q4n2 : List Nat := [12,48,576,384]
def q4n2c9 : List (List Nat) := [[34,132,528,320]]
theorem q4n2c9_eq : shortlistM 9 sc4 q4n2 = q4n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n2c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[130,20,520,320],[514,20,136,320]]
theorem q4n2c33_eq : shortlistM 33 sc4 q4n2 = q4n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n2_ok : split4 33 9 sc4 q4n2=true := by
  unfold split4; rw [q4n2c9_eq,q4n2c33_eq]; decide +kernel
def q4n3 : List Nat := [12,80,160,768]
def q4n3c9 : List (List Nat) := [[514,20,288,192],[514,68,144,288]]
theorem q4n3c9_eq : shortlistM 9 sc4 q4n3 = q4n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n3c33 : List (List Nat) := [[130,20,520,320],[130,68,520,272],[258,20,520,192],[258,68,520,144]]
theorem q4n3c33_eq : shortlistM 33 sc4 q4n3 = q4n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n3_ok : split4 33 9 sc4 q4n3=true := by
  unfold split4; rw [q4n3c9_eq,q4n3c33_eq]; decide +kernel
def q4n4 : List Nat := [12,80,288,640]
def q4n4c9 : List (List Nat) := [[34,68,144,768]]
theorem q4n4c9_eq : shortlistM 9 sc4 q4n4 = q4n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n4c33 : List (List Nat) := [[10,68,144,768],[130,68,520,272],[258,68,520,144]]
theorem q4n4c33_eq : shortlistM 33 sc4 q4n4 = q4n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n4_ok : split4 33 9 sc4 q4n4=true := by
  unfold split4; rw [q4n4c9_eq,q4n4c33_eq]; decide +kernel
def q4n5 : List Nat := [12,144,288,576]
def q4n5c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[34,68,528,384],[34,260,528,192],[130,36,80,768],[258,36,528,192]]
theorem q4n5c9_eq : shortlistM 9 sc4 q4n5 = q4n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n5c33 : List (List Nat) := [[10,20,192,768],[10,68,528,384],[10,260,528,192],[18,68,136,768],[18,68,520,384],[18,260,520,192],[130,68,520,272],[130,260,520,80],[258,20,520,192],[258,68,136,528]]
theorem q4n5c33_eq : shortlistM 33 sc4 q4n5 = q4n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n5_ok : split4 33 9 sc4 q4n5=true := by
  unfold split4; rw [q4n5c9_eq,q4n5c33_eq]; decide +kernel
def q4n6 : List Nat := [12,272,160,576]
def q4n6c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[34,20,320,640]]
theorem q4n6c9_eq : shortlistM 9 sc4 q4n6 = q4n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n6c33 : List (List Nat) := [[10,20,320,640],[18,68,520,384],[18,132,520,320],[130,20,520,320]]
theorem q4n6c33_eq : shortlistM 33 sc4 q4n6 = q4n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n6_ok : split4 33 9 sc4 q4n6=true := by
  unfold split4; rw [q4n6c9_eq,q4n6c33_eq]; decide +kernel
def q4n7 : List Nat := [12,528,160,320]
def q4n7c9 : List (List Nat) := [[18,68,288,640],[34,68,272,640],[258,68,48,640],[514,68,48,384]]
theorem q4n7c9_eq : shortlistM 9 sc4 q4n7 = q4n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n7c33 : List (List Nat) := [[10,68,272,640],[18,68,520,384],[258,20,72,640],[514,20,72,384]]
theorem q4n7c33_eq : shortlistM 33 sc4 q4n7 = q4n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n7_ok : split4 33 9 sc4 q4n7=true := by
  unfold split4; rw [q4n7c9_eq,q4n7c33_eq]; decide +kernel
def q4n8 : List Nat := [12,528,288,192]
def q4n8c9 : List (List Nat) := [[18,36,576,384],[34,20,576,384],[34,68,144,768],[514,36,80,384],[514,36,144,320]]
theorem q4n8c9_eq : shortlistM 9 sc4 q4n8 = q4n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n8c33 : List (List Nat) := [[10,20,576,384],[10,68,144,768],[18,68,136,768],[18,68,520,384],[514,20,72,384],[514,20,136,320]]
theorem q4n8c33_eq : shortlistM 33 sc4 q4n8 = q4n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n8_ok : split4 33 9 sc4 q4n8=true := by
  unfold split4; rw [q4n8c9_eq,q4n8c33_eq]; decide +kernel
def q4n9 : List Nat := [20,40,192,768]
def q4n9c9 : List (List Nat) := [[34,516,80,384],[34,516,144,320]]
theorem q4n9c9_eq : shortlistM 9 sc4 q4n9 = q4n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n9c33 : List (List Nat) := [[10,516,80,384],[10,516,144,320],[18,12,576,384],[18,68,520,384],[18,516,72,384],[18,516,136,320]]
theorem q4n9c33_eq : shortlistM 33 sc4 q4n9 = q4n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n9_ok : split4 33 9 sc4 q4n9=true := by
  unfold split4; rw [q4n9c9_eq,q4n9c33_eq]; decide +kernel
def q4n10 : List Nat := [20,40,320,640]
def q4n10c9 : List (List Nat) := [[34,68,528,384],[34,516,272,192],[258,68,528,160]]
theorem q4n10c9_eq : shortlistM 9 sc4 q4n10 = q4n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n10c33 : List (List Nat) := [[10,68,528,384],[10,516,272,192],[258,12,528,192]]
theorem q4n10c33_eq : shortlistM 33 sc4 q4n10 = q4n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n10_ok : split4 33 9 sc4 q4n10=true := by
  unfold split4; rw [q4n10c9_eq,q4n10c33_eq]; decide +kernel
def q4n11 : List Nat := [20,40,576,384]
def q4n11c9 : List (List Nat) := [[34,132,528,320],[34,260,528,192]]
theorem q4n11c9_eq : shortlistM 9 sc4 q4n11 = q4n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n11c33 : List (List Nat) := [[10,132,528,320],[10,260,528,192],[18,12,192,768],[18,132,520,320],[18,260,520,192],[258,12,528,192]]
theorem q4n11c33_eq : shortlistM 33 sc4 q4n11 = q4n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n11_ok : split4 33 9 sc4 q4n11=true := by
  unfold split4; rw [q4n11c9_eq,q4n11c33_eq]; decide +kernel
def q4n12 : List Nat := [20,72,160,768]
def q4n12c9 : List (List Nat) := []
theorem q4n12c9_eq : shortlistM 9 sc4 q4n12 = q4n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n12c33 : List (List Nat) := []
theorem q4n12c33_eq : shortlistM 33 sc4 q4n12 = q4n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n12_ok : split4 33 9 sc4 q4n12=true := by
  unfold split4; rw [q4n12c9_eq,q4n12c33_eq]; decide +kernel
def q4n13 : List Nat := [20,72,288,640]
def q4n13c9 : List (List Nat) := [[258,68,528,160]]
theorem q4n13c9_eq : shortlistM 9 sc4 q4n13 = q4n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n13c33 : List (List Nat) := [[258,12,528,192],[258,68,136,528]]
theorem q4n13c33_eq : shortlistM 33 sc4 q4n13 = q4n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n13_ok : split4 33 9 sc4 q4n13=true := by
  unfold split4; rw [q4n13c9_eq,q4n13c33_eq]; decide +kernel
def q4n14 : List Nat := [20,136,288,576]
def q4n14c9 : List (List Nat) := [[18,36,192,768],[34,68,528,384],[34,260,528,192],[258,36,528,192]]
theorem q4n14c9_eq : shortlistM 9 sc4 q4n14 = q4n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n14c33 : List (List Nat) := [[10,68,528,384],[10,260,528,192],[18,12,192,768],[18,68,520,384],[18,260,520,192],[258,12,528,192]]
theorem q4n14c33_eq : shortlistM 33 sc4 q4n14 = q4n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n14_ok : split4 33 9 sc4 q4n14=true := by
  unfold split4; rw [q4n14c9_eq,q4n14c33_eq]; decide +kernel
def q4n15 : List Nat := [20,520,160,320]
def q4n15c9 : List (List Nat) := []
theorem q4n15c9_eq : shortlistM 9 sc4 q4n15 = q4n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n15c33 : List (List Nat) := []
theorem q4n15c33_eq : shortlistM 33 sc4 q4n15 = q4n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n15_ok : split4 33 9 sc4 q4n15=true := by
  unfold split4; rw [q4n15c9_eq,q4n15c33_eq]; decide +kernel
def q4n16 : List Nat := [20,520,288,192]
def q4n16c9 : List (List Nat) := [[18,36,576,384],[18,68,160,768],[34,68,144,768]]
theorem q4n16c9_eq : shortlistM 9 sc4 q4n16 = q4n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n16c33 : List (List Nat) := [[10,68,144,768],[18,12,576,384],[18,68,136,768]]
theorem q4n16c33_eq : shortlistM 33 sc4 q4n16 = q4n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n16_ok : split4 33 9 sc4 q4n16=true := by
  unfold split4; rw [q4n16c9_eq,q4n16c33_eq]; decide +kernel
def q4n17 : List Nat := [36,72,144,768]
def q4n17c9 : List (List Nat) := [[34,260,528,192],[130,68,528,288]]
theorem q4n17c9_eq : shortlistM 9 sc4 q4n17 = q4n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n17c33 : List (List Nat) := [[10,260,528,192],[18,260,520,192],[130,260,520,80],[258,12,528,192],[258,20,520,192],[258,68,136,528]]
theorem q4n17c33_eq : shortlistM 33 sc4 q4n17 = q4n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n17_ok : split4 33 9 sc4 q4n17=true := by
  unfold split4; rw [q4n17c9_eq,q4n17c33_eq]; decide +kernel
def q4n18 : List Nat := [36,72,272,640]
def q4n18c9 : List (List Nat) := [[34,132,528,320],[258,68,528,160]]
theorem q4n18c9_eq : shortlistM 9 sc4 q4n18 = q4n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n18c33 : List (List Nat) := [[10,132,528,320],[130,12,528,320]]
theorem q4n18c33_eq : shortlistM 33 sc4 q4n18 = q4n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n18_ok : split4 33 9 sc4 q4n18=true := by
  unfold split4; rw [q4n18c9_eq,q4n18c33_eq]; decide +kernel
def q4n19 : List Nat := [36,72,528,384]
def q4n19c9 : List (List Nat) := []
theorem q4n19c9_eq : shortlistM 9 sc4 q4n19 = q4n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n19c33 : List (List Nat) := [[18,260,136,576],[258,20,136,576],[514,20,136,320]]
theorem q4n19c33_eq : shortlistM 33 sc4 q4n19 = q4n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n19_ok : split4 33 9 sc4 q4n19=true := by
  unfold split4; rw [q4n19c9_eq,q4n19c33_eq]; decide +kernel
def q4n20 : List Nat := [36,136,80,768]
def q4n20c9 : List (List Nat) := [[18,516,288,192],[34,260,144,576],[34,260,528,192],[130,20,288,576],[130,68,528,288],[130,260,48,576],[258,516,48,192],[514,20,288,192],[514,68,144,288],[514,260,48,192]]
theorem q4n20c9_eq : shortlistM 9 sc4 q4n20 = q4n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n20c33 : List (List Nat) := [[10,260,144,576],[10,260,528,192],[18,260,520,192],[130,260,72,528],[258,12,144,576],[258,12,528,192],[258,20,520,192],[258,68,520,144],[258,516,72,144],[514,260,72,144]]
theorem q4n20c33_eq : shortlistM 33 sc4 q4n20 = q4n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n20_ok : split4 33 9 sc4 q4n20=true := by
  unfold split4; rw [q4n20c9_eq,q4n20c33_eq]; decide +kernel
def q4n21 : List Nat := [36,136,272,576]
def q4n21c9 : List (List Nat) := [[130,68,528,288]]
theorem q4n21c9_eq : shortlistM 9 sc4 q4n21 = q4n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n21c33 : List (List Nat) := []
theorem q4n21c33_eq : shortlistM 33 sc4 q4n21 = q4n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n21_ok : split4 33 9 sc4 q4n21=true := by
  unfold split4; rw [q4n21c9_eq,q4n21c33_eq]; decide +kernel
def q4n22 : List Nat := [36,136,528,320]
def q4n22c9 : List (List Nat) := []
theorem q4n22c9_eq : shortlistM 9 sc4 q4n22 = q4n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n22c33 : List (List Nat) := []
theorem q4n22c33_eq : shortlistM 33 sc4 q4n22 = q4n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n22_ok : split4 33 9 sc4 q4n22=true := by
  unfold split4; rw [q4n22c9_eq,q4n22c33_eq]; decide +kernel
def q4n23 : List Nat := [36,520,80,384]
def q4n23c9 : List (List Nat) := [[18,132,288,576],[34,132,272,576],[34,132,528,320],[34,260,144,576],[34,260,528,192],[130,20,288,576],[130,260,48,576],[258,132,48,576],[514,20,288,192],[514,132,48,320],[514,260,48,192]]
theorem q4n23c9_eq : shortlistM 9 sc4 q4n23 = q4n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n23c33 : List (List Nat) := [[10,132,272,576],[10,132,528,320],[10,260,144,576],[10,260,528,192],[130,12,272,576],[130,12,528,320],[258,12,144,576],[258,12,528,192],[514,12,144,320],[514,12,272,192]]
theorem q4n23c33_eq : shortlistM 33 sc4 q4n23 = q4n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n23_ok : split4 33 9 sc4 q4n23=true := by
  unfold split4; rw [q4n23c9_eq,q4n23c33_eq]; decide +kernel
def q4n24 : List Nat := [36,520,144,320]
def q4n24c9 : List (List Nat) := [[34,260,528,192],[258,68,528,160]]
theorem q4n24c9_eq : shortlistM 9 sc4 q4n24 = q4n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n24c33 : List (List Nat) := [[10,260,528,192],[258,12,528,192]]
theorem q4n24c33_eq : shortlistM 33 sc4 q4n24 = q4n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n24_ok : split4 33 9 sc4 q4n24=true := by
  unfold split4; rw [q4n24c9_eq,q4n24c33_eq]; decide +kernel
def q4n25 : List Nat := [36,520,272,192]
def q4n25c9 : List (List Nat) := [[18,132,288,576],[18,516,160,320],[34,516,144,320],[130,20,288,576],[130,516,80,288],[514,20,160,320],[514,68,144,288],[514,132,80,288]]
theorem q4n25c9_eq : shortlistM 9 sc4 q4n25 = q4n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n25c33 : List (List Nat) := [[10,516,144,320],[514,12,144,320]]
theorem q4n25c33_eq : shortlistM 33 sc4 q4n25 = q4n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n25_ok : split4 33 9 sc4 q4n25=true := by
  unfold split4; rw [q4n25c9_eq,q4n25c33_eq]; decide +kernel
def q4n26 : List Nat := [68,40,144,768]
def q4n26c9 : List (List Nat) := [[34,260,80,640],[34,260,528,192]]
theorem q4n26c9_eq : shortlistM 9 sc4 q4n26 = q4n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n26c33 : List (List Nat) := [[10,260,80,640],[10,260,528,192],[18,260,520,192]]
theorem q4n26c33_eq : shortlistM 33 sc4 q4n26 = q4n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n26_ok : split4 33 9 sc4 q4n26=true := by
  unfold split4; rw [q4n26c9_eq,q4n26c33_eq]; decide +kernel
def q4n27 : List Nat := [68,40,272,640]
def q4n27c9 : List (List Nat) := [[34,132,528,320],[34,516,144,320]]
theorem q4n27c9_eq : shortlistM 9 sc4 q4n27 = q4n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n27c33 : List (List Nat) := [[10,132,528,320],[10,516,144,320],[514,12,144,320]]
theorem q4n27c33_eq : shortlistM 33 sc4 q4n27 = q4n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n27_ok : split4 33 9 sc4 q4n27=true := by
  unfold split4; rw [q4n27c9_eq,q4n27c33_eq]; decide +kernel
def q4n28 : List Nat := [68,40,528,384]
def q4n28c9 : List (List Nat) := [[34,20,320,640],[34,260,144,576]]
theorem q4n28c9_eq : shortlistM 9 sc4 q4n28 = q4n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n28c33 : List (List Nat) := [[10,20,320,640],[10,260,144,576],[18,12,320,640],[18,260,136,576],[514,12,144,320],[514,20,136,320]]
theorem q4n28c33_eq : shortlistM 33 sc4 q4n28 = q4n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n28_ok : split4 33 9 sc4 q4n28=true := by
  unfold split4; rw [q4n28c9_eq,q4n28c33_eq]; decide +kernel
def q4n29 : List Nat := [68,136,48,768]
def q4n29c9 : List (List Nat) := []
theorem q4n29c9_eq : shortlistM 9 sc4 q4n29 = q4n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n29c33 : List (List Nat) := [[514,260,72,144]]
theorem q4n29c33_eq : shortlistM 33 sc4 q4n29 = q4n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n29_ok : split4 33 9 sc4 q4n29=true := by
  unfold split4; rw [q4n29c9_eq,q4n29c33_eq]; decide +kernel
def q4n30 : List Nat := [68,136,528,288]
def q4n30c9 : List (List Nat) := [[34,260,144,576]]
theorem q4n30c9_eq : shortlistM 9 sc4 q4n30 = q4n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n30c33 : List (List Nat) := [[10,260,144,576],[514,260,72,144]]
theorem q4n30c33_eq : shortlistM 33 sc4 q4n30 = q4n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n30_ok : split4 33 9 sc4 q4n30=true := by
  unfold split4; rw [q4n30c9_eq,q4n30c33_eq]; decide +kernel
def q4n31 : List Nat := [68,520,48,384]
def q4n31c9 : List (List Nat) := [[34,132,528,320],[514,20,160,320]]
theorem q4n31c9_eq : shortlistM 9 sc4 q4n31 = q4n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n31c33 : List (List Nat) := [[10,132,528,320],[514,12,144,320],[514,20,136,320]]
theorem q4n31c33_eq : shortlistM 33 sc4 q4n31 = q4n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n31_ok : split4 33 9 sc4 q4n31=true := by
  unfold split4; rw [q4n31c9_eq,q4n31c33_eq]; decide +kernel
def q4n32 : List Nat := [68,520,144,288]
def q4n32c9 : List (List Nat) := [[18,36,192,768],[34,20,192,768],[34,260,528,192]]
theorem q4n32c9_eq : shortlistM 9 sc4 q4n32 = q4n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n32c33 : List (List Nat) := [[10,20,192,768],[10,260,528,192],[18,12,192,768]]
theorem q4n32c33_eq : shortlistM 33 sc4 q4n32 = q4n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n32_ok : split4 33 9 sc4 q4n32=true := by
  unfold split4; rw [q4n32c9_eq,q4n32c33_eq]; decide +kernel
def q4n33 : List Nat := [68,520,272,160]
def q4n33c9 : List (List Nat) := [[18,36,320,640],[34,20,320,640],[514,36,144,320],[514,132,48,320]]
theorem q4n33c9_eq : shortlistM 9 sc4 q4n33 = q4n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n33c33 : List (List Nat) := [[10,20,320,640],[18,12,320,640],[514,12,144,320]]
theorem q4n33c33_eq : shortlistM 33 sc4 q4n33 = q4n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n33_ok : split4 33 9 sc4 q4n33=true := by
  unfold split4; rw [q4n33c9_eq,q4n33c33_eq]; decide +kernel
def q4n34 : List Nat := [132,40,80,768]
def q4n34c9 : List (List Nat) := [[34,260,144,576],[34,516,272,192],[130,260,48,576]]
theorem q4n34c9_eq : shortlistM 9 sc4 q4n34 = q4n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n34c33 : List (List Nat) := [[10,260,144,576],[10,516,272,192],[130,12,272,576],[130,68,520,272],[130,516,72,272]]
theorem q4n34c33_eq : shortlistM 33 sc4 q4n34 = q4n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n34_ok : split4 33 9 sc4 q4n34=true := by
  unfold split4; rw [q4n34c9_eq,q4n34c33_eq]; decide +kernel
def q4n35 : List Nat := [132,40,272,576]
def q4n35c9 : List (List Nat) := [[34,260,80,640],[34,516,80,384]]
theorem q4n35c9_eq : shortlistM 9 sc4 q4n35 = q4n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n35c33 : List (List Nat) := [[10,260,80,640],[10,516,80,384],[130,260,520,80]]
theorem q4n35c33_eq : shortlistM 33 sc4 q4n35 = q4n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n35_ok : split4 33 9 sc4 q4n35=true := by
  unfold split4; rw [q4n35c9_eq,q4n35c33_eq]; decide +kernel
def q4n36 : List Nat := [132,40,528,320]
def q4n36c9 : List (List Nat) := [[34,20,576,384],[34,68,272,640],[34,260,80,640],[34,516,80,384]]
theorem q4n36c9_eq : shortlistM 9 sc4 q4n36 = q4n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n36c33 : List (List Nat) := [[10,20,576,384],[10,68,272,640],[10,260,80,640],[10,516,80,384]]
theorem q4n36c33_eq : shortlistM 33 sc4 q4n36 = q4n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n36_ok : split4 33 9 sc4 q4n36=true := by
  unfold split4; rw [q4n36c9_eq,q4n36c33_eq]; decide +kernel
def q4n37 : List Nat := [132,72,48,768]
def q4n37c9 : List (List Nat) := []
theorem q4n37c9_eq : shortlistM 9 sc4 q4n37 = q4n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n37c33 : List (List Nat) := [[130,260,520,80]]
theorem q4n37c33_eq : shortlistM 33 sc4 q4n37 = q4n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n37_ok : split4 33 9 sc4 q4n37=true := by
  unfold split4; rw [q4n37c9_eq,q4n37c33_eq]; decide +kernel
def q4n38 : List Nat := [132,72,528,288]
def q4n38c9 : List (List Nat) := []
theorem q4n38c9_eq : shortlistM 9 sc4 q4n38 = q4n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n38c33 : List (List Nat) := []
theorem q4n38c33_eq : shortlistM 33 sc4 q4n38 = q4n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n38_ok : split4 33 9 sc4 q4n38=true := by
  unfold split4; rw [q4n38c9_eq,q4n38c33_eq]; decide +kernel
def q4n39 : List Nat := [132,520,48,320]
def q4n39c9 : List (List Nat) := [[34,516,80,384]]
theorem q4n39c9_eq : shortlistM 9 sc4 q4n39 = q4n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n39c33 : List (List Nat) := [[10,516,80,384]]
theorem q4n39c33_eq : shortlistM 33 sc4 q4n39 = q4n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n39_ok : split4 33 9 sc4 q4n39=true := by
  unfold split4; rw [q4n39c9_eq,q4n39c33_eq]; decide +kernel
def q4n40 : List Nat := [132,520,80,288]
def q4n40c9 : List (List Nat) := [[34,260,144,576],[130,36,272,576],[130,260,48,576]]
theorem q4n40c9_eq : shortlistM 9 sc4 q4n40 = q4n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n40c33 : List (List Nat) := [[10,260,144,576],[130,12,272,576]]
theorem q4n40c33_eq : shortlistM 33 sc4 q4n40 = q4n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n40_ok : split4 33 9 sc4 q4n40=true := by
  unfold split4; rw [q4n40c9_eq,q4n40c33_eq]; decide +kernel
def q4n41 : List Nat := [260,40,80,640]
def q4n41c9 : List (List Nat) := [[34,68,144,768],[34,132,272,576],[34,132,528,320],[34,516,144,320]]
theorem q4n41c9_eq : shortlistM 9 sc4 q4n41 = q4n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n41c33 : List (List Nat) := [[10,68,144,768],[10,132,272,576],[10,132,528,320],[10,516,144,320],[258,12,144,576],[258,68,520,144],[258,132,72,528],[258,516,72,144],[514,12,144,320],[514,132,72,272]]
theorem q4n41c33_eq : shortlistM 33 sc4 q4n41 = q4n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n41_ok : split4 33 9 sc4 q4n41=true := by
  unfold split4; rw [q4n41c9_eq,q4n41c33_eq]; decide +kernel
def q4n42 : List Nat := [260,40,144,576]
def q4n42c9 : List (List Nat) := [[34,68,528,384],[34,132,80,768]]
theorem q4n42c9_eq : shortlistM 9 sc4 q4n42 = q4n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n42c33 : List (List Nat) := [[10,68,528,384],[10,132,80,768],[18,68,136,768],[18,68,520,384],[258,68,136,528],[258,132,520,80]]
theorem q4n42c33_eq : shortlistM 33 sc4 q4n42 = q4n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n42_ok : split4 33 9 sc4 q4n42=true := by
  unfold split4; rw [q4n42c9_eq,q4n42c33_eq]; decide +kernel
def q4n43 : List Nat := [260,40,528,192]
def q4n43c9 : List (List Nat) := [[18,36,576,384],[34,20,576,384],[34,68,144,768],[34,516,80,384],[34,516,144,320],[514,36,80,384],[514,36,144,320],[514,68,144,288]]
theorem q4n43c9_eq : shortlistM 9 sc4 q4n43 = q4n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n43c33 : List (List Nat) := [[10,20,576,384],[10,68,144,768],[10,516,80,384],[10,516,144,320],[18,12,576,384],[18,68,136,768],[18,68,520,384],[18,516,72,384],[18,516,136,320],[514,12,80,384],[514,12,144,320],[514,20,72,384],[514,20,136,320]]
theorem q4n43c33_eq : shortlistM 33 sc4 q4n43 = q4n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n43_ok : split4 33 9 sc4 q4n43=true := by
  unfold split4; rw [q4n43c9_eq,q4n43c33_eq]; decide +kernel
def q4n44 : List Nat := [260,72,48,640]
def q4n44c9 : List (List Nat) := [[34,132,528,320]]
theorem q4n44c9_eq : shortlistM 9 sc4 q4n44 = q4n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n44c33 : List (List Nat) := [[10,132,528,320],[258,68,136,528]]
theorem q4n44c33_eq : shortlistM 33 sc4 q4n44 = q4n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n44_ok : split4 33 9 sc4 q4n44=true := by
  unfold split4; rw [q4n44c9_eq,q4n44c33_eq]; decide +kernel
def q4n45 : List Nat := [260,72,528,160]
def q4n45c9 : List (List Nat) := []
theorem q4n45c9_eq : shortlistM 9 sc4 q4n45 = q4n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n45c33 : List (List Nat) := [[514,20,136,320]]
theorem q4n45c33_eq : shortlistM 33 sc4 q4n45 = q4n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n45_ok : split4 33 9 sc4 q4n45=true := by
  unfold split4; rw [q4n45c9_eq,q4n45c33_eq]; decide +kernel
def q4n46 : List Nat := [260,136,48,576]
def q4n46c9 : List (List Nat) := [[34,68,528,384]]
theorem q4n46c9_eq : shortlistM 9 sc4 q4n46 = q4n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n46c33 : List (List Nat) := [[10,68,528,384],[18,68,520,384],[18,132,72,768],[18,516,72,384],[258,132,72,528],[514,20,72,384]]
theorem q4n46c33_eq : shortlistM 33 sc4 q4n46 = q4n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n46_ok : split4 33 9 sc4 q4n46=true := by
  unfold split4; rw [q4n46c9_eq,q4n46c33_eq]; decide +kernel
def q4n47 : List Nat := [260,520,48,192]
def q4n47c9 : List (List Nat) := [[34,68,144,768],[34,132,80,768],[34,516,80,384],[34,516,144,320],[514,36,80,384],[514,36,144,320],[514,68,144,288],[514,132,80,288]]
theorem q4n47c9_eq : shortlistM 9 sc4 q4n47 = q4n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n47c33 : List (List Nat) := [[10,68,144,768],[10,132,80,768],[10,516,80,384],[10,516,144,320],[18,68,136,768],[18,132,72,768],[18,516,72,384],[18,516,136,320],[514,12,80,384],[514,12,144,320],[514,20,72,384],[514,20,136,320]]
theorem q4n47c33_eq : shortlistM 33 sc4 q4n47 = q4n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n47_ok : split4 33 9 sc4 q4n47=true := by
  unfold split4; rw [q4n47c9_eq,q4n47c33_eq]; decide +kernel
def q4n48 : List Nat := [260,520,80,160]
def q4n48c9 : List (List Nat) := [[514,36,144,320],[514,68,144,288],[514,132,48,320]]
theorem q4n48c9_eq : shortlistM 9 sc4 q4n48 = q4n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n48c33 : List (List Nat) := [[514,12,144,320],[514,132,72,272]]
theorem q4n48c33_eq : shortlistM 33 sc4 q4n48 = q4n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n48_ok : split4 33 9 sc4 q4n48=true := by
  unfold split4; rw [q4n48c9_eq,q4n48c33_eq]; decide +kernel
def q4n49 : List Nat := [516,40,80,384]
def q4n49c9 : List (List Nat) := [[34,20,192,768],[34,132,272,576],[34,132,528,320],[34,260,528,192],[258,132,48,576],[514,132,48,320],[514,260,48,192]]
theorem q4n49c9_eq : shortlistM 9 sc4 q4n49 = q4n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n49c33 : List (List Nat) := [[10,20,192,768],[10,132,272,576],[10,132,528,320],[10,260,528,192],[258,12,528,192],[258,20,520,192],[514,12,272,192]]
theorem q4n49c33_eq : shortlistM 33 sc4 q4n49 = q4n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n49_ok : split4 33 9 sc4 q4n49=true := by
  unfold split4; rw [q4n49c9_eq,q4n49c33_eq]; decide +kernel
def q4n50 : List Nat := [516,40,144,320]
def q4n50c9 : List (List Nat) := [[34,20,192,768],[34,68,272,640],[34,260,80,640],[34,260,528,192],[258,36,80,640],[258,36,528,192],[258,68,48,640]]
theorem q4n50c9_eq : shortlistM 9 sc4 q4n50 = q4n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n50c33 : List (List Nat) := [[10,20,192,768],[10,68,272,640],[10,260,80,640],[10,260,528,192],[258,12,80,640],[258,12,528,192],[258,20,520,192]]
theorem q4n50c33_eq : shortlistM 33 sc4 q4n50 = q4n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n50_ok : split4 33 9 sc4 q4n50=true := by
  unfold split4; rw [q4n50c9_eq,q4n50c33_eq]; decide +kernel
def q4n51 : List Nat := [516,40,272,192]
def q4n51c9 : List (List Nat) := [[34,20,320,640],[34,132,80,768]]
theorem q4n51c9_eq : shortlistM 9 sc4 q4n51 = q4n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n51c33 : List (List Nat) := [[10,20,320,640],[10,132,80,768]]
theorem q4n51c33_eq : shortlistM 33 sc4 q4n51 = q4n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n51_ok : split4 33 9 sc4 q4n51=true := by
  unfold split4; rw [q4n51c9_eq,q4n51c33_eq]; decide +kernel
def q4n52 : List Nat := [516,72,48,384]
def q4n52c9 : List (List Nat) := [[34,132,528,320]]
theorem q4n52c9_eq : shortlistM 9 sc4 q4n52 = q4n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n52c33 : List (List Nat) := [[10,132,528,320],[514,20,136,320]]
theorem q4n52c33_eq : shortlistM 33 sc4 q4n52 = q4n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n52_ok : split4 33 9 sc4 q4n52=true := by
  unfold split4; rw [q4n52c9_eq,q4n52c33_eq]; decide +kernel
def q4n53 : List Nat := [516,72,144,288]
def q4n53c9 : List (List Nat) := [[34,20,192,768],[34,260,528,192],[258,36,528,192]]
theorem q4n53c9_eq : shortlistM 9 sc4 q4n53 = q4n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n53c33 : List (List Nat) := [[10,20,192,768],[10,260,528,192],[258,12,528,192],[258,20,520,192],[258,68,136,528]]
theorem q4n53c33_eq : shortlistM 33 sc4 q4n53 = q4n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n53_ok : split4 33 9 sc4 q4n53=true := by
  unfold split4; rw [q4n53c9_eq,q4n53c33_eq]; decide +kernel
def q4n54 : List Nat := [516,72,272,160]
def q4n54c9 : List (List Nat) := [[34,20,320,640],[258,68,48,640],[514,132,48,320]]
theorem q4n54c9_eq : shortlistM 9 sc4 q4n54 = q4n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n54c33 : List (List Nat) := [[10,20,320,640]]
theorem q4n54c33_eq : shortlistM 33 sc4 q4n54 = q4n54c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n54_ok : split4 33 9 sc4 q4n54=true := by
  unfold split4; rw [q4n54c9_eq,q4n54c33_eq]; decide +kernel
def q4n55 : List Nat := [516,136,48,320]
def q4n55c9 : List (List Nat) := []
theorem q4n55c9_eq : shortlistM 9 sc4 q4n55 = q4n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n55c33 : List (List Nat) := []
theorem q4n55c33_eq : shortlistM 33 sc4 q4n55 = q4n55c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n55_ok : split4 33 9 sc4 q4n55=true := by
  unfold split4; rw [q4n55c9_eq,q4n55c33_eq]; decide +kernel
def q4n56 : List Nat := [516,136,80,288]
def q4n56c9 : List (List Nat) := [[34,20,192,768],[34,260,528,192],[258,36,528,192],[514,260,48,192]]
theorem q4n56c9_eq : shortlistM 9 sc4 q4n56 = q4n56c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac9_eq]; decide +kernel
def q4n56c33 : List (List Nat) := [[10,20,192,768],[10,260,528,192],[258,12,528,192],[258,20,520,192]]
theorem q4n56c33_eq : shortlistM 33 sc4 q4n56 = q4n56c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q4fuse, q4ac33_eq]; decide +kernel
theorem q4n56_ok : split4 33 9 sc4 q4n56=true := by
  unfold split4; rw [q4n56c9_eq,q4n56c33_eq]; decide +kernel
theorem q4neighbors : (okMatch 4 (domain 3)).filter (looseApart sc4) = [q4n0,q4n1,q4n2,q4n3,q4n4,q4n5,q4n6,q4n7,q4n8,q4n9,q4n10,q4n11,q4n12,q4n13,q4n14,q4n15,q4n16,q4n17,q4n18,q4n19,q4n20,q4n21,q4n22,q4n23,q4n24,q4n25,q4n26,q4n27,q4n28,q4n29,q4n30,q4n31,q4n32,q4n33,q4n34,q4n35,q4n36,q4n37,q4n38,q4n39,q4n40,q4n41,q4n42,q4n43,q4n44,q4n45,q4n46,q4n47,q4n48,q4n49,q4n50,q4n51,q4n52,q4n53,q4n54,q4n55,q4n56] := by rw [opts3_eq]; decide +kernel
theorem q4ok : checkFirst4 33 3 9 sc4=true := by
  unfold checkFirst4; rw [q4neighbors]; simp only [List.all_cons,List.all_nil,q4n0_ok,q4n1_ok,q4n2_ok,q4n3_ok,q4n4_ok,q4n5_ok,q4n6_ok,q4n7_ok,q4n8_ok,q4n9_ok,q4n10_ok,q4n11_ok,q4n12_ok,q4n13_ok,q4n14_ok,q4n15_ok,q4n16_ok,q4n17_ok,q4n18_ok,q4n19_ok,q4n20_ok,q4n21_ok,q4n22_ok,q4n23_ok,q4n24_ok,q4n25_ok,q4n26_ok,q4n27_ok,q4n28_ok,q4n29_ok,q4n30_ok,q4n31_ok,q4n32_ok,q4n33_ok,q4n34_ok,q4n35_ok,q4n36_ok,q4n37_ok,q4n38_ok,q4n39_ok,q4n40_ok,q4n41_ok,q4n42_ok,q4n43_ok,q4n44_ok,q4n45_ok,q4n46_ok,q4n47_ok,q4n48_ok,q4n49_ok,q4n50_ok,q4n51_ok,q4n52_ok,q4n53_ok,q4n54_ok,q4n55_ok,q4n56_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
