import Four4444C3X9X20X33Basis
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
def sc2 : List Nat := [129,34,264,576]
def q2ac9 : List (List Nat) := [[18,36,192,768],[18,36,320,640],[18,68,160,768],[18,68,288,640],[18,68,544,384],[18,132,544,320],[18,260,544,192],[18,516,160,320],[18,516,288,192],[66,20,160,768],[66,20,288,640],[66,20,544,384],[66,36,144,768],[66,36,272,640],[66,36,528,384],[66,132,48,768],[66,132,272,544],[66,132,528,288],[66,260,48,640],[66,260,144,544],[66,260,528,160],[66,516,48,384],[66,516,144,288],[66,516,272,160],[130,20,544,320],[130,36,80,768],[130,36,528,320],[130,68,48,768],[130,68,272,544],[130,68,528,288],[130,260,80,544],[130,516,48,320],[130,516,80,288],[258,20,544,192],[258,36,80,640],[258,36,528,192],[258,68,48,640],[258,68,144,544],[258,68,528,160],[258,132,80,544],[258,516,48,192],[258,516,80,160],[514,20,160,320],[514,20,288,192],[514,36,80,384],[514,36,144,320],[514,36,272,192],[514,68,48,384],[514,68,144,288],[514,68,272,160],[514,132,48,320],[514,132,80,288],[514,260,48,192],[514,260,80,160]]
theorem q2ac9_eq : (opts9.filter (looseApart sc2)) = q2ac9 := by decide +kernel
def q2ac33 : List (List Nat) := [[10,20,192,768],[10,20,320,640],[10,68,144,768],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,528,320],[10,260,80,640],[10,260,528,192],[10,516,80,384],[10,516,144,320],[10,516,272,192],[18,12,192,768],[18,12,320,640],[18,68,136,768],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[66,12,144,768],[66,12,272,640],[66,12,528,384],[66,20,136,768],[66,20,520,384],[66,132,520,272],[66,260,136,528],[66,260,520,144],[66,516,136,272],[130,12,80,768],[130,12,528,320],[130,20,72,768],[130,20,520,320],[130,68,520,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[258,12,80,640],[258,12,528,192],[258,20,72,640],[258,20,520,192],[258,68,136,528],[258,68,520,144],[258,132,72,528],[258,132,520,80],[258,516,72,144],[258,516,136,80],[514,12,80,384],[514,12,144,320],[514,12,272,192],[514,20,72,384],[514,20,136,320],[514,68,136,272],[514,132,72,272],[514,260,72,144],[514,260,136,80]]
theorem q2ac33_eq : (opts33.filter (looseApart sc2)) = q2ac33 := by decide +kernel
private theorem q2fuse {α : Type} (L : List α) (p q : α→Bool) : L.filter (fun x=>p x && q x) = (L.filter p).filter q := by simp [List.filter_filter,Bool.and_comm]
def q2n0 : List Nat := [12,48,192,768]
def q2n0c9 : List (List Nat) := [[514,20,160,320],[514,36,144,320]]
theorem q2n0c9_eq : shortlistM 9 sc2 q2n0 = q2n0c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n0c33 : List (List Nat) := [[130,20,520,320]]
theorem q2n0c33_eq : shortlistM 33 sc2 q2n0 = q2n0c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n0_ok : split4 33 9 sc2 q2n0=true := by
  unfold split4; rw [q2n0c9_eq,q2n0c33_eq]; decide +kernel
def q2n1 : List Nat := [12,48,320,640]
def q2n1c9 : List (List Nat) := [[66,36,144,768]]
theorem q2n1c9_eq : shortlistM 9 sc2 q2n1 = q2n1c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n1c33 : List (List Nat) := []
theorem q2n1c33_eq : shortlistM 33 sc2 q2n1 = q2n1c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n1_ok : split4 33 9 sc2 q2n1=true := by
  unfold split4; rw [q2n1c9_eq,q2n1c33_eq]; decide +kernel
def q2n2 : List Nat := [12,80,160,768]
def q2n2c9 : List (List Nat) := [[66,516,48,384],[66,516,144,288],[130,516,48,320],[514,36,144,320]]
theorem q2n2c9_eq : shortlistM 9 sc2 q2n2 = q2n2c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n2c33 : List (List Nat) := [[10,516,144,320],[18,516,72,384],[18,516,136,320],[66,20,520,384],[130,20,520,320],[514,20,72,384],[514,20,136,320]]
theorem q2n2c33_eq : shortlistM 33 sc2 q2n2 = q2n2c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n2_ok : split4 33 9 sc2 q2n2=true := by
  unfold split4; rw [q2n2c9_eq,q2n2c33_eq]; decide +kernel
def q2n3 : List Nat := [12,80,288,640]
def q2n3c9 : List (List Nat) := [[66,36,528,384],[258,36,528,192],[514,36,272,192]]
theorem q2n3c9_eq : shortlistM 9 sc2 q2n3 = q2n3c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n3c33 : List (List Nat) := [[10,516,272,192]]
theorem q2n3c33_eq : shortlistM 33 sc2 q2n3 = q2n3c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n3_ok : split4 33 9 sc2 q2n3=true := by
  unfold split4; rw [q2n3c9_eq,q2n3c33_eq]; decide +kernel
def q2n4 : List Nat := [12,80,544,384]
def q2n4c9 : List (List Nat) := [[66,132,528,288]]
theorem q2n4c9_eq : shortlistM 9 sc2 q2n4 = q2n4c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n4c33 : List (List Nat) := [[10,132,528,320],[18,132,72,768],[18,132,520,320],[66,20,136,768],[66,132,520,272],[66,260,136,528],[130,20,72,768],[130,20,520,320],[130,260,72,528],[258,132,72,528],[514,20,136,320],[514,132,72,272]]
theorem q2n4c33_eq : shortlistM 33 sc2 q2n4 = q2n4c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n4_ok : split4 33 9 sc2 q2n4=true := by
  unfold split4; rw [q2n4c9_eq,q2n4c33_eq]; decide +kernel
def q2n5 : List Nat := [12,144,544,320]
def q2n5c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,36,528,384],[66,260,528,160],[130,68,48,768],[258,68,528,160]]
theorem q2n5c9_eq : shortlistM 9 sc2 q2n5 = q2n5c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n5c33 : List (List Nat) := [[10,68,528,384],[18,68,136,768],[18,68,520,384],[66,20,136,768],[66,20,520,384],[66,260,136,528],[130,20,72,768],[130,68,520,272],[130,260,72,528],[258,68,136,528]]
theorem q2n5c33_eq : shortlistM 33 sc2 q2n5 = q2n5c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n5_ok : split4 33 9 sc2 q2n5=true := by
  unfold split4; rw [q2n5c9_eq,q2n5c33_eq]; decide +kernel
def q2n6 : List Nat := [12,272,544,192]
def q2n6c9 : List (List Nat) := [[18,36,320,640],[18,68,288,640],[66,20,288,640]]
theorem q2n6c9_eq : shortlistM 9 sc2 q2n6 = q2n6c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n6c33 : List (List Nat) := [[10,20,320,640],[18,68,520,384],[18,132,520,320],[66,20,520,384],[130,20,520,320],[258,20,72,640],[514,20,72,384]]
theorem q2n6c33_eq : shortlistM 33 sc2 q2n6 = q2n6c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n6_ok : split4 33 9 sc2 q2n6=true := by
  unfold split4; rw [q2n6c9_eq,q2n6c33_eq]; decide +kernel
def q2n7 : List Nat := [12,528,160,320]
def q2n7c9 : List (List Nat) := [[18,68,544,384],[66,20,544,384],[66,36,144,768],[514,68,48,384],[514,68,144,288]]
theorem q2n7c9_eq : shortlistM 9 sc2 q2n7 = q2n7c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n7c33 : List (List Nat) := [[10,68,144,768],[18,68,136,768],[18,68,520,384],[66,20,136,768],[66,20,520,384],[514,20,72,384]]
theorem q2n7c33_eq : shortlistM 33 sc2 q2n7 = q2n7c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n7_ok : split4 33 9 sc2 q2n7=true := by
  unfold split4; rw [q2n7c9_eq,q2n7c33_eq]; decide +kernel
def q2n8 : List Nat := [12,528,288,192]
def q2n8c9 : List (List Nat) := [[18,36,320,640],[66,36,272,640],[258,36,80,640],[514,36,80,384]]
theorem q2n8c9_eq : shortlistM 9 sc2 q2n8 = q2n8c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n8c33 : List (List Nat) := [[10,20,320,640],[10,68,272,640],[18,68,520,384],[66,20,520,384],[258,20,72,640],[514,20,72,384]]
theorem q2n8c33_eq : shortlistM 33 sc2 q2n8 = q2n8c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n8_ok : split4 33 9 sc2 q2n8=true := by
  unfold split4; rw [q2n8c9_eq,q2n8c33_eq]; decide +kernel
def q2n9 : List Nat := [20,40,192,768]
def q2n9c9 : List (List Nat) := []
theorem q2n9c9_eq : shortlistM 9 sc2 q2n9 = q2n9c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n9c33 : List (List Nat) := []
theorem q2n9c33_eq : shortlistM 33 sc2 q2n9 = q2n9c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n9_ok : split4 33 9 sc2 q2n9=true := by
  unfold split4; rw [q2n9c9_eq,q2n9c33_eq]; decide +kernel
def q2n10 : List Nat := [20,40,320,640]
def q2n10c9 : List (List Nat) := [[258,36,528,192]]
theorem q2n10c9_eq : shortlistM 9 sc2 q2n10 = q2n10c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n10c33 : List (List Nat) := [[258,12,528,192]]
theorem q2n10c33_eq : shortlistM 33 sc2 q2n10 = q2n10c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n10_ok : split4 33 9 sc2 q2n10=true := by
  unfold split4; rw [q2n10c9_eq,q2n10c33_eq]; decide +kernel
def q2n11 : List Nat := [20,72,160,768]
def q2n11c9 : List (List Nat) := [[66,516,48,384],[66,516,144,288]]
theorem q2n11c9_eq : shortlistM 9 sc2 q2n11 = q2n11c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n11c33 : List (List Nat) := [[10,516,144,320],[18,516,136,320]]
theorem q2n11c33_eq : shortlistM 33 sc2 q2n11 = q2n11c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n11_ok : split4 33 9 sc2 q2n11=true := by
  unfold split4; rw [q2n11c9_eq,q2n11c33_eq]; decide +kernel
def q2n12 : List Nat := [20,72,288,640]
def q2n12c9 : List (List Nat) := [[66,36,528,384],[66,516,272,160],[258,36,528,192]]
theorem q2n12c9_eq : shortlistM 9 sc2 q2n12 = q2n12c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n12c33 : List (List Nat) := [[10,516,272,192],[66,12,528,384],[258,12,528,192]]
theorem q2n12c33_eq : shortlistM 33 sc2 q2n12 = q2n12c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n12_ok : split4 33 9 sc2 q2n12=true := by
  unfold split4; rw [q2n12c9_eq,q2n12c33_eq]; decide +kernel
def q2n13 : List Nat := [20,72,544,384]
def q2n13c9 : List (List Nat) := [[66,132,528,288],[66,260,528,160]]
theorem q2n13c9_eq : shortlistM 9 sc2 q2n13 = q2n13c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n13c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[66,132,520,272],[66,260,136,528]]
theorem q2n13c33_eq : shortlistM 33 sc2 q2n13 = q2n13c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n13_ok : split4 33 9 sc2 q2n13=true := by
  unfold split4; rw [q2n13c9_eq,q2n13c33_eq]; decide +kernel
def q2n14 : List Nat := [20,136,544,320]
def q2n14c9 : List (List Nat) := [[18,68,160,768],[66,36,528,384],[66,260,528,160],[258,68,528,160]]
theorem q2n14c9_eq : shortlistM 9 sc2 q2n14 = q2n14c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n14c33 : List (List Nat) := [[10,68,528,384],[18,68,520,384],[66,12,528,384]]
theorem q2n14c33_eq : shortlistM 33 sc2 q2n14 = q2n14c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n14_ok : split4 33 9 sc2 q2n14=true := by
  unfold split4; rw [q2n14c9_eq,q2n14c33_eq]; decide +kernel
def q2n15 : List Nat := [20,520,160,320]
def q2n15c9 : List (List Nat) := [[18,36,192,768],[18,68,544,384],[66,36,144,768]]
theorem q2n15c9_eq : shortlistM 9 sc2 q2n15 = q2n15c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n15c33 : List (List Nat) := [[10,68,144,768],[18,12,192,768],[18,68,136,768],[66,12,144,768]]
theorem q2n15c33_eq : shortlistM 33 sc2 q2n15 = q2n15c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n15_ok : split4 33 9 sc2 q2n15=true := by
  unfold split4; rw [q2n15c9_eq,q2n15c33_eq]; decide +kernel
def q2n16 : List Nat := [20,520,288,192]
def q2n16c9 : List (List Nat) := []
theorem q2n16c9_eq : shortlistM 9 sc2 q2n16 = q2n16c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n16c33 : List (List Nat) := []
theorem q2n16c33_eq : shortlistM 33 sc2 q2n16 = q2n16c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n16_ok : split4 33 9 sc2 q2n16=true := by
  unfold split4; rw [q2n16c9_eq,q2n16c33_eq]; decide +kernel
def q2n17 : List Nat := [36,72,144,768]
def q2n17c9 : List (List Nat) := [[66,260,48,640],[66,260,528,160]]
theorem q2n17c9_eq : shortlistM 9 sc2 q2n17 = q2n17c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n17c33 : List (List Nat) := [[10,20,320,640],[10,260,80,640],[18,12,320,640],[66,12,272,640],[66,260,136,528]]
theorem q2n17c33_eq : shortlistM 33 sc2 q2n17 = q2n17c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n17_ok : split4 33 9 sc2 q2n17=true := by
  unfold split4; rw [q2n17c9_eq,q2n17c33_eq]; decide +kernel
def q2n18 : List Nat := [36,72,272,640]
def q2n18c9 : List (List Nat) := [[66,132,528,288],[66,516,144,288]]
theorem q2n18c9_eq : shortlistM 9 sc2 q2n18 = q2n18c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n18c33 : List (List Nat) := [[66,12,144,768]]
theorem q2n18c33_eq : shortlistM 33 sc2 q2n18 = q2n18c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n18_ok : split4 33 9 sc2 q2n18=true := by
  unfold split4; rw [q2n18c9_eq,q2n18c33_eq]; decide +kernel
def q2n19 : List Nat := [36,72,528,384]
def q2n19c9 : List (List Nat) := [[66,20,288,640],[66,260,144,544]]
theorem q2n19c9_eq : shortlistM 9 sc2 q2n19 = q2n19c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n19c33 : List (List Nat) := [[10,20,320,640],[10,260,80,640],[18,12,320,640],[66,12,144,768],[66,12,272,640],[66,20,136,768],[66,260,520,144],[514,12,144,320],[514,20,136,320],[514,260,136,80]]
theorem q2n19c33_eq : shortlistM 33 sc2 q2n19 = q2n19c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n19_ok : split4 33 9 sc2 q2n19=true := by
  unfold split4; rw [q2n19c9_eq,q2n19c33_eq]; decide +kernel
def q2n20 : List Nat := [36,136,80,768]
def q2n20c9 : List (List Nat) := []
theorem q2n20c9_eq : shortlistM 9 sc2 q2n20 = q2n20c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n20c33 : List (List Nat) := [[10,516,144,320],[66,260,520,144],[514,12,144,320],[514,260,72,144]]
theorem q2n20c33_eq : shortlistM 33 sc2 q2n20 = q2n20c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n20_ok : split4 33 9 sc2 q2n20=true := by
  unfold split4; rw [q2n20c9_eq,q2n20c33_eq]; decide +kernel
def q2n21 : List Nat := [36,136,528,320]
def q2n21c9 : List (List Nat) := [[66,260,144,544]]
theorem q2n21c9_eq : shortlistM 9 sc2 q2n21 = q2n21c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n21c33 : List (List Nat) := [[10,68,144,768],[66,12,144,768],[66,260,520,144],[514,260,72,144]]
theorem q2n21c33_eq : shortlistM 33 sc2 q2n21 = q2n21c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n21_ok : split4 33 9 sc2 q2n21=true := by
  unfold split4; rw [q2n21c9_eq,q2n21c33_eq]; decide +kernel
def q2n22 : List Nat := [36,520,80,384]
def q2n22c9 : List (List Nat) := [[66,132,528,288],[514,20,288,192]]
theorem q2n22c9_eq : shortlistM 9 sc2 q2n22 = q2n22c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n22c33 : List (List Nat) := [[10,20,192,768],[10,132,528,320],[10,260,528,192],[18,12,192,768],[18,132,72,768],[66,12,144,768],[66,20,136,768],[66,260,136,528],[514,12,144,320],[514,12,272,192],[514,20,136,320],[514,132,72,272],[514,260,72,144]]
theorem q2n22c33_eq : shortlistM 33 sc2 q2n22 = q2n22c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n22_ok : split4 33 9 sc2 q2n22=true := by
  unfold split4; rw [q2n22c9_eq,q2n22c33_eq]; decide +kernel
def q2n23 : List Nat := [36,520,144,320]
def q2n23c9 : List (List Nat) := [[18,68,160,768],[66,20,160,768],[66,260,528,160]]
theorem q2n23c9_eq : shortlistM 9 sc2 q2n23 = q2n23c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n23c33 : List (List Nat) := [[10,20,192,768],[10,260,528,192],[18,12,192,768],[18,68,136,768],[66,20,136,768],[66,260,136,528]]
theorem q2n23c33_eq : shortlistM 33 sc2 q2n23 = q2n23c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n23_ok : split4 33 9 sc2 q2n23=true := by
  unfold split4; rw [q2n23c9_eq,q2n23c33_eq]; decide +kernel
def q2n24 : List Nat := [36,520,272,192]
def q2n24c9 : List (List Nat) := [[18,68,288,640],[66,20,288,640],[514,68,144,288],[514,132,80,288]]
theorem q2n24c9_eq : shortlistM 9 sc2 q2n24 = q2n24c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n24c33 : List (List Nat) := [[10,20,320,640],[18,12,320,640],[514,12,144,320]]
theorem q2n24c33_eq : shortlistM 33 sc2 q2n24 = q2n24c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n24_ok : split4 33 9 sc2 q2n24=true := by
  unfold split4; rw [q2n24c9_eq,q2n24c33_eq]; decide +kernel
def q2n25 : List Nat := [68,40,144,768]
def q2n25c9 : List (List Nat) := [[66,260,528,160],[130,36,528,320]]
theorem q2n25c9_eq : shortlistM 9 sc2 q2n25 = q2n25c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n25c33 : List (List Nat) := [[66,260,136,528],[130,12,528,320],[130,20,520,320],[130,260,72,528],[130,260,520,80]]
theorem q2n25c33_eq : shortlistM 33 sc2 q2n25 = q2n25c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n25_ok : split4 33 9 sc2 q2n25=true := by
  unfold split4; rw [q2n25c9_eq,q2n25c33_eq]; decide +kernel
def q2n26 : List Nat := [68,40,272,640]
def q2n26c9 : List (List Nat) := [[66,132,528,288],[258,36,528,192]]
theorem q2n26c9_eq : shortlistM 9 sc2 q2n26 = q2n26c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n26c33 : List (List Nat) := [[258,12,528,192],[258,132,72,528]]
theorem q2n26c33_eq : shortlistM 33 sc2 q2n26 = q2n26c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n26_ok : split4 33 9 sc2 q2n26=true := by
  unfold split4; rw [q2n26c9_eq,q2n26c33_eq]; decide +kernel
def q2n27 : List Nat := [68,40,528,384]
def q2n27c9 : List (List Nat) := []
theorem q2n27c9_eq : shortlistM 9 sc2 q2n27 = q2n27c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n27c33 : List (List Nat) := [[514,20,136,320],[514,260,136,80]]
theorem q2n27c33_eq : shortlistM 33 sc2 q2n27 = q2n27c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n27_ok : split4 33 9 sc2 q2n27=true := by
  unfold split4; rw [q2n27c9_eq,q2n27c33_eq]; decide +kernel
def q2n28 : List Nat := [68,136,48,768]
def q2n28c9 : List (List Nat) := [[18,516,160,320],[66,260,144,544],[66,260,528,160],[130,20,544,320],[130,36,528,320],[130,260,80,544],[258,516,80,160],[514,20,160,320],[514,36,144,320],[514,260,80,160]]
theorem q2n28c9_eq : shortlistM 9 sc2 q2n28 = q2n28c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n28c33 : List (List Nat) := [[10,516,144,320],[66,260,520,144],[130,12,528,320],[130,20,520,320],[130,260,72,528],[130,260,520,80],[258,516,72,144],[514,12,144,320],[514,260,72,144]]
theorem q2n28c33_eq : shortlistM 33 sc2 q2n28 = q2n28c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n28_ok : split4 33 9 sc2 q2n28=true := by
  unfold split4; rw [q2n28c9_eq,q2n28c33_eq]; decide +kernel
def q2n29 : List Nat := [68,136,272,544]
def q2n29c9 : List (List Nat) := [[130,36,528,320]]
theorem q2n29c9_eq : shortlistM 9 sc2 q2n29 = q2n29c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n29c33 : List (List Nat) := [[10,132,528,320],[18,132,520,320],[130,12,528,320],[130,20,520,320],[130,260,72,528],[258,132,72,528]]
theorem q2n29c33_eq : shortlistM 33 sc2 q2n29 = q2n29c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n29_ok : split4 33 9 sc2 q2n29=true := by
  unfold split4; rw [q2n29c9_eq,q2n29c33_eq]; decide +kernel
def q2n30 : List Nat := [68,136,528,288]
def q2n30c9 : List (List Nat) := []
theorem q2n30c9_eq : shortlistM 9 sc2 q2n30 = q2n30c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n30c33 : List (List Nat) := []
theorem q2n30c33_eq : shortlistM 33 sc2 q2n30 = q2n30c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n30_ok : split4 33 9 sc2 q2n30=true := by
  unfold split4; rw [q2n30c9_eq,q2n30c33_eq]; decide +kernel
def q2n31 : List Nat := [68,520,48,384]
def q2n31c9 : List (List Nat) := [[18,132,544,320],[66,132,272,544],[66,132,528,288],[66,260,144,544],[66,260,528,160],[130,20,544,320],[130,260,80,544],[258,132,80,544],[514,20,160,320],[514,132,80,288],[514,260,80,160]]
theorem q2n31c9_eq : shortlistM 9 sc2 q2n31 = q2n31c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n31c33 : List (List Nat) := [[10,132,528,320],[130,12,528,320],[130,260,72,528],[258,132,72,528],[514,12,144,320],[514,132,72,272],[514,260,72,144]]
theorem q2n31c33_eq : shortlistM 33 sc2 q2n31 = q2n31c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n31_ok : split4 33 9 sc2 q2n31=true := by
  unfold split4; rw [q2n31c9_eq,q2n31c33_eq]; decide +kernel
def q2n32 : List Nat := [68,520,144,288]
def q2n32c9 : List (List Nat) := [[66,260,528,160],[258,36,528,192]]
theorem q2n32c9_eq : shortlistM 9 sc2 q2n32 = q2n32c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n32c33 : List (List Nat) := [[10,260,528,192],[258,12,528,192]]
theorem q2n32c33_eq : shortlistM 33 sc2 q2n32 = q2n32c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n32_ok : split4 33 9 sc2 q2n32=true := by
  unfold split4; rw [q2n32c9_eq,q2n32c33_eq]; decide +kernel
def q2n33 : List Nat := [68,520,272,160]
def q2n33c9 : List (List Nat) := [[18,132,544,320],[18,516,288,192],[66,516,144,288],[130,20,544,320],[130,516,48,320],[514,20,288,192],[514,36,144,320],[514,132,48,320]]
theorem q2n33c9_eq : shortlistM 9 sc2 q2n33 = q2n33c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n33c33 : List (List Nat) := [[10,516,144,320],[514,12,144,320]]
theorem q2n33c33_eq : shortlistM 33 sc2 q2n33 = q2n33c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n33_ok : split4 33 9 sc2 q2n33=true := by
  unfold split4; rw [q2n33c9_eq,q2n33c33_eq]; decide +kernel
def q2n34 : List Nat := [132,40,80,768]
def q2n34c9 : List (List Nat) := []
theorem q2n34c9_eq : shortlistM 9 sc2 q2n34 = q2n34c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n34c33 : List (List Nat) := []
theorem q2n34c33_eq : shortlistM 33 sc2 q2n34 = q2n34c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n34_ok : split4 33 9 sc2 q2n34=true := by
  unfold split4; rw [q2n34c9_eq,q2n34c33_eq]; decide +kernel
def q2n35 : List Nat := [132,40,528,320]
def q2n35c9 : List (List Nat) := []
theorem q2n35c9_eq : shortlistM 9 sc2 q2n35 = q2n35c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n35c33 : List (List Nat) := []
theorem q2n35c33_eq : shortlistM 33 sc2 q2n35 = q2n35c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n35_ok : split4 33 9 sc2 q2n35=true := by
  unfold split4; rw [q2n35c9_eq,q2n35c33_eq]; decide +kernel
def q2n36 : List Nat := [132,72,48,768]
def q2n36c9 : List (List Nat) := [[66,260,144,544],[66,516,272,160],[130,260,80,544]]
theorem q2n36c9_eq : shortlistM 9 sc2 q2n36 = q2n36c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n36c33 : List (List Nat) := [[66,260,520,144],[130,260,520,80]]
theorem q2n36c33_eq : shortlistM 33 sc2 q2n36 = q2n36c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n36_ok : split4 33 9 sc2 q2n36=true := by
  unfold split4; rw [q2n36c9_eq,q2n36c33_eq]; decide +kernel
def q2n37 : List Nat := [132,72,272,544]
def q2n37c9 : List (List Nat) := [[66,260,48,640],[66,516,48,384]]
theorem q2n37c9_eq : shortlistM 9 sc2 q2n37 = q2n37c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n37c33 : List (List Nat) := [[66,20,520,384]]
theorem q2n37c33_eq : shortlistM 33 sc2 q2n37 = q2n37c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n37_ok : split4 33 9 sc2 q2n37=true := by
  unfold split4; rw [q2n37c9_eq,q2n37c33_eq]; decide +kernel
def q2n38 : List Nat := [132,72,528,288]
def q2n38c9 : List (List Nat) := [[66,20,544,384],[66,36,272,640],[66,260,48,640],[66,516,48,384]]
theorem q2n38c9_eq : shortlistM 9 sc2 q2n38 = q2n38c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n38c33 : List (List Nat) := [[10,68,272,640],[10,260,80,640],[10,516,80,384],[66,12,272,640],[66,20,520,384]]
theorem q2n38c33_eq : shortlistM 33 sc2 q2n38 = q2n38c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n38_ok : split4 33 9 sc2 q2n38=true := by
  unfold split4; rw [q2n38c9_eq,q2n38c33_eq]; decide +kernel
def q2n39 : List Nat := [132,520,48,320]
def q2n39c9 : List (List Nat) := [[66,260,144,544],[130,68,272,544],[130,260,80,544]]
theorem q2n39c9_eq : shortlistM 9 sc2 q2n39 = q2n39c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n39c33 : List (List Nat) := []
theorem q2n39c33_eq : shortlistM 33 sc2 q2n39 = q2n39c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n39_ok : split4 33 9 sc2 q2n39=true := by
  unfold split4; rw [q2n39c9_eq,q2n39c33_eq]; decide +kernel
def q2n40 : List Nat := [132,520,80,288]
def q2n40c9 : List (List Nat) := [[66,516,48,384]]
theorem q2n40c9_eq : shortlistM 9 sc2 q2n40 = q2n40c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n40c33 : List (List Nat) := [[10,516,272,192]]
theorem q2n40c33_eq : shortlistM 33 sc2 q2n40 = q2n40c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n40_ok : split4 33 9 sc2 q2n40=true := by
  unfold split4; rw [q2n40c9_eq,q2n40c33_eq]; decide +kernel
def q2n41 : List Nat := [260,40,80,640]
def q2n41c9 : List (List Nat) := [[66,132,528,288]]
theorem q2n41c9_eq : shortlistM 9 sc2 q2n41 = q2n41c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n41c33 : List (List Nat) := [[258,132,72,528]]
theorem q2n41c33_eq : shortlistM 33 sc2 q2n41 = q2n41c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n41_ok : split4 33 9 sc2 q2n41=true := by
  unfold split4; rw [q2n41c9_eq,q2n41c33_eq]; decide +kernel
def q2n42 : List Nat := [260,40,528,192]
def q2n42c9 : List (List Nat) := []
theorem q2n42c9_eq : shortlistM 9 sc2 q2n42 = q2n42c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n42c33 : List (List Nat) := [[514,20,136,320]]
theorem q2n42c33_eq : shortlistM 33 sc2 q2n42 = q2n42c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n42_ok : split4 33 9 sc2 q2n42=true := by
  unfold split4; rw [q2n42c9_eq,q2n42c33_eq]; decide +kernel
def q2n43 : List Nat := [260,72,48,640]
def q2n43c9 : List (List Nat) := [[66,36,144,768],[66,132,272,544],[66,132,528,288],[66,516,144,288]]
theorem q2n43c9_eq : shortlistM 9 sc2 q2n43 = q2n43c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n43c33 : List (List Nat) := [[66,12,144,768],[66,132,520,272]]
theorem q2n43c33_eq : shortlistM 33 sc2 q2n43 = q2n43c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n43_ok : split4 33 9 sc2 q2n43=true := by
  unfold split4; rw [q2n43c9_eq,q2n43c33_eq]; decide +kernel
def q2n44 : List Nat := [260,72,144,544]
def q2n44c9 : List (List Nat) := [[66,36,528,384],[66,132,48,768]]
theorem q2n44c9_eq : shortlistM 9 sc2 q2n44 = q2n44c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n44c33 : List (List Nat) := [[10,68,528,384],[10,132,528,320],[18,68,136,768],[18,68,520,384],[18,132,520,320],[66,12,528,384],[66,20,136,768],[66,20,520,384],[66,132,520,272],[258,68,136,528]]
theorem q2n44c33_eq : shortlistM 33 sc2 q2n44 = q2n44c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n44_ok : split4 33 9 sc2 q2n44=true := by
  unfold split4; rw [q2n44c9_eq,q2n44c33_eq]; decide +kernel
def q2n45 : List Nat := [260,72,528,160]
def q2n45c9 : List (List Nat) := [[18,68,544,384],[66,20,544,384],[66,36,144,768],[66,516,48,384],[66,516,144,288],[514,36,144,320],[514,68,48,384],[514,68,144,288]]
theorem q2n45c9_eq : shortlistM 9 sc2 q2n45 = q2n45c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n45c33 : List (List Nat) := [[10,68,144,768],[10,516,144,320],[18,68,136,768],[18,68,520,384],[18,516,136,320],[66,12,144,768],[66,20,136,768],[66,20,520,384],[514,12,144,320],[514,20,136,320]]
theorem q2n45c33_eq : shortlistM 33 sc2 q2n45 = q2n45c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n45_ok : split4 33 9 sc2 q2n45=true := by
  unfold split4; rw [q2n45c9_eq,q2n45c33_eq]; decide +kernel
def q2n46 : List Nat := [260,136,80,544]
def q2n46c9 : List (List Nat) := [[66,36,528,384]]
theorem q2n46c9_eq : shortlistM 9 sc2 q2n46 = q2n46c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n46c33 : List (List Nat) := [[10,68,528,384],[10,132,528,320],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,516,72,384],[66,12,528,384],[66,20,520,384],[258,132,72,528],[514,20,72,384]]
theorem q2n46c33_eq : shortlistM 33 sc2 q2n46 = q2n46c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n46_ok : split4 33 9 sc2 q2n46=true := by
  unfold split4; rw [q2n46c9_eq,q2n46c33_eq]; decide +kernel
def q2n47 : List Nat := [260,520,48,192]
def q2n47c9 : List (List Nat) := [[514,36,144,320],[514,68,144,288],[514,132,80,288]]
theorem q2n47c9_eq : shortlistM 9 sc2 q2n47 = q2n47c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n47c33 : List (List Nat) := [[514,12,144,320],[514,132,72,272]]
theorem q2n47c33_eq : shortlistM 33 sc2 q2n47 = q2n47c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n47_ok : split4 33 9 sc2 q2n47=true := by
  unfold split4; rw [q2n47c9_eq,q2n47c33_eq]; decide +kernel
def q2n48 : List Nat := [260,520,80,160]
def q2n48c9 : List (List Nat) := [[66,36,144,768],[66,132,48,768],[66,516,48,384],[66,516,144,288],[514,36,144,320],[514,68,48,384],[514,68,144,288],[514,132,48,320]]
theorem q2n48c9_eq : shortlistM 9 sc2 q2n48 = q2n48c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n48c33 : List (List Nat) := [[10,68,144,768],[10,516,144,320],[18,68,136,768],[18,132,72,768],[18,516,72,384],[18,516,136,320],[66,12,144,768],[66,20,136,768],[514,12,144,320],[514,20,72,384],[514,20,136,320]]
theorem q2n48c33_eq : shortlistM 33 sc2 q2n48 = q2n48c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n48_ok : split4 33 9 sc2 q2n48=true := by
  unfold split4; rw [q2n48c9_eq,q2n48c33_eq]; decide +kernel
def q2n49 : List Nat := [516,40,80,384]
def q2n49c9 : List (List Nat) := [[66,132,528,288]]
theorem q2n49c9_eq : shortlistM 9 sc2 q2n49 = q2n49c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n49c33 : List (List Nat) := [[66,20,136,768],[66,260,136,528],[258,132,72,528]]
theorem q2n49c33_eq : shortlistM 33 sc2 q2n49 = q2n49c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n49_ok : split4 33 9 sc2 q2n49=true := by
  unfold split4; rw [q2n49c9_eq,q2n49c33_eq]; decide +kernel
def q2n50 : List Nat := [516,40,144,320]
def q2n50c9 : List (List Nat) := [[66,20,160,768],[66,260,528,160],[258,68,528,160]]
theorem q2n50c9_eq : shortlistM 9 sc2 q2n50 = q2n50c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n50c33 : List (List Nat) := [[66,20,136,768],[66,260,136,528],[258,68,136,528]]
theorem q2n50c33_eq : shortlistM 33 sc2 q2n50 = q2n50c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n50_ok : split4 33 9 sc2 q2n50=true := by
  unfold split4; rw [q2n50c9_eq,q2n50c33_eq]; decide +kernel
def q2n51 : List Nat := [516,40,272,192]
def q2n51c9 : List (List Nat) := [[66,20,288,640],[258,36,80,640],[514,132,80,288]]
theorem q2n51c9_eq : shortlistM 9 sc2 q2n51 = q2n51c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n51c33 : List (List Nat) := [[258,12,80,640],[258,20,72,640],[258,132,520,80]]
theorem q2n51c33_eq : shortlistM 33 sc2 q2n51 = q2n51c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n51_ok : split4 33 9 sc2 q2n51=true := by
  unfold split4; rw [q2n51c9_eq,q2n51c33_eq]; decide +kernel
def q2n52 : List Nat := [516,72,48,384]
def q2n52c9 : List (List Nat) := [[66,20,160,768],[66,132,272,544],[66,132,528,288],[66,260,528,160],[258,132,80,544],[514,132,80,288],[514,260,80,160]]
theorem q2n52c9_eq : shortlistM 9 sc2 q2n52 = q2n52c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n52c33 : List (List Nat) := [[10,132,80,768],[66,132,520,272],[258,132,520,80]]
theorem q2n52c33_eq : shortlistM 33 sc2 q2n52 = q2n52c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n52_ok : split4 33 9 sc2 q2n52=true := by
  unfold split4; rw [q2n52c9_eq,q2n52c33_eq]; decide +kernel
def q2n53 : List Nat := [516,72,144,288]
def q2n53c9 : List (List Nat) := [[66,20,160,768],[66,36,272,640],[66,260,48,640],[66,260,528,160],[258,36,80,640],[258,68,48,640],[258,68,528,160]]
theorem q2n53c9_eq : shortlistM 9 sc2 q2n53 = q2n53c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n53c33 : List (List Nat) := [[10,68,272,640],[10,260,80,640],[66,12,272,640],[258,12,80,640]]
theorem q2n53c33_eq : shortlistM 33 sc2 q2n53 = q2n53c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n53_ok : split4 33 9 sc2 q2n53=true := by
  unfold split4; rw [q2n53c9_eq,q2n53c33_eq]; decide +kernel
def q2n54 : List Nat := [516,72,272,160]
def q2n54c9 : List (List Nat) := [[66,20,288,640],[66,132,48,768]]
theorem q2n54c9_eq : shortlistM 9 sc2 q2n54 = q2n54c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n54c33 : List (List Nat) := []
theorem q2n54c33_eq : shortlistM 33 sc2 q2n54 = q2n54c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n54_ok : split4 33 9 sc2 q2n54=true := by
  unfold split4; rw [q2n54c9_eq,q2n54c33_eq]; decide +kernel
def q2n55 : List Nat := [516,136,48,320]
def q2n55c9 : List (List Nat) := [[66,20,160,768],[66,260,528,160],[258,68,528,160],[514,260,80,160]]
theorem q2n55c9_eq : shortlistM 9 sc2 q2n55 = q2n55c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n55c33 : List (List Nat) := []
theorem q2n55c33_eq : shortlistM 33 sc2 q2n55 = q2n55c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n55_ok : split4 33 9 sc2 q2n55=true := by
  unfold split4; rw [q2n55c9_eq,q2n55c33_eq]; decide +kernel
def q2n56 : List Nat := [516,136,80,288]
def q2n56c9 : List (List Nat) := []
theorem q2n56c9_eq : shortlistM 9 sc2 q2n56 = q2n56c9 := by
  unfold shortlistM; rw [opts9_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac9_eq]; decide +kernel
def q2n56c33 : List (List Nat) := []
theorem q2n56c33_eq : shortlistM 33 sc2 q2n56 = q2n56c33 := by
  unfold shortlistM; rw [opts33_eq]; simp only [Bool.and_assoc]; rw [q2fuse, q2ac33_eq]; decide +kernel
theorem q2n56_ok : split4 33 9 sc2 q2n56=true := by
  unfold split4; rw [q2n56c9_eq,q2n56c33_eq]; decide +kernel
theorem q2neighbors : (okMatch 4 (domain 3)).filter (looseApart sc2) = [q2n0,q2n1,q2n2,q2n3,q2n4,q2n5,q2n6,q2n7,q2n8,q2n9,q2n10,q2n11,q2n12,q2n13,q2n14,q2n15,q2n16,q2n17,q2n18,q2n19,q2n20,q2n21,q2n22,q2n23,q2n24,q2n25,q2n26,q2n27,q2n28,q2n29,q2n30,q2n31,q2n32,q2n33,q2n34,q2n35,q2n36,q2n37,q2n38,q2n39,q2n40,q2n41,q2n42,q2n43,q2n44,q2n45,q2n46,q2n47,q2n48,q2n49,q2n50,q2n51,q2n52,q2n53,q2n54,q2n55,q2n56] := by rw [opts3_eq]; decide +kernel
theorem q2ok : checkFirst4 33 3 9 sc2=true := by
  unfold checkFirst4; rw [q2neighbors]; simp only [List.all_cons,List.all_nil,q2n0_ok,q2n1_ok,q2n2_ok,q2n3_ok,q2n4_ok,q2n5_ok,q2n6_ok,q2n7_ok,q2n8_ok,q2n9_ok,q2n10_ok,q2n11_ok,q2n12_ok,q2n13_ok,q2n14_ok,q2n15_ok,q2n16_ok,q2n17_ok,q2n18_ok,q2n19_ok,q2n20_ok,q2n21_ok,q2n22_ok,q2n23_ok,q2n24_ok,q2n25_ok,q2n26_ok,q2n27_ok,q2n28_ok,q2n29_ok,q2n30_ok,q2n31_ok,q2n32_ok,q2n33_ok,q2n34_ok,q2n35_ok,q2n36_ok,q2n37_ok,q2n38_ok,q2n39_ok,q2n40_ok,q2n41_ok,q2n42_ok,q2n43_ok,q2n44_ok,q2n45_ok,q2n46_ok,q2n47_ok,q2n48_ok,q2n49_ok,q2n50_ok,q2n51_ok,q2n52_ok,q2n53_ok,q2n54_ok,q2n55_ok,q2n56_ok,Bool.and_self]
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
