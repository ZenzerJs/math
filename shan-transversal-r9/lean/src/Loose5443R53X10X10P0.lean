import Loose5443Fused
 set_option autoImplicit false
 set_option maxRecDepth 100000
 set_option maxHeartbeats 20000000
 namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R53X10X10P0
 open ShanRankNineArithmetic.B51Geometry.LooseTransport20
 def fullL : List (List Nat) := [[33,18,12,192,768],[33,18,12,320,640],[33,18,12,576,384],[33,18,68,136,768],[33,18,68,264,640],[33,18,68,520,384],[33,18,132,72,768],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,136,576],[33,18,260,520,192],[33,18,516,72,384],[33,18,516,136,320],[33,18,516,264,192],[33,66,12,144,768],[33,66,12,272,640],[33,66,12,528,384],[33,66,20,136,768],[33,66,20,264,640],[33,66,20,520,384],[33,66,132,264,528],[33,66,132,520,272],[33,66,260,136,528],[33,66,260,520,144],[33,66,516,136,272],[33,66,516,264,144],[33,130,12,80,768],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,72,768],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,72,528],[33,130,260,520,80],[33,130,516,72,272],[33,130,516,264,80],[33,258,12,80,640],[33,258,12,144,576],[33,258,12,528,192],[33,258,20,72,640],[33,258,20,136,576],[33,258,20,520,192],[33,258,68,136,528],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,258,516,136,80],[33,514,12,80,384],[33,514,12,144,320],[33,514,12,272,192],[33,514,20,72,384],[33,514,20,136,320],[33,514,20,264,192],[33,514,68,136,272],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[33,514,260,136,80],[65,18,12,160,768],[65,18,12,288,640],[65,18,12,544,384],[65,18,36,136,768],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,136,544],[65,18,260,520,160],[65,18,516,136,288],[65,18,516,264,160],[65,130,12,48,768],[65,130,12,272,544],[65,130,12,528,288],[65,130,20,264,544],[65,130,20,520,288],[65,130,36,264,528],[65,130,36,520,272],[65,130,260,520,48],[65,130,516,264,48],[65,258,12,48,640],[65,258,12,144,544],[65,258,12,528,160],[65,258,20,136,544],[65,258,20,520,160],[65,258,36,136,528],[65,258,36,520,144],[65,258,132,520,48],[65,258,516,136,48],[65,514,12,48,384],[65,514,12,144,288],[65,514,12,272,160],[65,514,20,136,288],[65,514,20,264,160],[65,514,36,136,272],[65,514,36,264,144],[65,514,132,264,48],[65,514,260,136,48],[129,18,12,96,768],[129,18,12,288,576],[129,18,12,544,320],[129,18,36,72,768],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288],[129,18,260,72,544],[129,18,260,520,96],[129,18,516,72,288],[129,18,516,264,96],[129,66,12,48,768],[129,66,12,272,544],[129,66,12,528,288],[129,66,20,264,544],[129,66,20,520,288],[129,66,36,264,528],[129,66,36,520,272],[129,66,260,520,48],[129,66,516,264,48],[129,258,12,48,576],[129,258,12,80,544],[129,258,12,528,96],[129,258,20,72,544],[129,258,20,520,96],[129,258,36,72,528],[129,258,36,520,80],[129,258,68,520,48],[129,258,516,72,48],[129,514,12,48,320],[129,514,12,80,288],[129,514,12,272,96],[129,514,20,72,288],[129,514,20,264,96],[129,514,36,72,272],[129,514,36,264,80],[129,514,68,264,48],[129,514,260,72,48],[257,18,12,96,640],[257,18,12,160,576],[257,18,12,544,192],[257,18,36,72,640],[257,18,36,136,576],[257,18,36,520,192],[257,18,68,136,544],[257,18,68,520,160],[257,18,132,72,544],[257,18,132,520,96],[257,18,516,72,160],[257,18,516,136,96],[257,66,12,48,640],[257,66,12,144,544],[257,66,12,528,160],[257,66,20,136,544],[257,66,20,520,160],[257,66,36,136,528],[257,66,36,520,144],[257,66,132,520,48],[257,66,516,136,48],[257,130,12,48,576],[257,130,12,80,544],[257,130,12,528,96],[257,130,20,72,544],[257,130,20,520,96],[257,130,36,72,528],[257,130,36,520,80],[257,130,68,520,48],[257,130,516,72,48],[257,514,12,48,192],[257,514,12,80,160],[257,514,12,144,96],[257,514,20,72,160],[257,514,20,136,96],[257,514,36,72,144],[257,514,36,136,80],[257,514,68,136,48],[257,514,132,72,48],[513,18,12,96,384],[513,18,12,160,320],[513,18,12,288,192],[513,18,36,72,384],[513,18,36,136,320],[513,18,36,264,192],[513,18,68,136,288],[513,18,68,264,160],[513,18,132,72,288],[513,18,132,264,96],[513,18,260,72,160],[513,18,260,136,96],[513,66,12,48,384],[513,66,12,144,288],[513,66,12,272,160],[513,66,20,136,288],[513,66,20,264,160],[513,66,36,136,272],[513,66,36,264,144],[513,66,132,264,48],[513,66,260,136,48],[513,130,12,48,320],[513,130,12,80,288],[513,130,12,272,96],[513,130,20,72,288],[513,130,20,264,96],[513,130,36,72,272],[513,130,36,264,80],[513,130,68,264,48],[513,130,260,72,48],[513,258,12,48,192],[513,258,12,80,160],[513,258,12,144,96],[513,258,20,72,160],[513,258,20,136,96],[513,258,36,72,144],[513,258,36,136,80],[513,258,68,136,48],[513,258,132,72,48]]
theorem fullL_eq : okMatch 5 (List.range 10)=fullL := by decide +kernel
def nearL : List (List Nat) := [[33,20,192,768],[33,20,320,640],[33,20,576,384],[33,68,144,768],[33,68,272,640],[33,68,528,384],[33,132,80,768],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[65,20,160,768],[65,20,288,640],[65,20,544,384],[65,36,144,768],[65,36,272,640],[65,36,528,384],[65,132,48,768],[65,132,272,544],[65,132,528,288],[65,260,48,640],[65,260,144,544],[65,260,528,160],[65,516,48,384],[65,516,144,288],[65,516,272,160],[129,20,96,768],[129,20,288,576],[129,20,544,320],[129,36,80,768],[129,36,272,576],[129,36,528,320],[129,68,48,768],[129,68,272,544],[129,68,528,288],[129,260,48,576],[129,260,80,544],[129,260,528,96],[129,516,48,320],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,160,576],[257,20,544,192],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,48,640],[257,68,144,544],[257,68,528,160],[257,132,48,576],[257,132,80,544],[257,132,528,96],[257,516,48,192],[257,516,80,160],[257,516,144,96],[513,20,96,384],[513,20,160,320],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,48,384],[513,68,144,288],[513,68,272,160],[513,132,48,320],[513,132,80,288],[513,132,272,96],[513,260,48,192],[513,260,80,160],[513,260,144,96]]
theorem nearL_eq : okMatch 4 (domain 10)=nearL := by decide +kernel
def sc : List Nat := [66,136,768]
def ns : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[65,20,288,640],[65,20,544,384],[65,36,272,640],[65,36,528,384],[65,132,272,544],[65,132,528,288],[65,260,48,640],[65,260,144,544],[65,260,528,160],[65,516,48,384],[65,516,144,288],[65,516,272,160],[129,20,288,576],[129,20,544,320],[129,36,272,576],[129,36,528,320],[129,68,272,544],[129,68,528,288],[129,260,48,576],[129,260,80,544],[129,260,528,96],[129,516,48,320],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,160,576],[257,20,544,192],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,48,640],[257,68,144,544],[257,68,528,160],[257,132,48,576],[257,132,80,544],[257,132,528,96],[257,516,48,192],[257,516,80,160],[257,516,144,96],[513,20,96,384],[513,20,160,320],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,48,384],[513,68,144,288],[513,68,272,160],[513,132,48,320],[513,132,80,288],[513,132,272,96],[513,260,48,192],[513,260,80,160],[513,260,144,96]]
theorem ns_eq : ((okMatch 4 (domain 10)).filter (looseApart sc)) = ns := by decide +kernel
def sf : List (List Nat) := [[33,18,12,320,640],[33,18,12,576,384],[33,18,68,264,640],[33,18,68,520,384],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,520,192],[33,18,516,72,384],[33,18,516,264,192],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,72,528],[33,130,260,520,80],[33,130,516,72,272],[33,130,516,264,80],[33,258,12,80,640],[33,258,12,144,576],[33,258,12,528,192],[33,258,20,72,640],[33,258,20,520,192],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,514,12,80,384],[33,514,12,144,320],[33,514,12,272,192],[33,514,20,72,384],[33,514,20,264,192],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[65,18,12,288,640],[65,18,12,544,384],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,520,160],[65,18,516,264,160],[65,130,12,272,544],[65,130,12,528,288],[65,130,20,264,544],[65,130,20,520,288],[65,130,36,264,528],[65,130,36,520,272],[65,130,260,520,48],[65,130,516,264,48],[65,258,12,48,640],[65,258,12,144,544],[65,258,12,528,160],[65,258,20,520,160],[65,258,36,520,144],[65,258,132,520,48],[65,514,12,48,384],[65,514,12,144,288],[65,514,12,272,160],[65,514,20,264,160],[65,514,36,264,144],[65,514,132,264,48],[129,18,12,288,576],[129,18,12,544,320],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288],[129,18,260,72,544],[129,18,260,520,96],[129,18,516,72,288],[129,18,516,264,96],[129,258,12,48,576],[129,258,12,80,544],[129,258,12,528,96],[129,258,20,72,544],[129,258,20,520,96],[129,258,36,72,528],[129,258,36,520,80],[129,258,68,520,48],[129,258,516,72,48],[129,514,12,48,320],[129,514,12,80,288],[129,514,12,272,96],[129,514,20,72,288],[129,514,20,264,96],[129,514,36,72,272],[129,514,36,264,80],[129,514,68,264,48],[129,514,260,72,48],[257,18,12,96,640],[257,18,12,160,576],[257,18,12,544,192],[257,18,36,72,640],[257,18,36,520,192],[257,18,68,520,160],[257,18,132,72,544],[257,18,132,520,96],[257,18,516,72,160],[257,130,12,48,576],[257,130,12,80,544],[257,130,12,528,96],[257,130,20,72,544],[257,130,20,520,96],[257,130,36,72,528],[257,130,36,520,80],[257,130,68,520,48],[257,130,516,72,48],[257,514,12,48,192],[257,514,12,80,160],[257,514,12,144,96],[257,514,20,72,160],[257,514,36,72,144],[257,514,132,72,48],[513,18,12,96,384],[513,18,12,160,320],[513,18,12,288,192],[513,18,36,72,384],[513,18,36,264,192],[513,18,68,264,160],[513,18,132,72,288],[513,18,132,264,96],[513,18,260,72,160],[513,130,12,48,320],[513,130,12,80,288],[513,130,12,272,96],[513,130,20,72,288],[513,130,20,264,96],[513,130,36,72,272],[513,130,36,264,80],[513,130,68,264,48],[513,130,260,72,48],[513,258,12,48,192],[513,258,12,80,160],[513,258,12,144,96],[513,258,20,72,160],[513,258,36,72,144],[513,258,132,72,48]]
def sm : List (List Nat) := [[33,20,320,640],[33,20,576,384],[33,68,272,640],[33,68,528,384],[33,132,272,576],[33,132,528,320],[33,260,80,640],[33,260,144,576],[33,260,528,192],[33,516,80,384],[33,516,144,320],[33,516,272,192],[65,20,288,640],[65,20,544,384],[65,36,272,640],[65,36,528,384],[65,132,272,544],[65,132,528,288],[65,260,48,640],[65,260,144,544],[65,260,528,160],[65,516,48,384],[65,516,144,288],[65,516,272,160],[129,20,288,576],[129,20,544,320],[129,36,272,576],[129,36,528,320],[129,68,272,544],[129,68,528,288],[129,260,48,576],[129,260,80,544],[129,260,528,96],[129,516,48,320],[129,516,80,288],[129,516,272,96],[257,20,96,640],[257,20,160,576],[257,20,544,192],[257,36,80,640],[257,36,144,576],[257,36,528,192],[257,68,48,640],[257,68,144,544],[257,68,528,160],[257,132,48,576],[257,132,80,544],[257,132,528,96],[257,516,48,192],[257,516,80,160],[257,516,144,96],[513,20,96,384],[513,20,160,320],[513,20,288,192],[513,36,80,384],[513,36,144,320],[513,36,272,192],[513,68,48,384],[513,68,144,288],[513,68,272,160],[513,132,48,320],[513,132,80,288],[513,132,272,96],[513,260,48,192],[513,260,80,160],[513,260,144,96]]
theorem sf_eq : fullL.filter (looseApart sc)=sf := by decide +kernel
theorem sm_eq : nearL.filter (looseApart sc)=sm := by decide +kernel
theorem fuse {X : List (List Nat)} {N : List Nat} :
  X.filter (fun A => looseApart sc A && looseApart N A && !looseRainbowThree sc N A) =
  (X.filter (looseApart sc)).filter (fun A => looseApart N A && !looseRainbowThree sc N A) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro A _
  cases looseApart sc A <;> cases looseApart N A <;> cases looseRainbowThree sc N A <;> rfl
 def n0 : List Nat := [33,20,320,640]
def a0 : List (List Nat) := [[257,18,12,160,576],[257,18,68,520,160],[257,18,132,520,96],[257,18,516,72,160],[257,514,12,80,160],[257,514,12,144,96],[513,18,12,96,384],[513,18,68,264,160],[513,18,132,264,96],[513,130,12,272,96],[513,258,12,80,160],[513,258,12,144,96]]
def m0 : List (List Nat) := [[257,516,80,160],[257,516,144,96],[513,68,272,160],[513,132,272,96]]
theorem a0_eq : shortlistA sc n0 = a0 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m0_eq : shortlistM 10 sc n0 = m0 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok0 : checkSN 10 sc n0=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a0_eq,m0_eq]; decide +kernel
def n1 : List Nat := [33,20,576,384]
def a1 : List (List Nat) := [[257,18,12,96,640],[257,18,68,520,160],[257,18,132,520,96],[257,130,12,528,96],[257,514,12,80,160],[257,514,12,144,96],[513,18,12,160,320],[513,18,68,264,160],[513,18,132,264,96],[513,18,260,72,160],[513,258,12,80,160],[513,258,12,144,96]]
def m1 : List (List Nat) := [[257,68,528,160],[257,132,528,96],[513,260,80,160],[513,260,144,96]]
theorem a1_eq : shortlistA sc n1 = a1 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m1_eq : shortlistM 10 sc n1 = m1 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok1 : checkSN 10 sc n1=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a1_eq,m1_eq]; decide +kernel
def n2 : List Nat := [33,68,272,640]
def a2 : List (List Nat) := [[65,258,132,520,48],[65,514,12,48,384],[65,514,132,264,48],[257,514,12,48,192],[257,514,132,72,48],[513,258,12,48,192],[513,258,132,72,48]]
def m2 : List (List Nat) := [[65,516,48,384],[257,516,48,192],[513,132,48,320]]
theorem a2_eq : shortlistA sc n2 = a2 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m2_eq : shortlistM 10 sc n2 = m2 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok2 : checkSN 10 sc n2=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a2_eq,m2_eq]; decide +kernel
def n3 : List Nat := [33,68,528,384]
def a3 : List (List Nat) := [[65,258,12,48,640],[65,258,132,520,48],[65,514,132,264,48],[257,514,12,48,192],[257,514,132,72,48],[513,258,12,48,192],[513,258,132,72,48]]
def m3 : List (List Nat) := [[65,260,48,640],[257,132,48,576],[513,260,48,192]]
theorem a3_eq : shortlistA sc n3 = a3 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m3_eq : shortlistM 10 sc n3 = m3 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok3 : checkSN 10 sc n3=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a3_eq,m3_eq]; decide +kernel
def n4 : List Nat := [33,132,272,576]
def a4 : List (List Nat) := [[129,18,36,520,320],[129,258,36,72,528],[257,18,36,72,640],[257,18,36,520,192],[257,18,68,520,160],[257,18,516,72,160],[257,130,36,72,528],[257,514,20,72,160],[257,514,36,72,144],[513,18,12,160,320],[513,18,36,72,384],[513,18,36,264,192],[513,18,68,264,160],[513,18,260,72,160],[513,258,20,72,160],[513,258,36,72,144]]
def m4 : List (List Nat) := [[129,36,528,320],[257,36,528,192],[257,68,528,160],[513,20,160,320],[513,36,144,320]]
theorem a4_eq : shortlistA sc n4 = a4 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m4_eq : shortlistM 10 sc n4 = m4 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok4 : checkSN 10 sc n4=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a4_eq,m4_eq]; decide +kernel
def n5 : List Nat := [33,132,528,320]
def a5 : List (List Nat) := [[129,18,36,264,576],[129,514,36,72,272],[257,18,12,160,576],[257,18,36,72,640],[257,18,36,520,192],[257,18,68,520,160],[257,18,516,72,160],[257,514,20,72,160],[257,514,36,72,144],[513,18,36,72,384],[513,18,36,264,192],[513,18,68,264,160],[513,18,260,72,160],[513,130,36,72,272],[513,258,20,72,160],[513,258,36,72,144]]
def m5 : List (List Nat) := [[129,36,272,576],[257,20,160,576],[257,36,144,576],[513,36,272,192],[513,68,272,160]]
theorem a5_eq : shortlistA sc n5 = a5 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m5_eq : shortlistM 10 sc n5 = m5 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok5 : checkSN 10 sc n5=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a5_eq,m5_eq]; decide +kernel
def n6 : List Nat := [33,260,80,640]
def a6 : List (List Nat) := [[65,130,516,264,48],[65,514,12,48,384],[257,130,12,48,576],[257,130,12,528,96],[257,130,20,520,96],[257,130,68,520,48],[257,130,516,72,48],[257,514,12,48,192],[257,514,12,144,96],[513,18,12,96,384],[513,130,12,48,320],[513,130,12,272,96],[513,130,20,264,96],[513,130,68,264,48],[513,258,12,48,192],[513,258,12,144,96]]
def m6 : List (List Nat) := [[65,516,48,384],[257,516,48,192],[257,516,144,96],[513,20,96,384],[513,68,48,384]]
theorem a6_eq : shortlistA sc n6 = a6 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m6_eq : shortlistM 10 sc n6 = m6 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok6 : checkSN 10 sc n6=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a6_eq,m6_eq]; decide +kernel
def n7 : List Nat := [33,260,144,576]
def a7 : List (List Nat) := [[129,18,36,520,320],[129,258,36,520,80],[129,514,36,264,80],[257,18,36,520,192],[257,130,36,520,80],[513,18,36,264,192],[513,130,36,264,80]]
def m7 : List (List Nat) := [[129,36,528,320],[257,36,528,192],[513,36,80,384]]
theorem a7_eq : shortlistA sc n7 = a7 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m7_eq : shortlistM 10 sc n7 = m7 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok7 : checkSN 10 sc n7=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a7_eq,m7_eq]; decide +kernel
def n8 : List Nat := [33,260,528,192]
theorem ok8 : checkSN 10 sc n8=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n9 : List Nat := [33,516,80,384]
def a9 : List (List Nat) := [[65,130,260,520,48],[65,258,12,48,640],[257,18,12,96,640],[257,130,12,48,576],[257,130,12,528,96],[257,130,20,520,96],[257,130,68,520,48],[257,514,12,48,192],[257,514,12,144,96],[513,130,12,48,320],[513,130,12,272,96],[513,130,20,264,96],[513,130,68,264,48],[513,130,260,72,48],[513,258,12,48,192],[513,258,12,144,96]]
def m9 : List (List Nat) := [[65,260,48,640],[257,20,96,640],[257,68,48,640],[513,260,48,192],[513,260,144,96]]
theorem a9_eq : shortlistA sc n9 = a9 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m9_eq : shortlistM 10 sc n9 = m9 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok9 : checkSN 10 sc n9=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a9_eq,m9_eq]; decide +kernel
def n10 : List Nat := [33,516,144,320]
def a10 : List (List Nat) := [[129,18,36,264,576],[129,258,36,520,80],[129,514,36,264,80],[257,18,36,520,192],[257,130,36,520,80],[513,18,36,264,192],[513,130,36,264,80]]
def m10 : List (List Nat) := [[129,36,272,576],[257,36,80,640],[513,36,272,192]]
theorem a10_eq : shortlistA sc n10 = a10 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m10_eq : shortlistM 10 sc n10 = m10 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok10 : checkSN 10 sc n10=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a10_eq,m10_eq]; decide +kernel
def n11 : List Nat := [33,516,272,192]
theorem ok11 : checkSN 10 sc n11=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n12 : List Nat := [65,20,288,640]
def a12 : List (List Nat) := [[33,18,68,520,384],[33,130,68,520,272],[257,18,68,520,160],[257,130,68,520,48],[513,18,12,96,384],[513,18,12,160,320],[513,18,68,264,160],[513,130,12,48,320],[513,130,12,272,96],[513,130,68,264,48]]
def m12 : List (List Nat) := [[513,68,48,384],[513,68,272,160]]
theorem a12_eq : shortlistA sc n12 = a12 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m12_eq : shortlistM 10 sc n12 = m12 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok12 : checkSN 10 sc n12=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a12_eq,m12_eq]; decide +kernel
def n13 : List Nat := [65,20,544,384]
def a13 : List (List Nat) := [[33,18,68,264,640],[33,130,68,264,528],[257,18,12,96,640],[257,18,12,160,576],[257,18,68,520,160],[257,130,12,48,576],[257,130,12,528,96],[257,130,68,520,48],[513,18,68,264,160],[513,130,68,264,48]]
def m13 : List (List Nat) := [[257,68,48,640],[257,68,528,160]]
theorem a13_eq : shortlistA sc n13 = a13 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m13_eq : shortlistM 10 sc n13 = m13 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok13 : checkSN 10 sc n13=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a13_eq,m13_eq]; decide +kernel
def n14 : List Nat := [65,36,272,640]
def a14 : List (List Nat) := [[129,258,68,520,48],[129,258,516,72,48],[129,514,12,48,320],[129,514,68,264,48],[257,18,68,520,160],[257,18,516,72,160],[257,514,12,80,160],[513,18,12,160,320],[513,18,68,264,160],[513,258,12,80,160]]
def m14 : List (List Nat) := [[129,516,48,320],[257,68,528,160],[257,516,80,160]]
theorem a14_eq : shortlistA sc n14 = a14 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m14_eq : shortlistM 10 sc n14 = m14 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok14 : checkSN 10 sc n14=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a14_eq,m14_eq]; decide +kernel
def n15 : List Nat := [65,36,528,384]
def a15 : List (List Nat) := [[129,258,12,48,576],[129,258,68,520,48],[129,514,68,264,48],[129,514,260,72,48],[257,18,12,160,576],[257,18,68,520,160],[257,514,12,80,160],[513,18,68,264,160],[513,18,260,72,160],[513,258,12,80,160]]
def m15 : List (List Nat) := [[129,260,48,576],[513,68,272,160],[513,260,80,160]]
theorem a15_eq : shortlistA sc n15 = a15 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m15_eq : shortlistM 10 sc n15 = m15 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok15 : checkSN 10 sc n15=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a15_eq,m15_eq]; decide +kernel
def n16 : List Nat := [65,132,272,544]
def a16 : List (List Nat) := [[33,18,68,264,640],[33,18,516,264,192],[33,130,68,264,528],[33,258,12,528,192],[129,258,36,72,528],[129,258,68,520,48],[129,258,516,72,48],[129,514,68,264,48],[257,18,36,72,640],[257,18,36,520,192],[257,18,68,520,160],[257,18,516,72,160],[257,130,36,72,528],[257,130,68,520,48],[257,130,516,72,48],[257,514,12,48,192],[513,18,36,264,192],[513,18,68,264,160],[513,130,68,264,48],[513,258,12,48,192]]
def m16 : List (List Nat) := [[257,36,528,192],[257,68,48,640],[257,68,528,160],[257,516,48,192]]
theorem a16_eq : shortlistA sc n16 = a16 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m16_eq : shortlistM 10 sc n16 = m16 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok16 : checkSN 10 sc n16=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a16_eq,m16_eq]; decide +kernel
def n17 : List Nat := [65,132,528,288]
def a17 : List (List Nat) := [[33,18,68,520,384],[33,18,260,520,192],[33,130,68,520,272],[33,514,12,272,192],[129,258,68,520,48],[129,514,36,72,272],[129,514,68,264,48],[129,514,260,72,48],[257,18,36,520,192],[257,18,68,520,160],[257,130,68,520,48],[257,514,12,48,192],[513,18,36,72,384],[513,18,36,264,192],[513,18,68,264,160],[513,18,260,72,160],[513,130,36,72,272],[513,130,68,264,48],[513,130,260,72,48],[513,258,12,48,192]]
def m17 : List (List Nat) := [[513,36,272,192],[513,68,48,384],[513,68,272,160],[513,260,48,192]]
theorem a17_eq : shortlistA sc n17 = a17 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m17_eq : shortlistM 10 sc n17 = m17 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok17 : checkSN 10 sc n17=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a17_eq,m17_eq]; decide +kernel
def n18 : List Nat := [65,260,48,640]
def a18 : List (List Nat) := [[33,18,68,520,384],[33,130,68,264,528],[33,130,68,520,272],[33,130,516,264,80],[33,514,12,80,384],[129,18,516,264,96],[129,258,12,528,96],[129,514,12,272,96],[257,130,12,528,96],[513,18,12,96,384],[513,130,12,272,96]]
def m18 : List (List Nat) := [[33,68,528,384],[33,516,80,384],[129,516,272,96]]
theorem a18_eq : shortlistA sc n18 = a18 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m18_eq : shortlistM 10 sc n18 = m18 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok18 : checkSN 10 sc n18=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a18_eq,m18_eq]; decide +kernel
def n19 : List Nat := [65,260,144,544]
def a19 : List (List Nat) := [[33,18,516,264,192],[33,258,12,528,192],[129,18,12,288,576],[129,18,36,264,576],[129,258,12,48,576],[257,18,36,520,192],[257,130,12,48,576],[257,514,12,48,192],[513,18,12,288,192],[513,18,36,264,192],[513,258,12,48,192]]
def m19 : List (List Nat) := [[257,36,528,192],[257,516,48,192]]
theorem a19_eq : shortlistA sc n19 = a19 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m19_eq : shortlistM 10 sc n19 = m19 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok19 : checkSN 10 sc n19=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a19_eq,m19_eq]; decide +kernel
def n20 : List Nat := [65,260,528,160]
def a20 : List (List Nat) := [[33,18,12,576,384],[33,130,12,272,576],[33,514,12,272,192],[129,18,36,264,576],[129,258,12,48,576],[257,18,36,520,192],[257,130,12,48,576],[257,514,12,48,192],[513,18,36,264,192],[513,258,12,48,192]]
def m20 : List (List Nat) := [[129,36,272,576],[513,36,272,192]]
theorem a20_eq : shortlistA sc n20 = a20 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m20_eq : shortlistM 10 sc n20 = m20 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok20 : checkSN 10 sc n20=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a20_eq,m20_eq]; decide +kernel
def n21 : List Nat := [65,516,48,384]
def a21 : List (List Nat) := [[33,18,68,264,640],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,520,80],[33,258,12,80,640],[129,18,260,520,96],[129,258,12,528,96],[129,514,12,272,96],[257,18,12,96,640],[257,130,12,528,96],[513,130,12,272,96]]
def m21 : List (List Nat) := [[33,68,272,640],[33,260,80,640],[129,260,528,96]]
theorem a21_eq : shortlistA sc n21 = a21 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m21_eq : shortlistM 10 sc n21 = m21 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok21 : checkSN 10 sc n21=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a21_eq,m21_eq]; decide +kernel
def n22 : List Nat := [65,516,144,288]
def a22 : List (List Nat) := [[33,18,260,520,192],[33,514,12,272,192],[129,18,12,544,320],[129,18,36,520,320],[129,514,12,48,320],[257,18,12,544,192],[257,18,36,520,192],[257,514,12,48,192],[513,18,36,264,192],[513,130,12,48,320],[513,258,12,48,192]]
def m22 : List (List Nat) := [[513,36,272,192],[513,260,48,192]]
theorem a22_eq : shortlistA sc n22 = a22 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m22_eq : shortlistM 10 sc n22 = m22 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok22 : checkSN 10 sc n22=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a22_eq,m22_eq]; decide +kernel
def n23 : List Nat := [65,516,272,160]
def a23 : List (List Nat) := [[33,18,12,320,640],[33,130,12,528,320],[33,258,12,528,192],[129,18,36,520,320],[129,514,12,48,320],[257,18,36,520,192],[257,514,12,48,192],[513,18,36,264,192],[513,130,12,48,320],[513,258,12,48,192]]
def m23 : List (List Nat) := [[129,36,528,320],[257,36,528,192]]
theorem a23_eq : shortlistA sc n23 = a23 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m23_eq : shortlistM 10 sc n23 = m23 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok23 : checkSN 10 sc n23=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a23_eq,m23_eq]; decide +kernel
def n24 : List Nat := [129,20,288,576]
def a24 : List (List Nat) := [[33,514,12,144,320],[33,514,260,72,144],[257,514,12,144,96],[257,514,36,72,144],[513,18,12,96,384],[513,18,12,160,320],[513,18,36,72,384],[513,18,260,72,160],[513,258,12,144,96],[513,258,36,72,144]]
def m24 : List (List Nat) := [[513,36,144,320],[513,260,144,96]]
theorem a24_eq : shortlistA sc n24 = a24 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m24_eq : shortlistM 10 sc n24 = m24 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok24 : checkSN 10 sc n24=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a24_eq,m24_eq]; decide +kernel
def n25 : List Nat := [129,20,544,320]
def a25 : List (List Nat) := [[33,258,12,144,576],[33,258,516,72,144],[257,18,12,96,640],[257,18,12,160,576],[257,18,36,72,640],[257,18,516,72,160],[257,514,12,144,96],[257,514,36,72,144],[513,258,12,144,96],[513,258,36,72,144]]
def m25 : List (List Nat) := [[257,36,144,576],[257,516,144,96]]
theorem a25_eq : shortlistA sc n25 = a25 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m25_eq : shortlistM 10 sc n25 = m25 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok25 : checkSN 10 sc n25=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a25_eq,m25_eq]; decide +kernel
def n26 : List Nat := [129,36,272,576]
def a26 : List (List Nat) := [[33,18,132,520,320],[33,258,132,72,528],[33,258,516,72,144],[33,514,12,144,320],[33,514,260,72,144],[65,18,260,520,160],[65,18,516,264,160],[65,258,12,528,160],[257,18,516,72,160],[513,18,12,160,320],[513,18,260,72,160]]
def m26 : List (List Nat) := [[33,132,528,320],[33,516,144,320],[65,260,528,160]]
theorem a26_eq : shortlistA sc n26 = a26 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m26_eq : shortlistM 10 sc n26 = m26 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok26 : checkSN 10 sc n26=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a26_eq,m26_eq]; decide +kernel
def n27 : List Nat := [129,36,528,320]
def a27 : List (List Nat) := [[33,18,132,264,576],[33,258,12,144,576],[33,258,516,72,144],[33,514,132,72,272],[33,514,260,72,144],[65,18,260,520,160],[65,18,516,264,160],[65,514,12,272,160],[257,18,12,160,576],[257,18,516,72,160],[513,18,260,72,160]]
def m27 : List (List Nat) := [[33,132,272,576],[33,260,144,576],[65,516,272,160]]
theorem a27_eq : shortlistA sc n27 = a27 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m27_eq : shortlistM 10 sc n27 = m27 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok27 : checkSN 10 sc n27=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a27_eq,m27_eq]; decide +kernel
def n28 : List Nat := [129,68,272,544]
def a28 : List (List Nat) := [[33,18,516,264,192],[33,258,12,528,192],[65,18,12,288,640],[65,18,36,264,640],[65,258,12,48,640],[257,18,36,72,640],[257,18,36,520,192],[257,514,12,48,192],[513,18,12,288,192],[513,18,36,264,192],[513,258,12,48,192]]
def m28 : List (List Nat) := [[257,36,528,192],[257,516,48,192]]
theorem a28_eq : shortlistA sc n28 = a28 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m28_eq : shortlistM 10 sc n28 = m28 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok28 : checkSN 10 sc n28=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a28_eq,m28_eq]; decide +kernel
def n29 : List Nat := [129,68,528,288]
def a29 : List (List Nat) := [[33,18,260,520,192],[33,514,12,272,192],[65,18,12,544,384],[65,18,36,520,384],[65,514,12,48,384],[257,18,12,544,192],[257,18,36,520,192],[257,514,12,48,192],[513,18,36,72,384],[513,18,36,264,192],[513,258,12,48,192]]
def m29 : List (List Nat) := [[513,36,272,192],[513,260,48,192]]
theorem a29_eq : shortlistA sc n29 = a29 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m29_eq : shortlistM 10 sc n29 = m29 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok29 : checkSN 10 sc n29=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a29_eq,m29_eq]; decide +kernel
def n30 : List Nat := [129,260,48,576]
def a30 : List (List Nat) := [[65,18,36,520,384],[65,130,36,264,528],[65,258,36,520,144],[65,514,36,264,144],[257,18,132,520,96],[257,130,12,528,96],[257,514,12,144,96],[513,18,12,96,384],[513,18,132,264,96],[513,258,12,144,96]]
def m30 : List (List Nat) := [[65,36,528,384],[257,132,528,96],[257,516,144,96]]
theorem a30_eq : shortlistA sc n30 = a30 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m30_eq : shortlistM 10 sc n30 = m30 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok30 : checkSN 10 sc n30=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a30_eq,m30_eq]; decide +kernel
def n31 : List Nat := [129,260,80,544]
def a31 : List (List Nat) := [[33,18,516,264,192],[33,258,12,144,576],[33,258,12,528,192],[33,258,516,72,144],[65,130,36,264,528],[65,130,516,264,48],[65,258,36,520,144],[65,514,36,264,144],[257,18,36,520,192],[257,130,12,48,576],[257,130,12,528,96],[257,130,36,72,528],[257,130,516,72,48],[257,514,12,48,192],[257,514,12,144,96],[257,514,36,72,144],[513,18,36,264,192],[513,258,12,48,192],[513,258,12,144,96],[513,258,36,72,144]]
def m31 : List (List Nat) := [[257,36,144,576],[257,36,528,192],[257,516,48,192],[257,516,144,96]]
theorem a31_eq : shortlistA sc n31 = a31 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m31_eq : shortlistM 10 sc n31 = m31 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok31 : checkSN 10 sc n31=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a31_eq,m31_eq]; decide +kernel
def n32 : List Nat := [129,260,528,96]
def a32 : List (List Nat) := [[33,18,12,576,384],[33,18,516,72,384],[33,18,516,264,192],[65,18,36,520,384],[65,514,12,48,384],[257,18,36,520,192],[257,514,12,48,192],[513,18,36,72,384],[513,18,36,264,192],[513,258,12,48,192]]
def m32 : List (List Nat) := [[65,516,48,384],[257,516,48,192]]
theorem a32_eq : shortlistA sc n32 = a32 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m32_eq : shortlistM 10 sc n32 = m32 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok32 : checkSN 10 sc n32=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a32_eq,m32_eq]; decide +kernel
def n33 : List Nat := [129,516,48,320]
def a33 : List (List Nat) := [[65,18,36,264,640],[65,130,36,520,272],[65,258,36,520,144],[65,514,36,264,144],[257,18,12,96,640],[257,18,132,520,96],[257,514,12,144,96],[513,18,132,264,96],[513,130,12,272,96],[513,258,12,144,96]]
def m33 : List (List Nat) := [[65,36,272,640],[513,132,272,96],[513,260,144,96]]
theorem a33_eq : shortlistA sc n33 = a33 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m33_eq : shortlistM 10 sc n33 = m33 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok33 : checkSN 10 sc n33=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a33_eq,m33_eq]; decide +kernel
def n34 : List Nat := [129,516,80,288]
def a34 : List (List Nat) := [[33,18,260,520,192],[33,514,12,144,320],[33,514,12,272,192],[33,514,260,72,144],[65,130,36,520,272],[65,130,260,520,48],[65,258,36,520,144],[65,514,36,264,144],[257,18,36,520,192],[257,514,12,48,192],[257,514,12,144,96],[257,514,36,72,144],[513,18,36,264,192],[513,130,12,48,320],[513,130,12,272,96],[513,130,36,72,272],[513,130,260,72,48],[513,258,12,48,192],[513,258,12,144,96],[513,258,36,72,144]]
def m34 : List (List Nat) := [[513,36,144,320],[513,36,272,192],[513,260,48,192],[513,260,144,96]]
theorem a34_eq : shortlistA sc n34 = a34 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m34_eq : shortlistM 10 sc n34 = m34 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok34 : checkSN 10 sc n34=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a34_eq,m34_eq]; decide +kernel
def n35 : List Nat := [129,516,272,96]
def a35 : List (List Nat) := [[33,18,12,320,640],[33,18,260,72,640],[33,18,260,520,192],[65,18,36,264,640],[65,258,12,48,640],[257,18,36,72,640],[257,18,36,520,192],[257,514,12,48,192],[513,18,36,264,192],[513,258,12,48,192]]
def m35 : List (List Nat) := [[65,260,48,640],[513,260,48,192]]
theorem a35_eq : shortlistA sc n35 = a35 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m35_eq : shortlistM 10 sc n35 = m35 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok35 : checkSN 10 sc n35=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a35_eq,m35_eq]; decide +kernel
def n36 : List Nat := [257,20,96,640]
def a36 : List (List Nat) := [[33,18,12,576,384],[33,18,68,520,384],[33,18,516,72,384],[33,514,12,80,384],[513,18,12,160,320],[513,18,68,264,160],[513,258,12,80,160]]
def m36 : List (List Nat) := [[33,516,80,384],[513,68,48,384]]
theorem a36_eq : shortlistA sc n36 = a36 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m36_eq : shortlistM 10 sc n36 = m36 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok36 : checkSN 10 sc n36=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a36_eq,m36_eq]; decide +kernel
def n37 : List Nat := [257,20,160,576]
def a37 : List (List Nat) := [[33,18,12,320,640],[33,18,132,520,320],[33,130,12,528,320],[33,514,12,144,320],[513,18,12,96,384],[513,18,132,264,96],[513,258,12,144,96]]
def m37 : List (List Nat) := [[33,132,528,320],[513,36,144,320]]
theorem a37_eq : shortlistA sc n37 = a37 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m37_eq : shortlistM 10 sc n37 = m37 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok37 : checkSN 10 sc n37=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a37_eq,m37_eq]; decide +kernel
def n38 : List Nat := [257,20,544,192]
def a38 : List (List Nat) := [[33,18,68,264,640],[33,130,68,264,528],[33,258,12,144,576],[33,258,68,520,144],[33,258,516,72,144],[33,514,68,264,144],[513,18,68,264,160],[513,258,12,144,96]]
def m38 : List (List Nat) := [[513,68,144,288]]
theorem a38_eq : shortlistA sc n38 = a38 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m38_eq : shortlistM 10 sc n38 = m38 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok38 : checkSN 10 sc n38=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a38_eq,m38_eq]; decide +kernel
def n39 : List Nat := [257,36,80,640]
def a39 : List (List Nat) := [[33,258,12,144,576],[33,258,68,520,144],[33,258,516,72,144],[33,514,12,144,320],[33,514,68,264,144],[513,258,12,144,96]]
def m39 : List (List Nat) := [[33,516,144,320]]
theorem a39_eq : shortlistA sc n39 = a39 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m39_eq : shortlistM 10 sc n39 = m39 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok39 : checkSN 10 sc n39=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a39_eq,m39_eq]; decide +kernel
def n40 : List Nat := [257,36,144,576]
def a40 : List (List Nat) := [[33,18,132,520,320],[33,258,132,520,80],[33,514,132,264,80],[129,18,12,544,320],[129,258,12,80,544],[513,18,12,160,320],[513,258,12,80,160]]
def m40 : List (List Nat) := [[33,132,528,320],[129,20,544,320],[129,260,80,544],[513,20,160,320],[513,260,80,160]]
theorem a40_eq : shortlistA sc n40 = a40 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m40_eq : shortlistM 10 sc n40 = m40 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok40 : checkSN 10 sc n40=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a40_eq,m40_eq]; decide +kernel
def n41 : List Nat := [257,36,528,192]
def a41 : List (List Nat) := [[33,18,132,264,576],[33,258,12,144,576],[33,258,68,520,144],[33,258,132,520,80],[33,258,516,72,144],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[65,18,132,264,544],[65,18,260,520,160],[65,18,516,264,160],[65,258,12,144,544],[65,514,12,272,160],[129,18,68,264,544],[129,18,260,72,544],[129,258,12,80,544],[513,18,68,264,160],[513,18,260,72,160],[513,258,12,80,160]]
def m41 : List (List Nat) := [[33,132,272,576],[33,260,144,576],[65,132,272,544],[65,260,144,544],[65,516,272,160],[129,68,272,544],[129,260,80,544],[513,68,272,160],[513,260,80,160]]
theorem a41_eq : shortlistA sc n41 = a41 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m41_eq : shortlistM 10 sc n41 = m41 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok41 : checkSN 10 sc n41=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a41_eq,m41_eq]; decide +kernel
def n42 : List Nat := [257,68,48,640]
def a42 : List (List Nat) := [[33,258,132,520,80],[33,514,12,80,384],[33,514,132,264,80],[65,18,12,544,384],[65,18,132,264,544],[513,18,12,96,384],[513,18,132,264,96]]
def m42 : List (List Nat) := [[33,516,80,384],[65,20,544,384],[65,132,272,544],[513,20,96,384],[513,132,272,96]]
theorem a42_eq : shortlistA sc n42 = a42 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m42_eq : shortlistM 10 sc n42 = m42 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok42 : checkSN 10 sc n42=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a42_eq,m42_eq]; decide +kernel
def n43 : List Nat := [257,68,144,544]
def a43 : List (List Nat) := [[33,18,516,264,192],[33,258,12,528,192],[33,258,20,520,192],[33,514,20,264,192],[513,18,12,288,192],[513,18,36,264,192],[513,258,12,48,192]]
def m43 : List (List Nat) := [[513,20,288,192]]
theorem a43_eq : shortlistA sc n43 = a43 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m43_eq : shortlistM 10 sc n43 = m43 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok43 : checkSN 10 sc n43=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a43_eq,m43_eq]; decide +kernel
def n44 : List Nat := [257,68,528,160]
def a44 : List (List Nat) := [[33,18,12,576,384],[33,18,132,264,576],[33,258,20,520,192],[33,514,12,272,192],[33,514,20,264,192],[65,18,12,544,384],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,264,544],[65,258,12,48,640],[65,258,132,520,48],[65,514,12,48,384],[65,514,132,264,48],[513,18,36,264,192],[513,258,12,48,192]]
def m44 : List (List Nat) := [[33,20,576,384],[33,132,272,576],[65,20,544,384],[65,36,272,640],[65,132,272,544],[513,36,272,192]]
theorem a44_eq : shortlistA sc n44 = a44 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m44_eq : shortlistM 10 sc n44 = m44 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok44 : checkSN 10 sc n44=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a44_eq,m44_eq]; decide +kernel
def n45 : List Nat := [257,132,48,576]
def a45 : List (List Nat) := [[33,18,68,264,640],[33,18,68,520,384],[33,130,68,264,528],[33,258,68,520,144],[33,514,68,264,144],[513,18,68,264,160]]
def m45 : List (List Nat) := [[33,68,528,384]]
theorem a45_eq : shortlistA sc n45 = a45 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m45_eq : shortlistM 10 sc n45 = m45 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok45 : checkSN 10 sc n45=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a45_eq,m45_eq]; decide +kernel
def n46 : List Nat := [257,132,80,544]
theorem ok46 : checkSN 10 sc n46=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n47 : List Nat := [257,132,528,96]
def a47 : List (List Nat) := [[33,18,12,576,384],[33,18,68,264,640],[33,18,68,520,384],[33,18,260,72,640],[33,18,260,520,192],[33,18,516,72,384],[33,18,516,264,192],[33,258,20,72,640],[33,258,20,520,192],[33,514,20,72,384],[33,514,20,264,192],[129,18,36,264,576],[129,258,12,48,576],[129,258,68,520,48],[129,258,516,72,48],[129,514,68,264,48],[129,514,260,72,48],[513,18,36,72,384],[513,18,36,264,192],[513,18,68,264,160],[513,18,260,72,160],[513,258,12,48,192],[513,258,20,72,160]]
def m47 : List (List Nat) := [[33,20,576,384],[129,260,48,576],[513,68,48,384],[513,260,48,192]]
theorem a47_eq : shortlistA sc n47 = a47 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m47_eq : shortlistM 10 sc n47 = m47 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok47 : checkSN 10 sc n47=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a47_eq,m47_eq]; decide +kernel
def n48 : List Nat := [257,516,48,192]
def a48 : List (List Nat) := [[33,18,68,264,640],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,520,80],[33,258,12,80,640],[33,258,68,520,144],[33,258,132,520,80],[33,514,68,264,144],[33,514,132,264,80],[65,18,132,264,544],[65,130,12,272,544],[65,258,12,144,544],[129,18,68,264,544],[129,18,260,520,96],[129,258,12,80,544],[129,258,12,528,96],[129,514,12,272,96],[513,18,132,264,96],[513,130,12,272,96],[513,258,12,144,96]]
def m48 : List (List Nat) := [[33,68,272,640],[33,260,80,640],[65,132,272,544],[65,260,144,544],[129,68,272,544],[129,260,80,544],[129,260,528,96],[513,132,272,96],[513,260,144,96]]
theorem a48_eq : shortlistA sc n48 = a48 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m48_eq : shortlistM 10 sc n48 = m48 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok48 : checkSN 10 sc n48=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a48_eq,m48_eq]; decide +kernel
def n49 : List Nat := [257,516,80,160]
def a49 : List (List Nat) := [[33,18,12,320,640],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,264,576],[33,130,20,520,320],[33,258,12,144,576],[33,258,12,528,192],[33,258,20,520,192],[33,514,12,144,320],[33,514,12,272,192],[33,514,20,264,192],[65,18,36,264,640],[65,130,36,264,528],[65,130,36,520,272],[65,258,12,48,640],[65,258,36,520,144],[65,514,36,264,144],[513,18,36,264,192],[513,130,12,48,320],[513,130,12,272,96],[513,130,20,264,96],[513,258,12,48,192],[513,258,12,144,96]]
def m49 : List (List Nat) := [[33,20,320,640],[65,36,272,640],[513,36,144,320],[513,36,272,192]]
theorem a49_eq : shortlistA sc n49 = a49 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m49_eq : shortlistM 10 sc n49 = m49 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok49 : checkSN 10 sc n49=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a49_eq,m49_eq]; decide +kernel
def n50 : List Nat := [257,516,144,96]
def a50 : List (List Nat) := [[33,18,12,320,640],[33,18,260,520,192],[33,258,12,80,640],[33,258,20,520,192],[33,514,20,264,192],[129,18,12,544,320],[129,18,36,264,576],[129,18,36,520,320],[129,258,12,48,576],[129,258,12,80,544],[129,258,36,520,80],[129,514,12,48,320],[129,514,36,264,80],[513,18,36,264,192],[513,258,12,48,192]]
def m50 : List (List Nat) := [[33,20,320,640],[33,260,80,640],[129,20,544,320],[129,260,48,576],[129,260,80,544],[513,260,48,192]]
theorem a50_eq : shortlistA sc n50 = a50 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m50_eq : shortlistM 10 sc n50 = m50 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok50 : checkSN 10 sc n50=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a50_eq,m50_eq]; decide +kernel
def n51 : List Nat := [513,20,96,384]
def a51 : List (List Nat) := [[33,18,12,320,640],[33,18,68,264,640],[33,18,260,72,640],[33,258,12,80,640],[257,18,12,160,576],[257,18,68,520,160],[257,514,12,80,160]]
def m51 : List (List Nat) := [[33,260,80,640],[257,68,48,640]]
theorem a51_eq : shortlistA sc n51 = a51 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m51_eq : shortlistM 10 sc n51 = m51 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok51 : checkSN 10 sc n51=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a51_eq,m51_eq]; decide +kernel
def n52 : List Nat := [513,20,160,320]
def a52 : List (List Nat) := [[33,18,12,576,384],[33,18,132,264,576],[33,130,12,272,576],[33,258,12,144,576],[257,18,12,96,640],[257,18,132,520,96],[257,514,12,144,96]]
def m52 : List (List Nat) := [[33,132,272,576],[257,36,144,576]]
theorem a52_eq : shortlistA sc n52 = a52 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m52_eq : shortlistM 10 sc n52 = m52 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok52 : checkSN 10 sc n52=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a52_eq,m52_eq]; decide +kernel
def n53 : List Nat := [513,20,288,192]
def a53 : List (List Nat) := [[33,18,68,520,384],[33,130,68,520,272],[33,258,68,520,144],[33,514,12,144,320],[33,514,68,264,144],[33,514,260,72,144],[257,18,68,520,160],[257,514,12,144,96]]
def m53 : List (List Nat) := [[257,68,144,544]]
theorem a53_eq : shortlistA sc n53 = a53 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m53_eq : shortlistM 10 sc n53 = m53 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok53 : checkSN 10 sc n53=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a53_eq,m53_eq]; decide +kernel
def n54 : List Nat := [513,36,80,384]
def a54 : List (List Nat) := [[33,258,12,144,576],[33,258,68,520,144],[33,514,12,144,320],[33,514,68,264,144],[33,514,260,72,144],[257,514,12,144,96]]
def m54 : List (List Nat) := [[33,260,144,576]]
theorem a54_eq : shortlistA sc n54 = a54 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m54_eq : shortlistM 10 sc n54 = m54 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok54 : checkSN 10 sc n54=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a54_eq,m54_eq]; decide +kernel
def n55 : List Nat := [513,36,144,320]
def a55 : List (List Nat) := [[33,18,132,264,576],[33,258,132,520,80],[33,514,132,264,80],[129,18,12,288,576],[129,514,12,80,288],[257,18,12,160,576],[257,514,12,80,160]]
def m55 : List (List Nat) := [[33,132,272,576],[129,20,288,576],[129,516,80,288],[257,20,160,576],[257,516,80,160]]
theorem a55_eq : shortlistA sc n55 = a55 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m55_eq : shortlistM 10 sc n55 = m55 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok55 : checkSN 10 sc n55=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a55_eq,m55_eq]; decide +kernel
def n56 : List Nat := [513,36,272,192]
def a56 : List (List Nat) := [[33,18,132,520,320],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,514,12,144,320],[33,514,68,264,144],[33,514,132,264,80],[33,514,260,72,144],[65,18,132,520,288],[65,18,260,520,160],[65,18,516,264,160],[65,258,12,528,160],[65,514,12,144,288],[129,18,68,520,288],[129,18,516,72,288],[129,514,12,80,288],[257,18,68,520,160],[257,18,516,72,160],[257,514,12,80,160]]
def m56 : List (List Nat) := [[33,132,528,320],[33,516,144,320],[65,132,528,288],[65,260,528,160],[65,516,144,288],[129,68,528,288],[129,516,80,288],[257,68,528,160],[257,516,80,160]]
theorem a56_eq : shortlistA sc n56 = a56 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m56_eq : shortlistM 10 sc n56 = m56 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok56 : checkSN 10 sc n56=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a56_eq,m56_eq]; decide +kernel
def n57 : List Nat := [513,68,48,384]
def a57 : List (List Nat) := [[33,258,12,80,640],[33,258,132,520,80],[33,514,132,264,80],[65,18,12,288,640],[65,18,132,520,288],[257,18,12,96,640],[257,18,132,520,96]]
def m57 : List (List Nat) := [[33,260,80,640],[65,20,288,640],[65,132,528,288],[257,20,96,640],[257,132,528,96]]
theorem a57_eq : shortlistA sc n57 = a57 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m57_eq : shortlistM 10 sc n57 = m57 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok57 : checkSN 10 sc n57=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a57_eq,m57_eq]; decide +kernel
def n58 : List Nat := [513,68,144,288]
def a58 : List (List Nat) := [[33,18,260,520,192],[33,258,20,520,192],[33,514,12,272,192],[33,514,20,264,192],[257,18,12,544,192],[257,18,36,520,192],[257,514,12,48,192]]
def m58 : List (List Nat) := [[257,20,544,192]]
theorem a58_eq : shortlistA sc n58 = a58 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m58_eq : shortlistM 10 sc n58 = m58 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok58 : checkSN 10 sc n58=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a58_eq,m58_eq]; decide +kernel
def n59 : List Nat := [513,68,272,160]
def a59 : List (List Nat) := [[33,18,12,320,640],[33,18,132,520,320],[33,258,12,528,192],[33,258,20,520,192],[33,514,20,264,192],[65,18,12,288,640],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,520,288],[65,258,12,48,640],[65,258,132,520,48],[65,514,12,48,384],[65,514,132,264,48],[257,18,36,520,192],[257,514,12,48,192]]
def m59 : List (List Nat) := [[33,20,320,640],[33,132,528,320],[65,20,288,640],[65,36,528,384],[65,132,528,288],[257,36,528,192]]
theorem a59_eq : shortlistA sc n59 = a59 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m59_eq : shortlistM 10 sc n59 = m59 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok59 : checkSN 10 sc n59=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a59_eq,m59_eq]; decide +kernel
def n60 : List Nat := [513,132,48,320]
def a60 : List (List Nat) := [[33,18,68,264,640],[33,18,68,520,384],[33,130,68,520,272],[33,258,68,520,144],[33,514,68,264,144],[257,18,68,520,160]]
def m60 : List (List Nat) := [[33,68,272,640]]
theorem a60_eq : shortlistA sc n60 = a60 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m60_eq : shortlistM 10 sc n60 = m60 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok60 : checkSN 10 sc n60=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a60_eq,m60_eq]; decide +kernel
def n61 : List Nat := [513,132,80,288]
theorem ok61 : checkSN 10 sc n61=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n62 : List Nat := [513,132,272,96]
def a62 : List (List Nat) := [[33,18,12,320,640],[33,18,68,264,640],[33,18,68,520,384],[33,18,260,72,640],[33,18,260,520,192],[33,18,516,72,384],[33,18,516,264,192],[33,258,20,72,640],[33,258,20,520,192],[33,514,20,72,384],[33,514,20,264,192],[129,18,36,520,320],[129,258,68,520,48],[129,258,516,72,48],[129,514,12,48,320],[129,514,68,264,48],[129,514,260,72,48],[257,18,36,72,640],[257,18,36,520,192],[257,18,68,520,160],[257,18,516,72,160],[257,514,12,48,192],[257,514,20,72,160]]
def m62 : List (List Nat) := [[33,20,320,640],[129,516,48,320],[257,68,48,640],[257,516,48,192]]
theorem a62_eq : shortlistA sc n62 = a62 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m62_eq : shortlistM 10 sc n62 = m62 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok62 : checkSN 10 sc n62=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a62_eq,m62_eq]; decide +kernel
def n63 : List Nat := [513,260,48,192]
def a63 : List (List Nat) := [[33,18,68,520,384],[33,130,68,264,528],[33,130,68,520,272],[33,130,516,264,80],[33,258,68,520,144],[33,258,132,520,80],[33,514,12,80,384],[33,514,68,264,144],[33,514,132,264,80],[65,18,132,520,288],[65,130,12,528,288],[65,514,12,144,288],[129,18,68,520,288],[129,18,516,264,96],[129,258,12,528,96],[129,514,12,80,288],[129,514,12,272,96],[257,18,132,520,96],[257,130,12,528,96],[257,514,12,144,96]]
def m63 : List (List Nat) := [[33,68,528,384],[33,516,80,384],[65,132,528,288],[65,516,144,288],[129,68,528,288],[129,516,80,288],[129,516,272,96],[257,132,528,96],[257,516,144,96]]
theorem a63_eq : shortlistA sc n63 = a63 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m63_eq : shortlistM 10 sc n63 = m63 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok63 : checkSN 10 sc n63=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a63_eq,m63_eq]; decide +kernel
def n64 : List Nat := [513,260,80,160]
def a64 : List (List Nat) := [[33,18,12,576,384],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,264,576],[33,130,20,520,320],[33,258,12,144,576],[33,258,12,528,192],[33,258,20,520,192],[33,514,12,144,320],[33,514,12,272,192],[33,514,20,264,192],[65,18,36,520,384],[65,130,36,264,528],[65,130,36,520,272],[65,258,36,520,144],[65,514,12,48,384],[65,514,36,264,144],[257,18,36,520,192],[257,130,12,48,576],[257,130,12,528,96],[257,130,20,520,96],[257,514,12,48,192],[257,514,12,144,96]]
def m64 : List (List Nat) := [[33,20,576,384],[65,36,528,384],[257,36,144,576],[257,36,528,192]]
theorem a64_eq : shortlistA sc n64 = a64 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m64_eq : shortlistM 10 sc n64 = m64 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok64 : checkSN 10 sc n64=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a64_eq,m64_eq]; decide +kernel
def n65 : List Nat := [513,260,144,96]
def a65 : List (List Nat) := [[33,18,12,576,384],[33,18,516,264,192],[33,258,20,520,192],[33,514,12,80,384],[33,514,20,264,192],[129,18,12,288,576],[129,18,36,264,576],[129,18,36,520,320],[129,258,12,48,576],[129,258,36,520,80],[129,514,12,48,320],[129,514,12,80,288],[129,514,36,264,80],[257,18,36,520,192],[257,514,12,48,192]]
def m65 : List (List Nat) := [[33,20,576,384],[33,516,80,384],[129,20,288,576],[129,516,48,320],[129,516,80,288],[257,516,48,192]]
theorem a65_eq : shortlistA sc n65 = a65 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m65_eq : shortlistM 10 sc n65 = m65 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok65 : checkSN 10 sc n65=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a65_eq,m65_eq]; decide +kernel
theorem short_prefix : checkS 10 10 sc=true := by
  unfold checkS; rw [ns_eq]; change ([n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31,n32,n33,n34,n35,n36,n37,n38,n39,n40,n41,n42,n43,n44,n45,n46,n47,n48,n49,n50,n51,n52,n53,n54,n55,n56,n57,n58,n59,n60,n61,n62,n63,n64,n65] : List (List Nat)).all (checkSN 10 sc)=true
  simp only [List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,Bool.and_self]
#print axioms short_prefix
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R53X10X10P0
