import Loose5443Fused
 set_option autoImplicit false
 set_option maxRecDepth 100000
 set_option maxHeartbeats 20000000
 namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20.R15X3X48P0
 open ShanRankNineArithmetic.B51Geometry.LooseTransport20
 def fullL : List (List Nat) := [[33,18,12,192,768],[33,18,12,320,640],[33,18,12,576,384],[33,18,68,136,768],[33,18,68,264,640],[33,18,68,520,384],[33,18,132,72,768],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,136,576],[33,18,260,520,192],[33,18,516,72,384],[33,18,516,136,320],[33,18,516,264,192],[33,66,12,144,768],[33,66,12,272,640],[33,66,12,528,384],[33,66,20,136,768],[33,66,20,264,640],[33,66,20,520,384],[33,66,132,264,528],[33,66,132,520,272],[33,66,260,136,528],[33,66,260,520,144],[33,66,516,136,272],[33,66,516,264,144],[33,130,12,80,768],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,72,768],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,72,528],[33,130,260,520,80],[33,130,516,72,272],[33,130,516,264,80],[33,258,12,80,640],[33,258,12,144,576],[33,258,12,528,192],[33,258,20,72,640],[33,258,20,136,576],[33,258,20,520,192],[33,258,68,136,528],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,258,516,136,80],[33,514,12,80,384],[33,514,12,144,320],[33,514,12,272,192],[33,514,20,72,384],[33,514,20,136,320],[33,514,20,264,192],[33,514,68,136,272],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[33,514,260,136,80],[65,18,12,160,768],[65,18,12,288,640],[65,18,12,544,384],[65,18,36,136,768],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,136,544],[65,18,260,520,160],[65,18,516,136,288],[65,18,516,264,160],[65,130,12,48,768],[65,130,12,272,544],[65,130,12,528,288],[65,130,20,264,544],[65,130,20,520,288],[65,130,36,264,528],[65,130,36,520,272],[65,130,260,520,48],[65,130,516,264,48],[65,258,12,48,640],[65,258,12,144,544],[65,258,12,528,160],[65,258,20,136,544],[65,258,20,520,160],[65,258,36,136,528],[65,258,36,520,144],[65,258,132,520,48],[65,258,516,136,48],[65,514,12,48,384],[65,514,12,144,288],[65,514,12,272,160],[65,514,20,136,288],[65,514,20,264,160],[65,514,36,136,272],[65,514,36,264,144],[65,514,132,264,48],[65,514,260,136,48],[129,18,12,96,768],[129,18,12,288,576],[129,18,12,544,320],[129,18,36,72,768],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288],[129,18,260,72,544],[129,18,260,520,96],[129,18,516,72,288],[129,18,516,264,96],[129,66,12,48,768],[129,66,12,272,544],[129,66,12,528,288],[129,66,20,264,544],[129,66,20,520,288],[129,66,36,264,528],[129,66,36,520,272],[129,66,260,520,48],[129,66,516,264,48],[129,258,12,48,576],[129,258,12,80,544],[129,258,12,528,96],[129,258,20,72,544],[129,258,20,520,96],[129,258,36,72,528],[129,258,36,520,80],[129,258,68,520,48],[129,258,516,72,48],[129,514,12,48,320],[129,514,12,80,288],[129,514,12,272,96],[129,514,20,72,288],[129,514,20,264,96],[129,514,36,72,272],[129,514,36,264,80],[129,514,68,264,48],[129,514,260,72,48],[257,18,12,96,640],[257,18,12,160,576],[257,18,12,544,192],[257,18,36,72,640],[257,18,36,136,576],[257,18,36,520,192],[257,18,68,136,544],[257,18,68,520,160],[257,18,132,72,544],[257,18,132,520,96],[257,18,516,72,160],[257,18,516,136,96],[257,66,12,48,640],[257,66,12,144,544],[257,66,12,528,160],[257,66,20,136,544],[257,66,20,520,160],[257,66,36,136,528],[257,66,36,520,144],[257,66,132,520,48],[257,66,516,136,48],[257,130,12,48,576],[257,130,12,80,544],[257,130,12,528,96],[257,130,20,72,544],[257,130,20,520,96],[257,130,36,72,528],[257,130,36,520,80],[257,130,68,520,48],[257,130,516,72,48],[257,514,12,48,192],[257,514,12,80,160],[257,514,12,144,96],[257,514,20,72,160],[257,514,20,136,96],[257,514,36,72,144],[257,514,36,136,80],[257,514,68,136,48],[257,514,132,72,48],[513,18,12,96,384],[513,18,12,160,320],[513,18,12,288,192],[513,18,36,72,384],[513,18,36,136,320],[513,18,36,264,192],[513,18,68,136,288],[513,18,68,264,160],[513,18,132,72,288],[513,18,132,264,96],[513,18,260,72,160],[513,18,260,136,96],[513,66,12,48,384],[513,66,12,144,288],[513,66,12,272,160],[513,66,20,136,288],[513,66,20,264,160],[513,66,36,136,272],[513,66,36,264,144],[513,66,132,264,48],[513,66,260,136,48],[513,130,12,48,320],[513,130,12,80,288],[513,130,12,272,96],[513,130,20,72,288],[513,130,20,264,96],[513,130,36,72,272],[513,130,36,264,80],[513,130,68,264,48],[513,130,260,72,48],[513,258,12,48,192],[513,258,12,80,160],[513,258,12,144,96],[513,258,20,72,160],[513,258,20,136,96],[513,258,36,72,144],[513,258,36,136,80],[513,258,68,136,48],[513,258,132,72,48]]
theorem fullL_eq : okMatch 5 (List.range 10)=fullL := by decide +kernel
def nearL : List (List Nat) := [[65,130,12,768],[65,130,260,520],[65,130,516,264],[65,258,12,640],[65,258,132,520],[65,258,516,136],[65,514,12,384],[65,514,132,264],[65,514,260,136],[129,66,12,768],[129,66,260,520],[129,66,516,264],[129,258,12,576],[129,258,68,520],[129,258,516,72],[129,514,12,320],[129,514,68,264],[129,514,260,72],[257,66,12,640],[257,66,132,520],[257,66,516,136],[257,130,12,576],[257,130,68,520],[257,130,516,72],[257,514,12,192],[257,514,68,136],[257,514,132,72],[513,66,12,384],[513,66,132,264],[513,66,260,136],[513,130,12,320],[513,130,68,264],[513,130,260,72],[513,258,12,192],[513,258,68,136],[513,258,132,72]]
theorem nearL_eq : okMatch 4 (domain 48)=nearL := by decide +kernel
def sc : List Nat := [48,192,768]
def ns : List (List Nat) := [[12,80,288,640],[12,80,544,384],[12,144,288,576],[12,144,544,320],[12,272,96,640],[12,272,160,576],[12,528,96,384],[12,528,160,320],[20,72,288,640],[20,72,544,384],[20,136,288,576],[20,136,544,320],[20,264,96,640],[20,264,160,576],[20,520,96,384],[20,520,160,320],[36,72,272,640],[36,72,528,384],[36,136,272,576],[36,136,528,320],[36,264,80,640],[36,264,144,576],[36,520,80,384],[36,520,144,320],[68,136,272,544],[68,136,528,288],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,264,528,96],[132,520,80,288],[132,520,272,96],[260,72,144,544],[260,72,528,160],[260,136,80,544],[260,136,528,96],[260,520,80,160],[260,520,144,96],[516,72,144,288],[516,72,272,160],[516,136,80,288],[516,136,272,96],[516,264,80,160],[516,264,144,96]]
theorem ns_eq : ((okMatch 4 (domain 3)).filter (looseApart sc)) = ns := by decide +kernel
def sf : List (List Nat) := [[33,18,12,320,640],[33,18,12,576,384],[33,18,68,264,640],[33,18,68,520,384],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,136,576],[33,18,516,72,384],[33,18,516,136,320],[33,66,12,272,640],[33,66,12,528,384],[33,66,20,264,640],[33,66,20,520,384],[33,66,132,264,528],[33,66,132,520,272],[33,66,260,136,528],[33,66,260,520,144],[33,66,516,136,272],[33,66,516,264,144],[33,130,12,272,576],[33,130,12,528,320],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,264,528],[33,130,68,520,272],[33,130,260,72,528],[33,130,260,520,80],[33,130,516,72,272],[33,130,516,264,80],[33,258,12,80,640],[33,258,12,144,576],[33,258,20,72,640],[33,258,20,136,576],[33,258,68,136,528],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,258,516,136,80],[33,514,12,80,384],[33,514,12,144,320],[33,514,20,72,384],[33,514,20,136,320],[33,514,68,136,272],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[33,514,260,136,80],[65,18,12,288,640],[65,18,12,544,384],[65,18,36,264,640],[65,18,36,520,384],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,136,544],[65,18,260,520,160],[65,18,516,136,288],[65,18,516,264,160],[65,130,12,272,544],[65,130,12,528,288],[65,130,20,264,544],[65,130,20,520,288],[65,130,36,264,528],[65,130,36,520,272],[65,258,12,144,544],[65,258,12,528,160],[65,258,20,136,544],[65,258,20,520,160],[65,258,36,136,528],[65,258,36,520,144],[65,514,12,144,288],[65,514,12,272,160],[65,514,20,136,288],[65,514,20,264,160],[65,514,36,136,272],[65,514,36,264,144],[129,18,12,288,576],[129,18,12,544,320],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288],[129,18,260,72,544],[129,18,260,520,96],[129,18,516,72,288],[129,18,516,264,96],[129,66,12,272,544],[129,66,12,528,288],[129,66,20,264,544],[129,66,20,520,288],[129,66,36,264,528],[129,66,36,520,272],[129,258,12,80,544],[129,258,12,528,96],[129,258,20,72,544],[129,258,20,520,96],[129,258,36,72,528],[129,258,36,520,80],[129,514,12,80,288],[129,514,12,272,96],[129,514,20,72,288],[129,514,20,264,96],[129,514,36,72,272],[129,514,36,264,80],[257,18,12,96,640],[257,18,12,160,576],[257,18,36,72,640],[257,18,36,136,576],[257,18,68,136,544],[257,18,68,520,160],[257,18,132,72,544],[257,18,132,520,96],[257,18,516,72,160],[257,18,516,136,96],[257,66,12,144,544],[257,66,12,528,160],[257,66,20,136,544],[257,66,20,520,160],[257,66,36,136,528],[257,66,36,520,144],[257,130,12,80,544],[257,130,12,528,96],[257,130,20,72,544],[257,130,20,520,96],[257,130,36,72,528],[257,130,36,520,80],[257,514,12,80,160],[257,514,12,144,96],[257,514,20,72,160],[257,514,20,136,96],[257,514,36,72,144],[257,514,36,136,80],[513,18,12,96,384],[513,18,12,160,320],[513,18,36,72,384],[513,18,36,136,320],[513,18,68,136,288],[513,18,68,264,160],[513,18,132,72,288],[513,18,132,264,96],[513,18,260,72,160],[513,18,260,136,96],[513,66,12,144,288],[513,66,12,272,160],[513,66,20,136,288],[513,66,20,264,160],[513,66,36,136,272],[513,66,36,264,144],[513,130,12,80,288],[513,130,12,272,96],[513,130,20,72,288],[513,130,20,264,96],[513,130,36,72,272],[513,130,36,264,80],[513,258,12,80,160],[513,258,12,144,96],[513,258,20,72,160],[513,258,20,136,96],[513,258,36,72,144],[513,258,36,136,80]]
def sm : List (List Nat) := [[65,130,260,520],[65,130,516,264],[65,258,12,640],[65,258,132,520],[65,258,516,136],[65,514,12,384],[65,514,132,264],[65,514,260,136],[129,66,260,520],[129,66,516,264],[129,258,12,576],[129,258,68,520],[129,258,516,72],[129,514,12,320],[129,514,68,264],[129,514,260,72],[257,66,12,640],[257,66,132,520],[257,66,516,136],[257,130,12,576],[257,130,68,520],[257,130,516,72],[257,514,68,136],[257,514,132,72],[513,66,12,384],[513,66,132,264],[513,66,260,136],[513,130,12,320],[513,130,68,264],[513,130,260,72],[513,258,68,136],[513,258,132,72]]
theorem sf_eq : fullL.filter (looseApart sc)=sf := by decide +kernel
theorem sm_eq : nearL.filter (looseApart sc)=sm := by decide +kernel
theorem fuse {X : List (List Nat)} {N : List Nat} :
  X.filter (fun A => looseApart sc A && looseApart N A && !looseRainbowThree sc N A) =
  (X.filter (looseApart sc)).filter (fun A => looseApart N A && !looseRainbowThree sc N A) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro A _
  cases looseApart sc A <;> cases looseApart N A <;> cases looseRainbowThree sc N A <;> rfl
 def n0 : List Nat := [12,80,288,640]
theorem ok0 : checkSN 48 sc n0=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n1 : List Nat := [12,80,544,384]
theorem ok1 : checkSN 48 sc n1=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n2 : List Nat := [12,144,288,576]
theorem ok2 : checkSN 48 sc n2=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n3 : List Nat := [12,144,544,320]
theorem ok3 : checkSN 48 sc n3=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n4 : List Nat := [12,272,96,640]
theorem ok4 : checkSN 48 sc n4=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n5 : List Nat := [12,272,160,576]
theorem ok5 : checkSN 48 sc n5=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n6 : List Nat := [12,528,96,384]
theorem ok6 : checkSN 48 sc n6=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n7 : List Nat := [12,528,160,320]
theorem ok7 : checkSN 48 sc n7=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n8 : List Nat := [20,72,288,640]
theorem ok8 : checkSN 48 sc n8=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n9 : List Nat := [20,72,544,384]
theorem ok9 : checkSN 48 sc n9=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n10 : List Nat := [20,136,288,576]
theorem ok10 : checkSN 48 sc n10=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n11 : List Nat := [20,136,544,320]
theorem ok11 : checkSN 48 sc n11=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n12 : List Nat := [20,264,96,640]
theorem ok12 : checkSN 48 sc n12=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n13 : List Nat := [20,264,160,576]
theorem ok13 : checkSN 48 sc n13=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n14 : List Nat := [20,520,96,384]
theorem ok14 : checkSN 48 sc n14=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n15 : List Nat := [20,520,160,320]
theorem ok15 : checkSN 48 sc n15=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n16 : List Nat := [36,72,272,640]
theorem ok16 : checkSN 48 sc n16=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n17 : List Nat := [36,72,528,384]
theorem ok17 : checkSN 48 sc n17=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n18 : List Nat := [36,136,272,576]
theorem ok18 : checkSN 48 sc n18=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n19 : List Nat := [36,136,528,320]
theorem ok19 : checkSN 48 sc n19=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n20 : List Nat := [36,264,80,640]
theorem ok20 : checkSN 48 sc n20=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n21 : List Nat := [36,264,144,576]
theorem ok21 : checkSN 48 sc n21=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n22 : List Nat := [36,520,80,384]
theorem ok22 : checkSN 48 sc n22=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n23 : List Nat := [36,520,144,320]
theorem ok23 : checkSN 48 sc n23=true := by
  unfold checkSN; rw [nearL_eq,fuse,sm_eq]; decide +kernel
def n24 : List Nat := [68,136,272,544]
def a24 : List (List Nat) := [[33,66,12,528,384],[33,514,20,72,384],[65,18,12,288,640],[257,18,36,72,640]]
def m24 : List (List Nat) := [[65,514,12,384],[257,66,12,640],[257,514,132,72]]
theorem a24_eq : shortlistA sc n24 = a24 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m24_eq : shortlistM 48 sc n24 = m24 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok24 : checkSN 48 sc n24=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a24_eq,m24_eq]; decide +kernel
def n25 : List Nat := [68,136,528,288]
def a25 : List (List Nat) := [[33,66,12,272,640],[33,258,20,72,640],[65,18,12,544,384],[513,18,36,72,384]]
def m25 : List (List Nat) := [[65,258,12,640],[513,66,12,384],[513,258,132,72]]
theorem a25_eq : shortlistA sc n25 = a25 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m25_eq : shortlistM 48 sc n25 = m25 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok25 : checkSN 48 sc n25=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a25_eq,m25_eq]; decide +kernel
def n26 : List Nat := [68,264,144,544]
def a26 : List (List Nat) := [[33,18,132,520,320],[33,18,516,136,320],[33,66,20,520,384],[33,514,12,80,384],[33,514,20,136,320],[257,514,36,136,80],[513,18,36,136,320],[513,66,20,136,288]]
def m26 : List (List Nat) := [[257,66,132,520],[257,66,516,136],[513,66,12,384]]
theorem a26_eq : shortlistA sc n26 = a26 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m26_eq : shortlistM 48 sc n26 = m26 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok26 : checkSN 48 sc n26=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a26_eq,m26_eq]; decide +kernel
def n27 : List Nat := [68,264,528,160]
def a27 : List (List Nat) := [[33,18,132,520,320],[33,18,516,136,320],[33,514,20,136,320],[65,18,36,520,384],[65,514,36,136,272],[513,18,12,96,384],[513,18,36,136,320],[513,258,20,136,96]]
def m27 : List (List Nat) := [[65,258,132,520],[65,258,516,136],[65,514,12,384]]
theorem a27_eq : shortlistA sc n27 = a27 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m27_eq : shortlistM 48 sc n27 = m27 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok27 : checkSN 48 sc n27=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a27_eq,m27_eq]; decide +kernel
def n28 : List Nat := [68,520,144,288]
def a28 : List (List Nat) := [[33,18,132,264,576],[33,18,260,136,576],[33,66,20,264,640],[33,258,12,80,640],[33,258,20,136,576],[257,18,36,136,576],[257,66,20,136,544],[513,258,36,136,80]]
def m28 : List (List Nat) := [[257,66,12,640],[513,66,132,264],[513,66,260,136]]
theorem a28_eq : shortlistA sc n28 = a28 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m28_eq : shortlistM 48 sc n28 = m28 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok28 : checkSN 48 sc n28=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a28_eq,m28_eq]; decide +kernel
def n29 : List Nat := [68,520,272,160]
def a29 : List (List Nat) := [[33,18,132,264,576],[33,18,260,136,576],[33,258,20,136,576],[65,18,36,264,640],[65,258,36,136,528],[257,18,12,96,640],[257,18,36,136,576],[257,514,20,136,96]]
def m29 : List (List Nat) := [[65,258,12,640],[65,514,132,264],[65,514,260,136]]
theorem a29_eq : shortlistA sc n29 = a29 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m29_eq : shortlistM 48 sc n29 = m29 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok29 : checkSN 48 sc n29=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a29_eq,m29_eq]; decide +kernel
def n30 : List Nat := [132,72,272,544]
def a30 : List (List Nat) := [[33,130,12,528,320],[33,514,20,136,320],[129,18,12,288,576],[257,18,36,136,576]]
def m30 : List (List Nat) := [[129,514,12,320],[257,130,12,576],[257,514,68,136]]
theorem a30_eq : shortlistA sc n30 = a30 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m30_eq : shortlistM 48 sc n30 = m30 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok30 : checkSN 48 sc n30=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a30_eq,m30_eq]; decide +kernel
def n31 : List Nat := [132,72,528,288]
def a31 : List (List Nat) := [[33,130,12,272,576],[33,258,20,136,576],[129,18,12,544,320],[513,18,36,136,320]]
def m31 : List (List Nat) := [[129,258,12,576],[513,130,12,320],[513,258,68,136]]
theorem a31_eq : shortlistA sc n31 = a31 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m31_eq : shortlistM 48 sc n31 = m31 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok31 : checkSN 48 sc n31=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a31_eq,m31_eq]; decide +kernel
def n32 : List Nat := [132,264,80,544]
def a32 : List (List Nat) := [[33,18,68,520,384],[33,18,516,72,384],[33,130,20,520,320],[33,514,12,144,320],[33,514,20,72,384],[257,514,36,72,144],[513,18,36,72,384],[513,130,20,72,288]]
def m32 : List (List Nat) := [[257,130,68,520],[257,130,516,72],[513,130,12,320]]
theorem a32_eq : shortlistA sc n32 = a32 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m32_eq : shortlistM 48 sc n32 = m32 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok32 : checkSN 48 sc n32=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a32_eq,m32_eq]; decide +kernel
def n33 : List Nat := [132,264,528,96]
def a33 : List (List Nat) := [[33,18,68,520,384],[33,18,516,72,384],[33,514,20,72,384],[129,18,36,520,320],[129,514,36,72,272],[513,18,12,160,320],[513,18,36,72,384],[513,258,20,72,160]]
def m33 : List (List Nat) := [[129,258,68,520],[129,258,516,72],[129,514,12,320]]
theorem a33_eq : shortlistA sc n33 = a33 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m33_eq : shortlistM 48 sc n33 = m33 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok33 : checkSN 48 sc n33=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a33_eq,m33_eq]; decide +kernel
def n34 : List Nat := [132,520,80,288]
def a34 : List (List Nat) := [[33,18,68,264,640],[33,18,260,72,640],[33,130,20,264,576],[33,258,12,144,576],[33,258,20,72,640],[257,18,36,72,640],[257,130,20,72,544],[513,258,36,72,144]]
def m34 : List (List Nat) := [[257,130,12,576],[513,130,68,264],[513,130,260,72]]
theorem a34_eq : shortlistA sc n34 = a34 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m34_eq : shortlistM 48 sc n34 = m34 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok34 : checkSN 48 sc n34=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a34_eq,m34_eq]; decide +kernel
def n35 : List Nat := [132,520,272,96]
def a35 : List (List Nat) := [[33,18,68,264,640],[33,18,260,72,640],[33,258,20,72,640],[129,18,36,264,576],[129,258,36,72,528],[257,18,12,160,576],[257,18,36,72,640],[257,514,20,72,160]]
def m35 : List (List Nat) := [[129,258,12,576],[129,514,68,264],[129,514,260,72]]
theorem a35_eq : shortlistA sc n35 = a35 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m35_eq : shortlistM 48 sc n35 = m35 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok35 : checkSN 48 sc n35=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a35_eq,m35_eq]; decide +kernel
def n36 : List Nat := [260,72,144,544]
def a36 : List (List Nat) := [[33,18,132,520,320],[33,18,516,136,320],[33,130,20,520,320],[129,18,12,288,576],[129,18,36,520,320],[129,66,20,520,288],[257,18,36,136,576],[257,130,36,520,80]]
def m36 : List (List Nat) := [[257,66,132,520],[257,66,516,136],[257,130,12,576]]
theorem a36_eq : shortlistA sc n36 = a36 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m36_eq : shortlistM 48 sc n36 = m36 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok36 : checkSN 48 sc n36=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a36_eq,m36_eq]; decide +kernel
def n37 : List Nat := [260,72,528,160]
def a37 : List (List Nat) := [[33,18,132,520,320],[33,18,516,136,320],[33,130,12,272,576],[33,130,20,520,320],[33,258,20,136,576],[65,130,36,520,272],[129,18,36,520,320],[129,258,20,520,96]]
def m37 : List (List Nat) := [[65,258,132,520],[65,258,516,136],[129,258,12,576]]
theorem a37_eq : shortlistA sc n37 = a37 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m37_eq : shortlistM 48 sc n37 = m37 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok37 : checkSN 48 sc n37=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a37_eq,m37_eq]; decide +kernel
def n38 : List Nat := [260,136,80,544]
def a38 : List (List Nat) := [[33,18,68,520,384],[33,18,516,72,384],[33,66,20,520,384],[65,18,12,288,640],[65,18,36,520,384],[65,130,20,520,288],[257,18,36,72,640],[257,66,36,520,144]]
def m38 : List (List Nat) := [[257,66,12,640],[257,130,68,520],[257,130,516,72]]
theorem a38_eq : shortlistA sc n38 = a38 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m38_eq : shortlistM 48 sc n38 = m38 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok38 : checkSN 48 sc n38=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a38_eq,m38_eq]; decide +kernel
def n39 : List Nat := [260,136,528,96]
def a39 : List (List Nat) := [[33,18,68,520,384],[33,18,516,72,384],[33,66,12,272,640],[33,66,20,520,384],[33,258,20,72,640],[65,18,36,520,384],[65,258,20,520,160],[129,66,36,520,272]]
def m39 : List (List Nat) := [[65,258,12,640],[129,258,68,520],[129,258,516,72]]
theorem a39_eq : shortlistA sc n39 = a39 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m39_eq : shortlistM 48 sc n39 = m39 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok39 : checkSN 48 sc n39=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a39_eq,m39_eq]; decide +kernel
def n40 : List Nat := [260,520,80,160]
def a40 : List (List Nat) := [[33,130,20,264,576],[33,258,12,144,576],[65,18,36,264,640],[257,18,12,96,640]]
def m40 : List (List Nat) := [[65,130,516,264],[65,258,12,640],[257,130,12,576]]
theorem a40_eq : shortlistA sc n40 = a40 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m40_eq : shortlistM 48 sc n40 = m40 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok40 : checkSN 48 sc n40=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a40_eq,m40_eq]; decide +kernel
def n41 : List Nat := [260,520,144,96]
def a41 : List (List Nat) := [[33,66,20,264,640],[33,258,12,80,640],[129,18,36,264,576],[257,18,12,160,576]]
def m41 : List (List Nat) := [[129,66,516,264],[129,258,12,576],[257,66,12,640]]
theorem a41_eq : shortlistA sc n41 = a41 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m41_eq : shortlistM 48 sc n41 = m41 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok41 : checkSN 48 sc n41=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a41_eq,m41_eq]; decide +kernel
def n42 : List Nat := [516,72,144,288]
def a42 : List (List Nat) := [[33,18,132,264,576],[33,18,260,136,576],[33,130,20,264,576],[129,18,12,544,320],[129,18,36,264,576],[129,66,20,264,544],[513,18,36,136,320],[513,130,36,264,80]]
def m42 : List (List Nat) := [[513,66,132,264],[513,66,260,136],[513,130,12,320]]
theorem a42_eq : shortlistA sc n42 = a42 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m42_eq : shortlistM 48 sc n42 = m42 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok42 : checkSN 48 sc n42=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a42_eq,m42_eq]; decide +kernel
def n43 : List Nat := [516,72,272,160]
def a43 : List (List Nat) := [[33,18,132,264,576],[33,18,260,136,576],[33,130,12,528,320],[33,130,20,264,576],[33,514,20,136,320],[65,130,36,264,528],[129,18,36,264,576],[129,514,20,264,96]]
def m43 : List (List Nat) := [[65,514,132,264],[65,514,260,136],[129,514,12,320]]
theorem a43_eq : shortlistA sc n43 = a43 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m43_eq : shortlistM 48 sc n43 = m43 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok43 : checkSN 48 sc n43=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a43_eq,m43_eq]; decide +kernel
def n44 : List Nat := [516,136,80,288]
def a44 : List (List Nat) := [[33,18,68,264,640],[33,18,260,72,640],[33,66,20,264,640],[65,18,12,544,384],[65,18,36,264,640],[65,130,20,264,544],[513,18,36,72,384],[513,66,36,264,144]]
def m44 : List (List Nat) := [[513,66,12,384],[513,130,68,264],[513,130,260,72]]
theorem a44_eq : shortlistA sc n44 = a44 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m44_eq : shortlistM 48 sc n44 = m44 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok44 : checkSN 48 sc n44=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a44_eq,m44_eq]; decide +kernel
def n45 : List Nat := [516,136,272,96]
def a45 : List (List Nat) := [[33,18,68,264,640],[33,18,260,72,640],[33,66,12,528,384],[33,66,20,264,640],[33,514,20,72,384],[65,18,36,264,640],[65,514,20,264,160],[129,66,36,264,528]]
def m45 : List (List Nat) := [[65,514,12,384],[129,514,68,264],[129,514,260,72]]
theorem a45_eq : shortlistA sc n45 = a45 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m45_eq : shortlistM 48 sc n45 = m45 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok45 : checkSN 48 sc n45=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a45_eq,m45_eq]; decide +kernel
def n46 : List Nat := [516,264,80,160]
def a46 : List (List Nat) := [[33,130,20,520,320],[33,514,12,144,320],[65,18,36,520,384],[513,18,12,96,384]]
def m46 : List (List Nat) := [[65,130,260,520],[65,514,12,384],[513,130,12,320]]
theorem a46_eq : shortlistA sc n46 = a46 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m46_eq : shortlistM 48 sc n46 = m46 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok46 : checkSN 48 sc n46=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a46_eq,m46_eq]; decide +kernel
def n47 : List Nat := [516,264,144,96]
def a47 : List (List Nat) := [[33,66,20,520,384],[33,514,12,80,384],[129,18,36,520,320],[513,18,12,160,320]]
def m47 : List (List Nat) := [[129,66,260,520],[129,514,12,320],[513,66,12,384]]
theorem a47_eq : shortlistA sc n47 = a47 := by
  unfold shortlistA; rw [fullL_eq,fuse,sf_eq]; decide +kernel
theorem m47_eq : shortlistM 48 sc n47 = m47 := by
  unfold shortlistM; rw [nearL_eq,fuse,sm_eq]; decide +kernel
theorem ok47 : checkSN 48 sc n47=true := by
  apply checkSN_of_fast; unfold fastSN; rw [a47_eq,m47_eq]; decide +kernel
theorem short_prefix : checkS 3 48 sc=true := by
  unfold checkS; rw [ns_eq]; change ([n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31,n32,n33,n34,n35,n36,n37,n38,n39,n40,n41,n42,n43,n44,n45,n46,n47] : List (List Nat)).all (checkSN 48 sc)=true
  simp only [List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,Bool.and_self]
#print axioms short_prefix
end ShanRankNineArithmetic.B51Geometry.LooseTransport20.R15X3X48P0
