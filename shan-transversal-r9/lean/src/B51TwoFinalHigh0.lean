import B51Four5444Complete
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51Zero
def p00_all1 : List (List Nat) := []
theorem p00_all1_cover : p00_all1=branchOK b10 false 1 := by decide +kernel
theorem p00_all1_ok : (p00_all1).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := rfl
def p00_2_0 : List (List Nat) := [[5,10,80,288,640],[5,10,144,288,576],[5,10,144,544,320],[5,10,272,160,576],[5,10,528,160,320],[5,18,40,320,640],[5,18,72,288,640],[5,18,136,288,576],[5,18,136,544,320],[5,18,264,160,576],[5,18,520,160,320],[5,34,72,272,640]]
theorem p00_2_0_ok : p00_2_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_2_12 : List (List Nat) := [[5,34,136,272,576],[5,34,136,528,320],[5,34,264,80,640],[5,34,264,144,576],[5,34,520,144,320],[5,66,40,272,640],[5,66,136,272,544],[5,66,136,528,288],[5,66,264,144,544],[5,66,264,528,160],[5,66,520,144,288],[5,66,520,272,160]]
theorem p00_2_12_ok : p00_2_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_2_24 : List (List Nat) := [[5,130,40,272,576],[5,130,40,528,320],[5,130,72,272,544],[5,130,72,528,288],[5,130,264,80,544],[5,130,520,80,288],[5,258,40,80,640],[5,258,40,144,576],[5,258,72,144,544],[5,258,72,528,160],[5,258,136,80,544],[5,258,520,80,160]]
theorem p00_2_24_ok : p00_2_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_2_36 : List (List Nat) := [[5,514,40,144,320],[5,514,72,144,288],[5,514,72,272,160],[5,514,136,80,288],[5,514,264,80,160]]
theorem p00_2_36_ok : p00_2_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all2 : List (List Nat) := p00_2_0 ++ p00_2_12 ++ p00_2_24 ++ p00_2_36
theorem p00_all2_cover : p00_all2=branchOK b10 false 2 := by decide +kernel
theorem p00_all2_ok : (p00_all2).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all2,List.all_append,Bool.and_self,p00_2_0_ok,p00_2_12_ok,p00_2_24_ok,p00_2_36_ok]
def p00_3_0 : List (List Nat) := [[9,18,36,320,640],[9,18,68,288,640],[9,18,132,288,576],[9,18,132,544,320],[9,18,260,160,576],[9,18,516,160,320],[9,34,20,320,640],[9,34,68,272,640],[9,34,132,272,576],[9,34,132,528,320],[9,34,260,80,640],[9,34,260,144,576]]
theorem p00_3_0_ok : p00_3_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_3_12 : List (List Nat) := [[9,34,516,144,320],[9,66,20,288,640],[9,66,36,272,640],[9,66,132,272,544],[9,66,132,528,288],[9,66,260,144,544],[9,66,260,528,160],[9,66,516,144,288],[9,66,516,272,160],[9,130,20,288,576],[9,130,20,544,320],[9,130,36,272,576]]
theorem p00_3_12_ok : p00_3_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_3_24 : List (List Nat) := [[9,130,36,528,320],[9,130,68,272,544],[9,130,68,528,288],[9,130,260,80,544],[9,130,516,80,288],[9,258,20,160,576],[9,258,36,80,640],[9,258,36,144,576],[9,258,68,144,544],[9,258,68,528,160],[9,258,132,80,544],[9,258,516,80,160]]
theorem p00_3_24_ok : p00_3_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_3_36 : List (List Nat) := [[9,514,20,160,320],[9,514,36,144,320],[9,514,68,144,288],[9,514,68,272,160],[9,514,132,80,288],[9,514,260,80,160]]
theorem p00_3_36_ok : p00_3_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all3 : List (List Nat) := p00_3_0 ++ p00_3_12 ++ p00_3_24 ++ p00_3_36
theorem p00_all3_cover : p00_all3=branchOK b10 false 3 := by decide +kernel
theorem p00_all3_ok : (p00_all3).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all3,List.all_append,Bool.and_self,p00_3_0_ok,p00_3_12_ok,p00_3_24_ok,p00_3_36_ok]
def p00_4_0 : List (List Nat) := [[17,10,36,320,640],[17,10,68,288,640],[17,10,132,288,576],[17,10,132,544,320],[17,10,260,160,576],[17,10,516,160,320],[17,34,68,264,640],[17,34,132,264,576],[17,34,132,520,320],[17,34,260,72,640],[17,34,260,136,576],[17,34,516,136,320]]
theorem p00_4_0_ok : p00_4_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_4_12 : List (List Nat) := [[17,66,36,264,640],[17,66,132,264,544],[17,66,132,520,288],[17,66,260,40,640],[17,66,260,136,544],[17,66,260,520,160],[17,66,516,136,288],[17,66,516,264,160],[17,130,36,264,576],[17,130,36,520,320],[17,130,68,264,544],[17,130,68,520,288]]
theorem p00_4_12_ok : p00_4_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_4_24 : List (List Nat) := [[17,130,260,40,576],[17,130,260,72,544],[17,130,516,40,320],[17,130,516,72,288],[17,258,36,72,640],[17,258,36,136,576],[17,258,68,40,640],[17,258,68,136,544],[17,258,68,520,160],[17,258,132,40,576],[17,258,132,72,544],[17,258,516,72,160]]
theorem p00_4_24_ok : p00_4_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_4_36 : List (List Nat) := [[17,514,36,136,320],[17,514,68,136,288],[17,514,68,264,160],[17,514,132,40,320],[17,514,132,72,288],[17,514,260,72,160]]
theorem p00_4_36_ok : p00_4_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all4 : List (List Nat) := p00_4_0 ++ p00_4_12 ++ p00_4_24 ++ p00_4_36
theorem p00_all4_cover : p00_all4=branchOK b10 false 4 := by decide +kernel
theorem p00_all4_ok : (p00_all4).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all4,List.all_append,Bool.and_self,p00_4_0_ok,p00_4_12_ok,p00_4_24_ok,p00_4_36_ok]
def p00_5_0 : List (List Nat) := [[33,10,20,320,640],[33,10,68,272,640],[33,10,132,272,576],[33,10,132,528,320],[33,10,260,80,640],[33,10,260,144,576],[33,10,516,144,320],[33,18,68,264,640],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,136,576]]
theorem p00_5_0_ok : p00_5_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_5_12 : List (List Nat) := [[33,18,516,136,320],[33,66,20,264,640],[33,66,132,264,528],[33,66,132,520,272],[33,66,260,136,528],[33,66,260,520,144],[33,66,516,136,272],[33,66,516,264,144],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,264,528],[33,130,68,520,272]]
theorem p00_5_12_ok : p00_5_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_5_24 : List (List Nat) := [[33,130,260,72,528],[33,130,260,520,80],[33,130,516,72,272],[33,130,516,264,80],[33,258,20,72,640],[33,258,20,136,576],[33,258,68,136,528],[33,258,68,520,144],[33,258,132,72,528],[33,258,132,520,80],[33,258,516,72,144],[33,258,516,136,80]]
theorem p00_5_24_ok : p00_5_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_5_36 : List (List Nat) := [[33,514,20,136,320],[33,514,68,136,272],[33,514,68,264,144],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[33,514,260,136,80]]
theorem p00_5_36_ok : p00_5_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all5 : List (List Nat) := p00_5_0 ++ p00_5_12 ++ p00_5_24 ++ p00_5_36
theorem p00_all5_cover : p00_all5=branchOK b10 false 5 := by decide +kernel
theorem p00_all5_ok : (p00_all5).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all5,List.all_append,Bool.and_self,p00_5_0_ok,p00_5_12_ok,p00_5_24_ok,p00_5_36_ok]
def p00_6_0 : List (List Nat) := [[65,10,20,288,640],[65,10,36,272,640],[65,10,132,272,544],[65,10,132,528,288],[65,10,260,144,544],[65,10,260,528,160],[65,10,516,144,288],[65,10,516,272,160],[65,18,36,264,640],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,40,640]]
theorem p00_6_0_ok : p00_6_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_6_12 : List (List Nat) := [[65,18,260,136,544],[65,18,260,520,160],[65,18,516,136,288],[65,18,516,264,160],[65,34,20,264,640],[65,34,132,264,528],[65,34,132,520,272],[65,34,260,136,528],[65,34,260,520,144],[65,34,516,136,272],[65,34,516,264,144],[65,130,20,264,544]]
theorem p00_6_12_ok : p00_6_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_6_24 : List (List Nat) := [[65,130,20,520,288],[65,130,36,264,528],[65,130,36,520,272],[65,130,260,40,528],[65,130,516,40,272],[65,258,20,40,640],[65,258,20,136,544],[65,258,20,520,160],[65,258,36,136,528],[65,258,36,520,144],[65,258,132,40,528],[65,258,516,40,144]]
theorem p00_6_24_ok : p00_6_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_6_36 : List (List Nat) := [[65,514,20,136,288],[65,514,20,264,160],[65,514,36,136,272],[65,514,36,264,144],[65,514,132,40,272],[65,514,260,40,144]]
theorem p00_6_36_ok : p00_6_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all6 : List (List Nat) := p00_6_0 ++ p00_6_12 ++ p00_6_24 ++ p00_6_36
theorem p00_all6_cover : p00_all6=branchOK b10 false 6 := by decide +kernel
theorem p00_all6_ok : (p00_all6).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all6,List.all_append,Bool.and_self,p00_6_0_ok,p00_6_12_ok,p00_6_24_ok,p00_6_36_ok]
def p00_7_0 : List (List Nat) := [[129,10,20,288,576],[129,10,20,544,320],[129,10,36,272,576],[129,10,36,528,320],[129,10,68,272,544],[129,10,68,528,288],[129,10,260,80,544],[129,10,516,80,288],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288]]
theorem p00_7_0_ok : p00_7_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_7_12 : List (List Nat) := [[129,18,260,40,576],[129,18,260,72,544],[129,18,516,40,320],[129,18,516,72,288],[129,34,20,264,576],[129,34,20,520,320],[129,34,68,264,528],[129,34,68,520,272],[129,34,260,72,528],[129,34,260,520,80],[129,34,516,72,272],[129,34,516,264,80]]
theorem p00_7_12_ok : p00_7_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_7_24 : List (List Nat) := [[129,66,20,264,544],[129,66,20,520,288],[129,66,36,264,528],[129,66,36,520,272],[129,66,260,40,528],[129,66,516,40,272],[129,258,20,40,576],[129,258,20,72,544],[129,258,36,72,528],[129,258,36,520,80],[129,258,68,40,528],[129,258,516,40,80]]
theorem p00_7_24_ok : p00_7_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_7_36 : List (List Nat) := [[129,514,20,40,320],[129,514,20,72,288],[129,514,36,72,272],[129,514,36,264,80],[129,514,68,40,272],[129,514,260,40,80]]
theorem p00_7_36_ok : p00_7_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all7 : List (List Nat) := p00_7_0 ++ p00_7_12 ++ p00_7_24 ++ p00_7_36
theorem p00_all7_cover : p00_all7=branchOK b10 false 7 := by decide +kernel
theorem p00_all7_ok : (p00_all7).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all7,List.all_append,Bool.and_self,p00_7_0_ok,p00_7_12_ok,p00_7_24_ok,p00_7_36_ok]
def p00_8_0 : List (List Nat) := [[257,10,20,160,576],[257,10,36,80,640],[257,10,36,144,576],[257,10,68,144,544],[257,10,68,528,160],[257,10,132,80,544],[257,10,516,80,160],[257,18,36,72,640],[257,18,36,136,576],[257,18,68,40,640],[257,18,68,136,544],[257,18,68,520,160]]
theorem p00_8_0_ok : p00_8_0.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_8_12 : List (List Nat) := [[257,18,132,40,576],[257,18,132,72,544],[257,18,516,72,160],[257,34,20,72,640],[257,34,20,136,576],[257,34,68,136,528],[257,34,68,520,144],[257,34,132,72,528],[257,34,132,520,80],[257,34,516,72,144],[257,34,516,136,80],[257,66,20,40,640]]
theorem p00_8_12_ok : p00_8_12.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_8_24 : List (List Nat) := [[257,66,20,136,544],[257,66,20,520,160],[257,66,36,136,528],[257,66,36,520,144],[257,66,132,40,528],[257,66,516,40,144],[257,130,20,40,576],[257,130,20,72,544],[257,130,36,72,528],[257,130,36,520,80],[257,130,68,40,528],[257,130,516,40,80]]
theorem p00_8_24_ok : p00_8_24.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_8_36 : List (List Nat) := [[257,514,20,72,160],[257,514,36,72,144],[257,514,36,136,80],[257,514,68,40,144],[257,514,132,40,80]]
theorem p00_8_36_ok : p00_8_36.all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by decide +kernel
def p00_all8 : List (List Nat) := p00_8_0 ++ p00_8_12 ++ p00_8_24 ++ p00_8_36
theorem p00_all8_cover : p00_all8=branchOK b10 false 8 := by decide +kernel
theorem p00_all8_ok : (p00_all8).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := by simp only [p00_all8,List.all_append,Bool.and_self,p00_8_0_ok,p00_8_12_ok,p00_8_24_ok,p00_8_36_ok]
def p00_all9 : List (List Nat) := []
theorem p00_all9_cover : p00_all9=branchOK b10 false 9 := by decide +kernel
theorem p00_all9_ok : (p00_all9).all (fun C=>!hasDisjoint 3 (badEdges b10 C))=true := rfl
theorem p00_no_bad {C : List Nat} (hC : C∈eligible b10) :
    hasDisjoint 3 (badEdges b10 C)=false := by
  obtain ⟨j,hj,h⟩ := branchCovers (near:=false) (B:=b10) (C:=C) hC
  have hjs : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
    simp at hj
    omega
  rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [←p00_all1_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all1_ok _ h)
  · rw [←p00_all2_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all2_ok _ h)
  · rw [←p00_all3_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all3_ok _ h)
  · rw [←p00_all4_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all4_ok _ h)
  · rw [←p00_all5_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all5_ok _ h)
  · rw [←p00_all6_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all6_ok _ h)
  · rw [←p00_all7_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all7_ok _ h)
  · rw [←p00_all8_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all8_ok _ h)
  · rw [←p00_all9_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p00_all9_ok _ h)
#print axioms p00_no_bad
def p10_all1 : List (List Nat) := []
theorem p10_all1_cover : p10_all1=branchOK b46 false 1 := by decide +kernel
theorem p10_all1_ok : (p10_all1).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := rfl
def p10_2_0 : List (List Nat) := [[5,10,80,288,640],[5,10,144,288,576],[5,10,144,544,320],[5,10,272,160,576],[5,18,40,320,640],[5,18,72,288,640],[5,18,136,288,576],[5,18,136,544,320],[5,18,264,160,576],[5,18,520,160,320],[5,34,24,320,640],[5,34,72,272,640]]
theorem p10_2_0_ok : p10_2_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_2_12 : List (List Nat) := [[5,34,136,272,576],[5,34,264,80,640],[5,34,264,144,576],[5,34,520,144,320],[5,66,24,288,640],[5,66,40,272,640],[5,66,136,272,544],[5,66,264,144,544],[5,66,520,144,288],[5,66,520,272,160],[5,130,24,288,576],[5,130,24,544,320]]
theorem p10_2_12_ok : p10_2_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_2_24 : List (List Nat) := [[5,130,40,272,576],[5,130,72,272,544],[5,130,264,80,544],[5,130,520,80,288],[5,258,24,160,576],[5,258,40,80,640],[5,258,40,144,576],[5,258,72,144,544],[5,258,136,80,544],[5,258,520,80,160],[5,514,24,160,320],[5,514,40,144,320]]
theorem p10_2_24_ok : p10_2_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_2_36 : List (List Nat) := [[5,514,72,144,288],[5,514,72,272,160],[5,514,136,80,288],[5,514,264,80,160]]
theorem p10_2_36_ok : p10_2_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all2 : List (List Nat) := p10_2_0 ++ p10_2_12 ++ p10_2_24 ++ p10_2_36
theorem p10_all2_cover : p10_all2=branchOK b46 false 2 := by decide +kernel
theorem p10_all2_ok : (p10_all2).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all2,List.all_append,Bool.and_self,p10_2_0_ok,p10_2_12_ok,p10_2_24_ok,p10_2_36_ok]
def p10_all3 : List (List Nat) := []
theorem p10_all3_cover : p10_all3=branchOK b46 false 3 := by decide +kernel
theorem p10_all3_ok : (p10_all3).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := rfl
def p10_4_0 : List (List Nat) := [[17,10,36,320,640],[17,10,68,288,640],[17,10,132,288,576],[17,10,132,544,320],[17,10,260,160,576],[17,10,516,160,320],[17,34,68,264,640],[17,34,132,264,576],[17,34,132,520,320],[17,34,260,72,640],[17,34,260,136,576],[17,34,516,136,320]]
theorem p10_4_0_ok : p10_4_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_4_12 : List (List Nat) := [[17,66,36,264,640],[17,66,132,264,544],[17,66,132,520,288],[17,66,260,40,640],[17,66,260,136,544],[17,66,260,520,160],[17,66,516,136,288],[17,66,516,264,160],[17,130,36,264,576],[17,130,36,520,320],[17,130,68,264,544],[17,130,68,520,288]]
theorem p10_4_12_ok : p10_4_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_4_24 : List (List Nat) := [[17,130,260,40,576],[17,130,260,72,544],[17,130,516,40,320],[17,130,516,72,288],[17,258,36,72,640],[17,258,36,136,576],[17,258,68,40,640],[17,258,68,136,544],[17,258,68,520,160],[17,258,132,40,576],[17,258,132,72,544],[17,258,516,72,160]]
theorem p10_4_24_ok : p10_4_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_4_36 : List (List Nat) := [[17,514,36,136,320],[17,514,68,136,288],[17,514,68,264,160],[17,514,132,40,320],[17,514,132,72,288],[17,514,260,72,160]]
theorem p10_4_36_ok : p10_4_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all4 : List (List Nat) := p10_4_0 ++ p10_4_12 ++ p10_4_24 ++ p10_4_36
theorem p10_all4_cover : p10_all4=branchOK b46 false 4 := by decide +kernel
theorem p10_all4_ok : (p10_all4).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all4,List.all_append,Bool.and_self,p10_4_0_ok,p10_4_12_ok,p10_4_24_ok,p10_4_36_ok]
def p10_5_0 : List (List Nat) := [[33,10,20,320,640],[33,10,68,272,640],[33,10,132,272,576],[33,10,260,80,640],[33,10,260,144,576],[33,10,516,144,320],[33,18,68,264,640],[33,18,132,264,576],[33,18,132,520,320],[33,18,260,72,640],[33,18,260,136,576],[33,18,516,136,320]]
theorem p10_5_0_ok : p10_5_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_5_12 : List (List Nat) := [[33,66,20,264,640],[33,66,132,520,272],[33,66,260,24,640],[33,66,260,520,144],[33,66,516,136,272],[33,66,516,264,144],[33,130,20,264,576],[33,130,20,520,320],[33,130,68,520,272],[33,130,260,24,576],[33,130,260,520,80],[33,130,516,24,320]]
theorem p10_5_12_ok : p10_5_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_5_24 : List (List Nat) := [[33,130,516,72,272],[33,130,516,264,80],[33,258,20,72,640],[33,258,20,136,576],[33,258,68,24,640],[33,258,68,520,144],[33,258,132,24,576],[33,258,132,520,80],[33,258,516,72,144],[33,258,516,136,80],[33,514,20,136,320],[33,514,68,136,272]]
theorem p10_5_24_ok : p10_5_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_5_36 : List (List Nat) := [[33,514,68,264,144],[33,514,132,24,320],[33,514,132,72,272],[33,514,132,264,80],[33,514,260,72,144],[33,514,260,136,80]]
theorem p10_5_36_ok : p10_5_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all5 : List (List Nat) := p10_5_0 ++ p10_5_12 ++ p10_5_24 ++ p10_5_36
theorem p10_all5_cover : p10_all5=branchOK b46 false 5 := by decide +kernel
theorem p10_all5_ok : (p10_all5).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all5,List.all_append,Bool.and_self,p10_5_0_ok,p10_5_12_ok,p10_5_24_ok,p10_5_36_ok]
def p10_6_0 : List (List Nat) := [[65,10,20,288,640],[65,10,36,272,640],[65,10,132,272,544],[65,10,260,144,544],[65,10,516,144,288],[65,10,516,272,160],[65,18,36,264,640],[65,18,132,264,544],[65,18,132,520,288],[65,18,260,40,640],[65,18,260,136,544],[65,18,260,520,160]]
theorem p10_6_0_ok : p10_6_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_6_12 : List (List Nat) := [[65,18,516,136,288],[65,18,516,264,160],[65,34,20,264,640],[65,34,132,520,272],[65,34,260,24,640],[65,34,260,520,144],[65,34,516,136,272],[65,34,516,264,144],[65,130,20,264,544],[65,130,20,520,288],[65,130,36,520,272],[65,130,260,24,544]]
theorem p10_6_12_ok : p10_6_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_6_24 : List (List Nat) := [[65,130,516,24,288],[65,130,516,40,272],[65,258,20,40,640],[65,258,20,136,544],[65,258,20,520,160],[65,258,36,24,640],[65,258,36,520,144],[65,258,132,24,544],[65,258,516,24,160],[65,258,516,40,144],[65,514,20,136,288],[65,514,20,264,160]]
theorem p10_6_24_ok : p10_6_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_6_36 : List (List Nat) := [[65,514,36,136,272],[65,514,36,264,144],[65,514,132,24,288],[65,514,132,40,272],[65,514,260,24,160],[65,514,260,40,144]]
theorem p10_6_36_ok : p10_6_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all6 : List (List Nat) := p10_6_0 ++ p10_6_12 ++ p10_6_24 ++ p10_6_36
theorem p10_all6_cover : p10_all6=branchOK b46 false 6 := by decide +kernel
theorem p10_all6_ok : (p10_all6).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all6,List.all_append,Bool.and_self,p10_6_0_ok,p10_6_12_ok,p10_6_24_ok,p10_6_36_ok]
def p10_7_0 : List (List Nat) := [[129,10,20,288,576],[129,10,20,544,320],[129,10,36,272,576],[129,10,68,272,544],[129,10,260,80,544],[129,10,516,80,288],[129,18,36,264,576],[129,18,36,520,320],[129,18,68,264,544],[129,18,68,520,288],[129,18,260,40,576],[129,18,260,72,544]]
theorem p10_7_0_ok : p10_7_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_7_12 : List (List Nat) := [[129,18,516,40,320],[129,18,516,72,288],[129,34,20,264,576],[129,34,20,520,320],[129,34,68,520,272],[129,34,260,24,576],[129,34,260,520,80],[129,34,516,24,320],[129,34,516,72,272],[129,34,516,264,80],[129,66,20,264,544],[129,66,20,520,288]]
theorem p10_7_12_ok : p10_7_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_7_24 : List (List Nat) := [[129,66,36,520,272],[129,66,260,24,544],[129,66,516,24,288],[129,66,516,40,272],[129,258,20,40,576],[129,258,20,72,544],[129,258,36,24,576],[129,258,36,520,80],[129,258,68,24,544],[129,258,516,40,80],[129,514,20,40,320],[129,514,20,72,288]]
theorem p10_7_24_ok : p10_7_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_7_36 : List (List Nat) := [[129,514,36,24,320],[129,514,36,72,272],[129,514,36,264,80],[129,514,68,24,288],[129,514,68,40,272],[129,514,260,40,80]]
theorem p10_7_36_ok : p10_7_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all7 : List (List Nat) := p10_7_0 ++ p10_7_12 ++ p10_7_24 ++ p10_7_36
theorem p10_all7_cover : p10_all7=branchOK b46 false 7 := by decide +kernel
theorem p10_all7_ok : (p10_all7).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all7,List.all_append,Bool.and_self,p10_7_0_ok,p10_7_12_ok,p10_7_24_ok,p10_7_36_ok]
def p10_8_0 : List (List Nat) := [[257,10,20,160,576],[257,10,36,80,640],[257,10,36,144,576],[257,10,68,144,544],[257,10,132,80,544],[257,10,516,80,160],[257,18,36,72,640],[257,18,36,136,576],[257,18,68,40,640],[257,18,68,136,544],[257,18,68,520,160],[257,18,132,40,576]]
theorem p10_8_0_ok : p10_8_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_8_12 : List (List Nat) := [[257,18,132,72,544],[257,18,516,72,160],[257,34,20,72,640],[257,34,20,136,576],[257,34,68,24,640],[257,34,68,520,144],[257,34,132,24,576],[257,34,132,520,80],[257,34,516,72,144],[257,34,516,136,80],[257,66,20,40,640],[257,66,20,136,544]]
theorem p10_8_12_ok : p10_8_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_8_24 : List (List Nat) := [[257,66,20,520,160],[257,66,36,24,640],[257,66,36,520,144],[257,66,132,24,544],[257,66,516,24,160],[257,66,516,40,144],[257,130,20,40,576],[257,130,20,72,544],[257,130,36,24,576],[257,130,36,520,80],[257,130,68,24,544],[257,130,516,40,80]]
theorem p10_8_24_ok : p10_8_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_8_36 : List (List Nat) := [[257,514,20,72,160],[257,514,36,72,144],[257,514,36,136,80],[257,514,68,24,160],[257,514,68,40,144],[257,514,132,40,80]]
theorem p10_8_36_ok : p10_8_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all8 : List (List Nat) := p10_8_0 ++ p10_8_12 ++ p10_8_24 ++ p10_8_36
theorem p10_all8_cover : p10_all8=branchOK b46 false 8 := by decide +kernel
theorem p10_all8_ok : (p10_all8).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all8,List.all_append,Bool.and_self,p10_8_0_ok,p10_8_12_ok,p10_8_24_ok,p10_8_36_ok]
def p10_9_0 : List (List Nat) := [[513,10,20,160,320],[513,10,36,144,320],[513,10,68,144,288],[513,10,68,272,160],[513,10,132,80,288],[513,10,260,80,160],[513,18,36,136,320],[513,18,68,136,288],[513,18,68,264,160],[513,18,132,40,320],[513,18,132,72,288],[513,18,260,72,160]]
theorem p10_9_0_ok : p10_9_0.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_9_12 : List (List Nat) := [[513,34,20,136,320],[513,34,68,136,272],[513,34,68,264,144],[513,34,132,24,320],[513,34,132,72,272],[513,34,132,264,80],[513,34,260,72,144],[513,34,260,136,80],[513,66,20,136,288],[513,66,20,264,160],[513,66,36,136,272],[513,66,36,264,144]]
theorem p10_9_12_ok : p10_9_12.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_9_24 : List (List Nat) := [[513,66,132,24,288],[513,66,132,40,272],[513,66,260,24,160],[513,66,260,40,144],[513,130,20,40,320],[513,130,20,72,288],[513,130,36,24,320],[513,130,36,72,272],[513,130,36,264,80],[513,130,68,24,288],[513,130,68,40,272],[513,130,260,40,80]]
theorem p10_9_24_ok : p10_9_24.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_9_36 : List (List Nat) := [[513,258,20,72,160],[513,258,36,72,144],[513,258,36,136,80],[513,258,68,24,160],[513,258,68,40,144],[513,258,132,40,80]]
theorem p10_9_36_ok : p10_9_36.all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by decide +kernel
def p10_all9 : List (List Nat) := p10_9_0 ++ p10_9_12 ++ p10_9_24 ++ p10_9_36
theorem p10_all9_cover : p10_all9=branchOK b46 false 9 := by decide +kernel
theorem p10_all9_ok : (p10_all9).all (fun C=>!hasDisjoint 3 (badEdges b46 C))=true := by simp only [p10_all9,List.all_append,Bool.and_self,p10_9_0_ok,p10_9_12_ok,p10_9_24_ok,p10_9_36_ok]
theorem p10_no_bad {C : List Nat} (hC : C∈eligible b46) :
    hasDisjoint 3 (badEdges b46 C)=false := by
  obtain ⟨j,hj,h⟩ := branchCovers (near:=false) (B:=b46) (C:=C) hC
  have hjs : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
    simp at hj
    omega
  rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [←p10_all1_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all1_ok _ h)
  · rw [←p10_all2_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all2_ok _ h)
  · rw [←p10_all3_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all3_ok _ h)
  · rw [←p10_all4_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all4_ok _ h)
  · rw [←p10_all5_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all5_ok _ h)
  · rw [←p10_all6_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all6_ok _ h)
  · rw [←p10_all7_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all7_ok _ h)
  · rw [←p10_all8_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all8_ok _ h)
  · rw [←p10_all9_cover] at h
    exact Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp p10_all9_ok _ h)
#print axioms p10_no_bad

end B51Zero
