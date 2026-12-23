import B51ThreeCommon5543Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def matchHoleCode (L : List Nat) : Nat := linkBits ((List.range 10).filter (fun i=> !(L.any (hit i))))
def c5443S : List Nat := [129,288,576]
def c5443Near (m : Nat) := cn5543Near.filter (fun L=>matchHoleCode L==m)
def c5443Short (m : Nat) := cn5543Short.filter (fun L=>matchHoleCode L==m)
def c5443Move (P : List Nat) (M : List Nat) := M.map (commonMoveTripleMask P)
def c5443Canon : List Nat := [30,33,65]
def c5443Hue : List (List Nat × List Nat) := [([30,33,65],[0,1,2,3,4,5,6,7,8,9]),([30,65,33],[0,1,2,3,4,6,5,7,8,9]),([102,9,17],[0,1,2,5,6,3,4,7,8,9]),([102,17,9],[0,1,2,6,5,3,4,7,8,9]),([120,3,5],[0,5,6,1,2,3,4,7,8,9]),([120,5,3],[0,6,5,1,2,3,4,7,8,9])]
def c5443HueOK (r : List Nat × List Nat) : Bool :=
  permOK r.2 && decide ((c5443Move r.2 commonTriples).Perm commonTriples) &&
  (c5443Move r.2 r.1==c5443Canon)
theorem c5443Hue_ok : c5443Hue.all c5443HueOK=true := by decide +kernel
theorem c5443Hue_normalize {M : List Nat} (hM : M∈c5443Hue.map Prod.fst) :
    ∃ P,permOK P=true ∧ (c5443Move P commonTriples).Perm commonTriples ∧ c5443Move P M=c5443Canon := by
  obtain ⟨⟨M,P⟩,hm,rfl⟩ := List.mem_map.mp hM
  have h := List.all_eq_true.mp c5443Hue_ok _ hm
  simp only [c5443HueOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨P,h.1.1,h.1.2,h.2⟩

def c5443P0 (P : List Nat) : Bool :=
  permOK P && decide ((c5443Move P commonTriples).Perm commonTriples) &&
  (c5443Move P c5443Canon==c5443Canon)
def c5443SRows : List (List Nat × List Nat) := [([129,288,576],[0,1,2,3,4,5,6,7,8,9]),([129,320,544],[0,1,2,3,4,5,6,7,9,8]),([160,257,576],[0,1,2,3,4,5,6,8,7,9]),([160,320,513],[0,1,2,3,4,5,6,8,9,7]),([192,257,544],[0,1,2,3,4,5,6,9,7,8]),([192,288,513],[0,1,2,3,4,5,6,9,8,7])]
def c5443SRowOK (r : List Nat × List Nat) :=
  c5443P0 r.2 && sameSet (r.1.map (remask r.2)) c5443S
theorem c5443SRows_eq : c5443SRows.map Prod.fst=c5443Short 30 := by decide +kernel
theorem c5443SRows_ok : c5443SRows.all c5443SRowOK=true := by decide +kernel
theorem c5443_short_normalize {S : List Nat} (hS : S∈c5443Short 30) :
    ∃ P,permOK P=true ∧ (c5443Move P commonTriples).Perm commonTriples ∧
      c5443Move P c5443Canon=c5443Canon ∧ sameSet (S.map (remask P)) c5443S=true := by
  rw [←c5443SRows_eq,List.mem_map] at hS
  obtain ⟨⟨S,P⟩,hm,rfl⟩ := hS
  have h := List.all_eq_true.mp c5443SRows_ok _ hm
  simp only [c5443SRowOK,c5443P0,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨P,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def c5443N1 := (c5443Near 33).filter (looseApart c5443S)
def c5443N1Rep : List (List Nat) := [[10,20,192,768],[10,20,320,640],[10,68,144,768],[10,68,272,640],[10,68,528,384],[10,132,528,320],[10,260,528,192],[66,132,264,528],[66,260,136,528],[66,516,136,272]]
abbrev C5443NRow := List Nat × List Nat × List Nat
def c5443NRowOK (r : C5443NRow) :=
  c5443P0 r.2.2 && sameSet (c5443S.map (remask r.2.2)) c5443S &&
  c5443N1Rep.contains r.2.1 && sameSet (r.1.map (remask r.2.2)) r.2.1
def c5443NRows : List C5443NRow := [([10,20,192,768],[10,20,192,768],[0,1,2,3,4,5,6,7,8,9]),([10,20,320,640],[10,20,320,640],[0,1,2,3,4,5,6,7,8,9]),([10,68,144,768],[10,68,144,768],[0,1,2,3,4,5,6,7,8,9]),([10,68,272,640],[10,68,272,640],[0,1,2,3,4,5,6,7,8,9]),([10,68,528,384],[10,68,528,384],[0,1,2,3,4,5,6,7,8,9]),([10,132,80,768],[10,68,144,768],[0,3,4,1,2,5,6,7,8,9]),([10,132,528,320],[10,132,528,320],[0,1,2,3,4,5,6,7,8,9]),([10,260,80,640],[10,68,272,640],[0,3,4,1,2,5,6,7,8,9]),([10,260,528,192],[10,260,528,192],[0,1,2,3,4,5,6,7,8,9]),([10,516,80,384],[10,68,528,384],[0,3,4,1,2,5,6,7,8,9]),([10,516,144,320],[10,132,528,320],[0,3,4,1,2,5,6,7,8,9]),([10,516,272,192],[10,260,528,192],[0,3,4,1,2,5,6,7,8,9]),([18,12,192,768],[10,20,192,768],[0,2,1,3,4,5,6,7,8,9]),([18,12,320,640],[10,20,320,640],[0,2,1,3,4,5,6,7,8,9]),([18,68,136,768],[10,68,144,768],[0,1,2,4,3,5,6,7,8,9]),([18,68,264,640],[10,68,272,640],[0,1,2,4,3,5,6,7,8,9]),([18,68,520,384],[10,68,528,384],[0,1,2,4,3,5,6,7,8,9]),([18,132,72,768],[10,68,144,768],[0,3,4,2,1,5,6,7,8,9]),([18,132,520,320],[10,132,528,320],[0,1,2,4,3,5,6,7,8,9]),([18,260,72,640],[10,68,272,640],[0,3,4,2,1,5,6,7,8,9]),([18,260,520,192],[10,260,528,192],[0,1,2,4,3,5,6,7,8,9]),([18,516,72,384],[10,68,528,384],[0,3,4,2,1,5,6,7,8,9]),([18,516,136,320],[10,132,528,320],[0,3,4,2,1,5,6,7,8,9]),([18,516,264,192],[10,260,528,192],[0,3,4,2,1,5,6,7,8,9]),([66,12,144,768],[10,68,144,768],[0,2,1,3,4,5,6,7,8,9]),([66,12,272,640],[10,68,272,640],[0,2,1,3,4,5,6,7,8,9]),([66,12,528,384],[10,68,528,384],[0,2,1,3,4,5,6,7,8,9]),([66,20,136,768],[10,68,144,768],[0,2,1,4,3,5,6,7,8,9]),([66,20,264,640],[10,68,272,640],[0,2,1,4,3,5,6,7,8,9]),([66,20,520,384],[10,68,528,384],[0,2,1,4,3,5,6,7,8,9]),([66,132,264,528],[66,132,264,528],[0,1,2,3,4,5,6,7,8,9]),([66,132,520,272],[66,132,264,528],[0,1,2,4,3,5,6,7,8,9]),([66,260,136,528],[66,260,136,528],[0,1,2,3,4,5,6,7,8,9]),([66,260,520,144],[66,260,136,528],[0,1,2,4,3,5,6,7,8,9]),([66,516,136,272],[66,516,136,272],[0,1,2,3,4,5,6,7,8,9]),([66,516,264,144],[66,516,136,272],[0,1,2,4,3,5,6,7,8,9]),([130,12,80,768],[10,68,144,768],[0,4,3,1,2,5,6,7,8,9]),([130,12,528,320],[10,132,528,320],[0,2,1,3,4,5,6,7,8,9]),([130,20,72,768],[10,68,144,768],[0,4,3,2,1,5,6,7,8,9]),([130,20,520,320],[10,132,528,320],[0,2,1,4,3,5,6,7,8,9]),([130,68,264,528],[66,132,264,528],[0,2,1,3,4,5,6,7,8,9]),([130,68,520,272],[66,132,264,528],[0,2,1,4,3,5,6,7,8,9]),([130,260,72,528],[66,516,136,272],[0,3,4,1,2,5,6,7,8,9]),([130,260,520,80],[66,516,136,272],[0,3,4,2,1,5,6,7,8,9]),([130,516,72,272],[66,260,136,528],[0,3,4,1,2,5,6,7,8,9]),([130,516,264,80],[66,260,136,528],[0,3,4,2,1,5,6,7,8,9]),([258,12,80,640],[10,68,272,640],[0,4,3,1,2,5,6,7,8,9]),([258,12,528,192],[10,260,528,192],[0,2,1,3,4,5,6,7,8,9]),([258,20,72,640],[10,68,272,640],[0,4,3,2,1,5,6,7,8,9]),([258,20,520,192],[10,260,528,192],[0,2,1,4,3,5,6,7,8,9]),([258,68,136,528],[66,260,136,528],[0,2,1,3,4,5,6,7,8,9]),([258,68,520,144],[66,260,136,528],[0,2,1,4,3,5,6,7,8,9]),([258,132,72,528],[66,516,136,272],[0,4,3,1,2,5,6,7,8,9]),([258,132,520,80],[66,516,136,272],[0,4,3,2,1,5,6,7,8,9]),([258,516,72,144],[66,132,264,528],[0,3,4,1,2,5,6,7,8,9]),([258,516,136,80],[66,132,264,528],[0,3,4,2,1,5,6,7,8,9]),([514,12,80,384],[10,68,528,384],[0,4,3,1,2,5,6,7,8,9]),([514,12,144,320],[10,132,528,320],[0,4,3,1,2,5,6,7,8,9]),([514,12,272,192],[10,260,528,192],[0,4,3,1,2,5,6,7,8,9]),([514,20,72,384],[10,68,528,384],[0,4,3,2,1,5,6,7,8,9]),([514,20,136,320],[10,132,528,320],[0,4,3,2,1,5,6,7,8,9]),([514,20,264,192],[10,260,528,192],[0,4,3,2,1,5,6,7,8,9]),([514,68,136,272],[66,516,136,272],[0,2,1,3,4,5,6,7,8,9]),([514,68,264,144],[66,516,136,272],[0,2,1,4,3,5,6,7,8,9]),([514,132,72,272],[66,260,136,528],[0,4,3,1,2,5,6,7,8,9]),([514,132,264,80],[66,260,136,528],[0,4,3,2,1,5,6,7,8,9]),([514,260,72,144],[66,132,264,528],[0,4,3,1,2,5,6,7,8,9]),([514,260,136,80],[66,132,264,528],[0,4,3,2,1,5,6,7,8,9])]
theorem c5443NRows_eq : c5443NRows.map Prod.fst=c5443N1 := by decide +kernel
theorem c5443NRows_ok : c5443NRows.all c5443NRowOK=true := by decide +kernel
theorem c5443_near_normalize {N : List Nat} (hN : N∈c5443N1) :
    ∃ R P,R∈c5443N1Rep ∧ permOK P=true ∧ (c5443Move P commonTriples).Perm commonTriples ∧
      c5443Move P c5443Canon=c5443Canon ∧ sameSet (c5443S.map (remask P)) c5443S=true ∧
      sameSet (N.map (remask P)) R=true := by
  rw [←c5443NRows_eq,List.mem_map] at hN
  obtain ⟨⟨N,R,P⟩,hm,rfl⟩ := hN
  have h := List.all_eq_true.mp c5443NRows_ok _ hm
  simp only [c5443NRowOK,c5443P0,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at h
  exact ⟨R,P,h.1.2,h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.2⟩

def c5443N2 (N : List Nat) := (c5443Near 65).filter
  (fun M=>looseApart c5443S M && looseApart N M && !commonRainbowThree c5443S N M)
def c5443Check (N : List Nat) := (common5533Full c5443S N).all (fun A=>(c5443N2 N).all (fun M=>
  !looseApart A M || commonRainbowThree c5443S M A || commonRainbowThree N M A))
theorem c5443R_0 : c5443Check [10,20,192,768]=true := by decide +kernel
theorem c5443R_1 : c5443Check [10,20,320,640]=true := by decide +kernel
theorem c5443R_2 : c5443Check [10,68,144,768]=true := by decide +kernel
theorem c5443R_3 : c5443Check [10,68,272,640]=true := by decide +kernel
theorem c5443R_4 : c5443Check [10,68,528,384]=true := by decide +kernel
theorem c5443R_5 : c5443Check [10,132,528,320]=true := by decide +kernel
theorem c5443R_6 : c5443Check [10,260,528,192]=true := by decide +kernel
theorem c5443R_7 : c5443Check [66,132,264,528]=true := by decide +kernel
theorem c5443R_8 : c5443Check [66,260,136,528]=true := by decide +kernel
theorem c5443R_9 : c5443Check [66,516,136,272]=true := by decide +kernel
theorem c5443Checked : c5443N1Rep.all c5443Check=true := by
  simp only [c5443N1Rep,List.all_cons,List.all_nil,c5443R_0,c5443R_1,c5443R_2,c5443R_3,c5443R_4,c5443R_5,c5443R_6,c5443R_7,c5443R_8,c5443R_9,Bool.and_self]
theorem c5443Numeric {N M A : List Nat}
    (hN : N∈c5443N1Rep) (hM : M∈c5443N2 N) (hA : A∈common5533Full c5443S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree c5443S M A=false)
    (hNMA : commonRainbowThree N M A=false) : False := by
  have hc := List.all_eq_true.mp c5443Checked _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simp [hAM,hSMA,hNMA] at ht

#print axioms c5443Hue_normalize
#print axioms c5443_short_normalize
#print axioms c5443_near_normalize
#print axioms c5443Numeric
end B51ThreeCommon
