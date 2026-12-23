import B51ThreeCommon5444Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51ThreeLoose
open B51Zero ShanRankNineArithmetic.B51Geometry

def nh5543Near := nearMatchings.filter (fun L=>L.all looseAllowed && looseShortCover L)
def nh5543Covers (C D : List Nat) : Bool := (List.range 10).all (fun i=>C.any (hit i) || D.any (hit i))
def nh5543Partners (C : List Nat) : List (List Nat) :=
  nh5543Near.filter (fun D=>looseApart C D && nh5543Covers C D)
abbrev Nh5543Orbit := List Nat × List Nat × List Nat
def nh5543OrbitOK (C : List Nat) (R : List (List Nat)) (r : Nh5543Orbit) :=
  permOK r.2.2 && decide ((looseTriples.map (commonMoveTripleMask r.2.2)).Perm looseTriples) &&
  R.contains r.2.1 && sameSet (C.map (remask r.2.2)) C && sameSet (r.1.map (remask r.2.2)) r.2.1
theorem nh5543_normalize_rows {C D : List Nat} {R : List (List Nat)} {T : List Nh5543Orbit}
    (hT : T.map Prod.fst=nh5543Partners C) (hOK : T.all (nh5543OrbitOK C R)=true)
    (hD : D∈nh5543Partners C) :
    ∃ S P,S∈R ∧ permOK P=true ∧
      ((looseTriples.map (commonMoveTripleMask P)).Perm looseTriples) ∧
      sameSet (C.map (remask P)) C=true ∧ sameSet (D.map (remask P)) S=true := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,S,P⟩,hm,rfl⟩ := hD
  have h := List.all_eq_true.mp hOK _ hm
  simp only [nh5543OrbitOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨S,P,h.1.1.2,h.1.1.1.1,h.1.1.1.2,h.1.2,h.2⟩

abbrev Nh5543Witness := List Nat × List Nat × List (List Nat)
def nh5543WitnessOK (C D : List Nat) (Pool : List (List Nat×Nat)) (r : Nh5543Witness) : Bool :=
  r.2.1.all (fun p=>looseRainbowThree C r.1 [p] || looseRainbowThree D r.1 [p]) &&
  (let pack := linkBits (r.1++r.2.1)
   Pool.all (fun row=>(pack &&& row.2)!=0 || r.2.2.contains row.1)) &&
  r.2.2.all (fun B=>B51ThreeCommon.pinRainbow r.1 B C D)
abbrev Nh5543Partner := List Nat × List Nh5543Witness
def nh5543PartnerOK (C : List Nat) (r : Nh5543Partner) : Bool :=
  (r.2.map Prod.fst == loose5533Full C r.1) &&
  r.2.all (nh5543WitnessOK C r.1 (r.2.map (fun p=>(p.1,linkBits p.1))))

theorem nh5543_witness_sound {C D A B W : List Nat} {Q : List (List Nat)}
    {P : List (List Nat×Nat)}
    (hP : P=(loose5533Full C D).map (fun p=>(p,linkBits p))) (hB : B∈loose5533Full C D)
    (hW : nh5543WitnessOK C D P (A,W,Q)=true) (hAB : looseApart A B=true)
    (hCAB : looseRainbowThree C A B=false) (hDAB : looseRainbowThree D A B=false) :
    B51ThreeCommon.pinRainbow A B C D=true := by
  have h := hW
  simp only [nh5543WitnessOK,Bool.and_eq_true] at h
  have hm : (B,linkBits B)∈P := hP.symm ▸ List.mem_map.mpr ⟨B,hB,rfl⟩
  have hh := List.all_eq_true.mp h.1.2 _ hm
  rcases Bool.or_eq_true_iff.mp hh with hp|hq
  · obtain ⟨p,hp,hpb⟩ := packed_intersection hp
    rcases List.mem_append.mp hp with hpa|hpf
    · have h := List.all_eq_true.mp hAB p hpa
      exact False.elim ((by simpa using h : p∉B) hpb)
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h.1.1 p hpf) with hh|hh
      · exact Bool.noConfusion (hCAB.symm.trans (loose_rainbow_singleton_mono hpb hh))
      · exact Bool.noConfusion (hDAB.symm.trans (loose_rainbow_singleton_mono hpb hh))
  · exact List.all_eq_true.mp h.2 _ (List.contains_iff_mem.mp hq)

theorem nh5543_partner_sound {C D A B : List Nat} {R : List (List Nat)} {T : List Nh5543Partner}
    (hT : T.map Prod.fst=R) (hCert : T.all (nh5543PartnerOK C)=true)
    (hD : D∈R) (hA : A∈loose5533Full C D) (hB : B∈loose5533Full C D)
    (hAB : looseApart A B=true) (hCAB : looseRainbowThree C A B=false)
    (hDAB : looseRainbowThree D A B=false) : B51ThreeCommon.pinRainbow A B C D=true := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,W⟩,hR,rfl⟩ := hD
  have h := List.all_eq_true.mp hCert _ hR
  obtain ⟨hEq,hRows⟩ := Bool.and_eq_true_iff.mp h
  have hEq' : W.map Prod.fst=loose5533Full C D := beq_iff_eq.mp hEq
  rw [←hEq',List.mem_map] at hA
  obtain ⟨⟨A,F,Q⟩,hAW,rfl⟩ := hA
  have hW := List.all_eq_true.mp hRows _ hAW
  have hPool : (W.map (fun p=>(p.1,linkBits p.1)))=(loose5533Full C D).map (fun p=>(p,linkBits p)) := by
    rw [←hEq',List.map_map]
    rfl
  exact nh5543_witness_sound hPool hB hW hAB hCAB hDAB

end B51ThreeLoose
