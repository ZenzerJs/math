import B51ThreeCommon5444Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def cn5543OutCover (C : List Nat) := [7,8,9].all (fun i=>C.any (hit i))
def cn5543AllowedEdges := pairs.filter commonAllowed

def cn5543Short : List (List Nat) := (cn5543AllowedEdges.flatMap fun p =>
  (cn5543AllowedEdges.filter (fun q=>decide (p≤q) && sep p q)).flatMap fun q =>
  ((cn5543AllowedEdges.filter (fun r=>decide (q≤r) && sep p r && sep q r)).map (fun r=>[p,q,r]))).filter cn5543OutCover

theorem cn5543_short_catalog_complete {E : List Nat}
    (hL : E.length=3) (hPairs : E⊆pairs) (hAllowed : E.all commonAllowed=true)
    (hSep : E.Pairwise (fun d e=>sep d e=true)) (hCover : cn5543OutCover E=true) :
    ∃ C∈cn5543Short, C.Perm E := by
  let C := E.mergeSort (fun p q=>decide (p≤q))
  have hp : C.Perm E := List.mergeSort_perm _ _
  have hSort : C.Pairwise (fun p q=>decide (p≤q)) :=
    List.pairwise_mergeSort (le:=fun p q : Nat=>decide (p≤q))
      (fun _ _ _ h h'=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp h) (decide_eq_true_eq.mp h')))
      (fun p q=>Bool.or_eq_true_iff.mpr ((Nat.le_total p q).imp decide_eq_true decide_eq_true)) E
  have hS : C.Pairwise (fun p q=>sep p q=true) := hp.symm.pairwise hSep (fun h=>by simpa [sep,Nat.and_comm] using h)
  have hOut : cn5543OutCover C=true := by
    refine List.all_eq_true.mpr (fun i hi=>?_)
    obtain ⟨p,hep,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCover i hi)
    exact List.any_eq_true.mpr ⟨p,hp.symm.subset hep,hh⟩
  have hE (e : Nat) (he : e∈C) : e∈cn5543AllowedEdges :=
    List.mem_filter.mpr ⟨hPairs (hp.subset he),List.all_eq_true.mp hAllowed e (hp.subset he)⟩
  obtain ⟨p,q,r,heq⟩ := list_of_length_three C (hp.length_eq.trans hL)
  refine ⟨C,List.mem_filter.mpr ⟨?_,hOut⟩,hp⟩
  have hpm := hE p (by simp [heq])
  have hqm := hE q (by simp [heq])
  have hrm := hE r (by simp [heq])
  rw [heq] at hSort hS ⊢
  have hpq := (List.pairwise_cons.mp hSort).1 q (by simp)
  have hqr := (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).1 r (by simp)
  have hsPQ := (List.pairwise_cons.mp hS).1 q (by simp)
  have hsPR := (List.pairwise_cons.mp hS).1 r (by simp)
  have hsQR := (List.pairwise_cons.mp (List.pairwise_cons.mp hS).2).1 r (by simp)
  exact List.mem_flatMap.mpr ⟨p,hpm,List.mem_flatMap.mpr
    ⟨q,List.mem_filter.mpr ⟨hqm,Bool.and_eq_true_iff.mpr ⟨hpq,hsPQ⟩⟩,
     List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hrm,Bool.and_eq_true_iff.mpr
       ⟨Bool.and_eq_true_iff.mpr ⟨hqr,hsPR⟩,hsQR⟩⟩,rfl⟩⟩⟩

def cn5543FirstReps : List (List Nat) := [[10,129,768],[10,132,768],[10,160,768],[129,258,516],[129,258,520],[130,260,520],[130,264,544]]
abbrev Cn5543FirstOrbit := List Nat × List Nat × List Nat
def cn5543FirstOK (r : Cn5543FirstOrbit) : Bool :=
  permOK r.2.2 && decide ((commonTriples.map (commonMoveTripleMask r.2.2)).Perm commonTriples) &&
  cn5543FirstReps.contains r.2.1 && sameSet (r.1.map (remask r.2.2)) r.2.1
theorem cn5543_first_normalize_rows {T : List Cn5543FirstOrbit} {A : List Nat}
    (hT : T.map Prod.fst=cn5543Short) (hOK : T.all cn5543FirstOK=true) (hA : A∈cn5543Short) :
    ∃ R P,R∈cn5543FirstReps ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (A.map (remask P)) R=true := by
  rw [←hT,List.mem_map] at hA
  obtain ⟨⟨A,R,P⟩,hm,rfl⟩ := hA
  have h := List.all_eq_true.mp hOK _ hm
  simp only [cn5543FirstOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨R,P,h.1.2,h.1.1.1,h.1.1.2,h.2⟩

def cn5543Near := nearMatchings.filter (fun L=>L.all commonAllowed && cn5543OutCover L)
def cn5543Covers (C D : List Nat) : Bool := (List.range 10).all (fun i=>C.any (hit i) || D.any (hit i))
def cn5543Partners (C : List Nat) : List (List Nat) :=
  cn5543Near.filter (fun D=>looseApart C D && cn5543Covers C D)
abbrev Cn5543Orbit := List Nat × List Nat × List Nat
def cn5543OrbitOK (C : List Nat) (R : List (List Nat)) (r : Cn5543Orbit) :=
  permOK r.2.2 && decide ((commonTriples.map (commonMoveTripleMask r.2.2)).Perm commonTriples) &&
  R.contains r.2.1 && sameSet (C.map (remask r.2.2)) C && sameSet (r.1.map (remask r.2.2)) r.2.1
theorem cn5543_normalize_rows {C D : List Nat} {R : List (List Nat)} {T : List Cn5543Orbit}
    (hT : T.map Prod.fst=cn5543Partners C) (hOK : T.all (cn5543OrbitOK C R)=true)
    (hD : D∈cn5543Partners C) :
    ∃ S P,S∈R ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (C.map (remask P)) C=true ∧ sameSet (D.map (remask P)) S=true := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,S,P⟩,hm,rfl⟩ := hD
  have h := List.all_eq_true.mp hOK _ hm
  simp only [cn5543OrbitOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨S,P,h.1.1.2,h.1.1.1.1,h.1.1.1.2,h.1.2,h.2⟩

abbrev Cn5543Witness := List Nat × List Nat × List (List Nat)
def cn5543WitnessOK (C D : List Nat) (Pool : List (List Nat×Nat)) (r : Cn5543Witness) : Bool :=
  r.2.1.all (fun p=>commonRainbowThree C r.1 [p] || commonRainbowThree D r.1 [p]) &&
  (let pack := linkBits (r.1++r.2.1)
   Pool.all (fun row=>(pack &&& row.2)!=0 || r.2.2.contains row.1)) &&
  r.2.2.all (fun B=>B51ThreeCommon.pinRainbow r.1 B C D)
abbrev Cn5543Partner := List Nat × List Cn5543Witness
def cn5543PartnerOK (C : List Nat) (r : Cn5543Partner) : Bool :=
  (r.2.map Prod.fst == common5533Full C r.1) &&
  r.2.all (cn5543WitnessOK C r.1 (r.2.map (fun p=>(p.1,linkBits p.1))))

theorem cn5543_witness_sound {C D A B W : List Nat} {Q : List (List Nat)}
    {P : List (List Nat×Nat)}
    (hP : P=(common5533Full C D).map (fun p=>(p,linkBits p))) (hB : B∈common5533Full C D)
    (hW : cn5543WitnessOK C D P (A,W,Q)=true) (hAB : looseApart A B=true)
    (hCAB : commonRainbowThree C A B=false) (hDAB : commonRainbowThree D A B=false) :
    B51ThreeCommon.pinRainbow A B C D=true := by
  have h := hW
  simp only [cn5543WitnessOK,Bool.and_eq_true] at h
  have hm : (B,linkBits B)∈P := hP.symm ▸ List.mem_map.mpr ⟨B,hB,rfl⟩
  have hh := List.all_eq_true.mp h.1.2 _ hm
  rcases Bool.or_eq_true_iff.mp hh with hp|hq
  · obtain ⟨p,hp,hpb⟩ := packed_intersection hp
    rcases List.mem_append.mp hp with hpa|hpf
    · have h := List.all_eq_true.mp hAB p hpa
      exact False.elim ((by simpa using h : p∉B) hpb)
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h.1.1 p hpf) with hh|hh
      · exact Bool.noConfusion (hCAB.symm.trans (common_rainbow_singleton_mono hpb hh))
      · exact Bool.noConfusion (hDAB.symm.trans (common_rainbow_singleton_mono hpb hh))
  · exact List.all_eq_true.mp h.2 _ (List.contains_iff_mem.mp hq)

theorem cn5543_partner_sound {C D A B : List Nat} {R : List (List Nat)} {T : List Cn5543Partner}
    (hT : T.map Prod.fst=R) (hCert : T.all (cn5543PartnerOK C)=true)
    (hD : D∈R) (hA : A∈common5533Full C D) (hB : B∈common5533Full C D)
    (hAB : looseApart A B=true) (hCAB : commonRainbowThree C A B=false)
    (hDAB : commonRainbowThree D A B=false) : B51ThreeCommon.pinRainbow A B C D=true := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,W⟩,hR,rfl⟩ := hD
  have h := List.all_eq_true.mp hCert _ hR
  obtain ⟨hEq,hRows⟩ := Bool.and_eq_true_iff.mp h
  have hEq' : W.map Prod.fst=common5533Full C D := beq_iff_eq.mp hEq
  rw [←hEq',List.mem_map] at hA
  obtain ⟨⟨A,F,Q⟩,hAW,rfl⟩ := hA
  have hW := List.all_eq_true.mp hRows _ hAW
  have hPool : (W.map (fun p=>(p.1,linkBits p.1)))=(common5533Full C D).map (fun p=>(p,linkBits p)) := by
    rw [←hEq',List.map_map]
    rfl
  exact cn5543_witness_sound hPool hB hW hAB hCAB hDAB

end B51ThreeCommon
