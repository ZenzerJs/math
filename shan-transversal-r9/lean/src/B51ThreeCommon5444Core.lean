import B51ThreeCommon5533Physical
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def pinFull := commonFull []
def pinNear := nearMatchings.filter (fun L=>L.all commonAllowed && commonShortCover L)
def leafMiss (L : List Nat) : Nat := linkBits ([1,2,3,4,5,6].filter (fun i=> !(L.any (hit i))))
def pinPackedNear := pinNear.map (fun L=>(linkBits L,leafMiss L))
def pinFirstReps : List (List Nat) := [[129,10,20,288,576],[129,10,36,80,768],[129,10,36,272,576]]
def pinSecondPool (A : List Nat) := pinNear.filter (looseApart A)
abbrev PinOrbit := List Nat × List Nat × List Nat
def pinFirstIsoOK (r : PinOrbit) : Bool :=
  permOK r.2.2 && decide ((commonTriples.map (commonMoveTripleMask r.2.2)).Perm commonTriples) &&
  pinFirstReps.contains r.2.1 && sameSet (r.1.map (remask r.2.2)) r.2.1
def pinSecondIsoOK (A : List Nat) (R : List (List Nat)) (r : PinOrbit) : Bool :=
  permOK r.2.2 && decide ((commonTriples.map (commonMoveTripleMask r.2.2)).Perm commonTriples) &&
  R.contains r.2.1 && sameSet (A.map (remask r.2.2)) A && sameSet (r.1.map (remask r.2.2)) r.2.1
theorem pinFirstIso_sound {T : List PinOrbit} {A : List Nat}
    (hT : T.map Prod.fst=pinFull) (hOK : T.all pinFirstIsoOK=true) (hA : A∈pinFull) :
    ∃ R P,R∈pinFirstReps ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (A.map (remask P)) R=true := by
  rw [←hT,List.mem_map] at hA
  obtain ⟨⟨A,R,P⟩,hm,rfl⟩ := hA
  have h := List.all_eq_true.mp hOK _ hm
  simp only [pinFirstIsoOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨R,P,h.1.2,h.1.1.1,h.1.1.2,h.2⟩

theorem pinSecondIso_sound {A B : List Nat} {R : List (List Nat)} {T : List PinOrbit}
    (hT : T.map Prod.fst=pinSecondPool A) (hOK : T.all (pinSecondIsoOK A R)=true)
    (hB : B∈pinSecondPool A) :
    ∃ S P,S∈R ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (A.map (remask P)) A=true ∧ sameSet (B.map (remask P)) S=true := by
  rw [←hT,List.mem_map] at hB
  obtain ⟨⟨B,S,P⟩,hm,rfl⟩ := hB
  have h := List.all_eq_true.mp hOK _ hm
  simp only [pinSecondIsoOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨S,P,h.1.1.2,h.1.1.1.1,h.1.1.1.2,h.1.2,h.2⟩

def pinRainbow (A B C D : List Nat) : Bool := D.any (fun w=>triple A B C w)
def pinTerminal (A B C D : List Nat) : Bool :=
  commonRainbowThree A C D || commonRainbowThree B C D || pinRainbow A B C D
def pinCheckTwo (A B C D : List Nat) : Bool :=
  !looseApart C D || !outsideLeafCover C D || pinTerminal A B C D
abbrev PinNearRow := List Nat × List Nat × List (List Nat)
def pinRowOK (P : List (Nat×Nat)) (A : List Nat) (r : PinNearRow) : Bool :=
  r.2.1.all (fun d=>commonRainbowThree A r.1 [d]) &&
  (let L := linkBits (A++r.1++r.2.1); let LM := leafMiss r.1; let U := r.2.2.map linkBits
   P.all (fun p=>((p.1 &&& L)!=0) || ((p.2 &&& LM)!=0) || U.contains p.1)) &&
  r.2.2.all (fun C=>r.2.2.all (pinCheckTwo A r.1 C))

theorem leafMiss_disjoint {A B : List Nat} (h : outsideLeafCover A B=true) :
    ((leafMiss A &&& leafMiss B)!=0)=false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  obtain ⟨i,hiA,hiB⟩ := packed_intersection hp
  obtain ⟨hI,hA⟩ := List.mem_filter.mp hiA
  have hB := (List.mem_filter.mp hiB).2
  have hh := List.all_eq_true.mp h i hI
  rcases Bool.or_eq_true_iff.mp hh with ha|hb
  · rw [ha] at hA; contradiction
  · rw [hb] at hB; contradiction

theorem pin_bits_same {C D : List Nat} (h : linkBits C=linkBits D) : sameSet C D=true := by
  apply sameSet_iff.mpr
  intro p
  exact (linkBits_mem C p).symm.trans ((by rw [h] :
    (linkBits C).testBit p=true ↔ (linkBits D).testBit p=true).trans (linkBits_mem D p))

theorem pin_apart_same {C C' D D' : List Nat} (hC : sameSet C C'=true) (hD : sameSet D D'=true)
    (h : looseApart C D=true) : looseApart C' D'=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hc := (sameSet_iff.mp hC p).mpr hp
  have hd := List.all_eq_true.mp h _ hc
  have hn : p∉D := by simpa using hd
  have hn' : p∉D' := fun hx=>hn ((sameSet_iff.mp hD p).mpr hx)
  simpa using hn'

theorem pin_cover_same {C C' D D' : List Nat} (hC : sameSet C C'=true) (hD : sameSet D D'=true)
    (h : outsideLeafCover C D=true) : outsideLeafCover C' D'=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h0 := List.all_eq_true.mp h _ hi
  have hh {A B : List Nat} (hs : sameSet A B=true) (h : A.any (hit i)=true) :
      B.any (hit i)=true := by
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨p,(sameSet_iff.mp hs p).mp hp,h⟩
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h0).imp (hh hC) (hh hD))

theorem pinRow_sound {P : List (Nat×Nat)} {A B C D W : List Nat} {E : List (List Nat)}
    (ph : P=pinPackedNear) (hh : pinRowOK P A (B,W,E)=true) (hC : C∈pinNear) (hD : D∈pinNear)
    (hAC : looseApart A C=true) (hAD : looseApart A D=true)
    (hBC : looseApart B C=true) (hBD : looseApart B D=true) (hCD : looseApart C D=true)
    (hBCcov : outsideLeafCover B C=true) (hBDcov : outsideLeafCover B D=true)
    (hCDcov : outsideLeafCover C D=true)
    (hABC : commonRainbowThree A B C=false) (hABD : commonRainbowThree A B D=false) :
    ∃ C' D', sameSet C C'=true ∧ sameSet D D'=true ∧ pinTerminal A B C' D'=true := by
  have h := hh
  simp only [pinRowOK,Bool.and_eq_true] at h
  have retain {L : List Nat} (hL : L∈pinNear)
      (hAL : looseApart A L=true) (hBL : looseApart B L=true)
      (hBLcov : outsideLeafCover B L=true) (hABL : commonRainbowThree A B L=false) :
      ∃ L'∈E,sameSet L L'=true := by
    have pb : (linkBits L,leafMiss L)∈P := ph.symm ▸ List.mem_map.mpr ⟨L,hL,rfl⟩
    have hb := List.all_eq_true.mp h.1.2 _ pb
    have hZ : ((linkBits L &&& linkBits (A++B++W))!=0)=false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      obtain ⟨p,hl,hp⟩ := packed_intersection hz
      rcases List.mem_append.mp hp with hAB|hw
      · rcases List.mem_append.mp hAB with ha|hb
        · have hp := List.all_eq_true.mp hAL _ ha
          exact (by simpa using hp : p∉L) hl
        · have hp := List.all_eq_true.mp hBL _ hb
          exact (by simpa using hp : p∉L) hl
      · exact Bool.noConfusion (hABL.symm.trans
          (common_rainbow_singleton_mono hl (List.all_eq_true.mp h.1.1 _ hw)))
    have hM := leafMiss_disjoint hBLcov
    rw [Nat.and_comm] at hM
    simp only [hZ,hM,Bool.false_or] at hb
    obtain ⟨L',hm,hl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hb)
    exact ⟨L',hm,pin_bits_same hl.symm⟩
  obtain ⟨C',hc,hc'⟩ := retain hC hAC hBC hBCcov hABC
  obtain ⟨D',hd,hd'⟩ := retain hD hAD hBD hBDcov hABD
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ hc) _ hd
  exact ⟨C',D',hc',hd',by simpa [pinCheckTwo,pin_apart_same hc' hd' hCD,pin_cover_same hc' hd' hCDcov] using ht⟩

end B51ThreeCommon
