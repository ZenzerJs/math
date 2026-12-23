import B51ThreeLoose5552Numeric
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace B51ThreeLoose
open B51Zero

def looseNearRequired : List Nat := [2,4,5,6,7,8,9]
def looseNear : List (List Nat) := nearMatchings.filter (fun C=>C.all looseAllowed &&
  looseNearRequired.all (fun i=>C.any (hit i)))
def looseNearCandidates (D : List Nat) : List (List Nat) := looseNear.filter (looseApart D)
def highCandidates (D : List Nat) := (looseCandidates D).filter looseColor
def lowCandidates (D : List Nat) := (looseCandidates D).filter (fun B=>!looseColor B)
abbrev NearPairRow := List Nat × List Nat
abbrev NearAnchorRow := List Nat × List Nat × List NearPairRow

def nearPairOK (N D A : List Nat) (r : NearPairRow) : Bool :=
  r.2.all (fun c=>looseRainbowThree D A [c] || looseRainbowThree D r.1 [c] ||
    looseRainbowThree A r.1 [c]) &&
  N.all (fun C=> (linkBits ((A++r.1)++r.2) &&& C)!=0)

def nearAnchorAdjOK (D : List Nat) (L : List (List Nat)) (r : NearAnchorRow) : Bool :=
  r.2.1.all (fun p=>looseRainbowThree D r.1 [p]) &&
    L.all (fun B=>((linkBits (r.1++r.2.1) &&& linkBits B)!=0) || r.2.2.any (fun p=>p.1==B))

def nearAnchorOK (N D : List Nat) (L : List (List Nat)) (r : NearAnchorRow) : Bool :=
  nearAnchorAdjOK D L r && r.2.2.all (nearPairOK N D r.1)

theorem nearPair_sound {N D A B W C : List Nat}
    (hN : N=(looseNearCandidates D).map linkBits)
    (hC : C∈looseNearCandidates D)
    (hPair : nearPairOK N D A (B,W)=true)
    (hAC : ArrowCompatible D A C) (hBC : ArrowCompatible D B C)
    (hABC : looseRainbowThree A B C=false) : False := by
  obtain ⟨hWitness,hPacked⟩ := Bool.and_eq_true_iff.mp hPair
  have hs : linkBits C∈N := hN.symm ▸ List.mem_map.mpr ⟨C,hC,rfl⟩
  have hPack := List.all_eq_true.mp hPacked _ hs
  obtain ⟨p,hp,hpc⟩ := packed_intersection hPack
  rcases List.mem_append.mp hp with hp|hp
  · rcases List.mem_append.mp hp with ha|hb
    · have hh := List.all_eq_true.mp hAC.1 p ha
      exact (by simpa using hh : p∉C) hpc
    · have hh := List.all_eq_true.mp hBC.1 p hb
      exact (by simpa using hh : p∉C) hpc
  · have hh := List.all_eq_true.mp hWitness p hp
    rcases Bool.or_eq_true_iff.mp hh with hh|hh
    · rcases Bool.or_eq_true_iff.mp hh with hh|hh
      · simpa only [hAC.2,Bool.false_eq_true] using loose_rainbow_singleton_mono hpc hh
      · simpa only [hBC.2,Bool.false_eq_true] using loose_rainbow_singleton_mono hpc hh
    · simpa only [hABC,Bool.false_eq_true] using loose_rainbow_singleton_mono hpc hh

theorem nearAnchorRows_sound {N D A B C W : List Nat} {L : List (List Nat)} {P : List NearPairRow}
    (hN : N=(looseNearCandidates D).map linkBits)
    (hL : L=lowCandidates D) (hB : B∈lowCandidates D)
    (hC : C∈looseNearCandidates D) (hRows : nearAnchorOK N D L (A,W,P)=true)
    (hAB : ArrowCompatible D A B) (hAC : ArrowCompatible D A C) (hBC : ArrowCompatible D B C)
    (hABC : looseRainbowThree A B C=false) : False := by
  obtain ⟨hAdj,hCheck⟩ := Bool.and_eq_true_iff.mp hRows
  obtain ⟨hW,hAll⟩ := Bool.and_eq_true_iff.mp hAdj
  have hB' : B∈L := hL.symm ▸ hB
  have cert := List.all_eq_true.mp hAll B hB'
  rcases Bool.or_eq_true_iff.mp cert with hpack|hmatch
  · obtain ⟨p,hp,hpb⟩ := packed_intersection hpack
    rcases List.mem_append.mp hp with ha|hw
    · have hh := List.all_eq_true.mp hAB.1 p ha
      exact (by simpa using hh : p∉B) hpb
    · exact Bool.noConfusion (hAB.2.symm.trans
        (loose_rainbow_singleton_mono hpb (List.all_eq_true.mp hW p hw)))
  · obtain ⟨⟨B',W'⟩,hP,he⟩ := List.any_eq_true.mp hmatch
    have hBB : B'=B := beq_iff_eq.mp he
    subst B'
    exact nearPair_sound hN hC (List.all_eq_true.mp hCheck _ hP) hAC hBC hABC
end B51ThreeLoose
