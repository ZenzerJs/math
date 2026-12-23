import B51Four456OrbitFourOne
import B51Four456OrbitFourPasch
import B51Four456OrbitFourPencil
import B51Four456OrbitFive
import B51Four456OrbitSix
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

def canonicalModels (t : Nat) : List (List Nat) :=
  if t=6 then [[19,28,37,42,70,73]]
  else if t=5 then [[13,22,42,49,67]]
  else [[7,25,97,385],[14,19,37,73],[7,25,42,52]]

theorem physical_456_literal_triple_models {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {t : Nat} (hCount : degreeCountOn (clear H Q) (clear H Q).vertices 3=t)
    (hts : t=4 ∨ t=5 ∨ t=6) :
    let K := clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧
      ∃ canon∈canonicalModels t, (physicalMaskList K V).Perm canon := by
  let K := clear H Q
  obtain ⟨U,hU,hw,hs⟩ := physical_456_mask_system hH ht hm hQ hQ4 hCount hts
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let W := U.map (load K)
  let L := physicalMaskList K U
  change MaskSystem t W L at hs
  change W∈canonicalWords t at hw
  have finish (canon : List Nat) (hc : canon∈canonicalModels t)
      (h : ∃ P : List Nat, P.Perm (List.range 10) ∧ (L.map (move P)).Perm canon) :
      ∃ V : List (List Nat), V.Perm K.edges ∧
        ∃ c∈canonicalModels t, (physicalMaskList K V).Perm c := by
    obtain ⟨P,hp,hc'⟩ := h
    obtain ⟨V,hV,hEq⟩ := rename_physical hK hU hmK hp hc'
    exact ⟨V,hV,canon,hc,hEq⟩
  rcases hts with rfl|rfl|rfl
  · simp [canonicalWords] at hw
    rcases hw with he|he|he
    · apply finish OrbitFourPencil.canon (by decide)
      rw [he] at hs
      exact OrbitFourPencil.physical_orbit hs
    · apply finish OrbitFourOne.canon (by decide)
      rw [he] at hs
      exact OrbitFourOne.physical_orbit hs
    · apply finish OrbitFourPasch.canon (by decide)
      rw [he] at hs
      exact OrbitFourPasch.physical_orbit hs
  · simp [canonicalWords] at hw
    apply finish OrbitFive.canon (by decide)
    rw [hw] at hs
    exact OrbitFive.physical_orbit hs
  · simp [canonicalWords] at hw
    apply finish OrbitSix.canon (by decide)
    rw [hw] at hs
    exact OrbitSix.physical_orbit hs

#print axioms physical_456_literal_triple_models
end ShanRankNineArithmetic.B51Geometry.FourSix
