import ShanDenseNoSevenResidue
import ShanDenseFanoMinusNoSixCore
namespace ShanDenseSemantics.FanoMinus
theorem no_six_residue {H : List Mask} {a b : Mask}
    (hm : H.length = 24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≠ 6 := by
  have hm24 : 24 ≤ H.length := by omega
  have hcap : RemainderBound 6 H := by
    intro c hc d hd hcd
    exact FanoGraph.residue_length_le_six htr hl hN hdeg hno hm24 hc hd hcd
  exact no_six_residue_if_le_six hm htr hl hN hno hdeg hcap ha hb hab

theorem residue_length_le_five {H : List Mask} {a b : Mask}
    (hm : H.length = 24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 5 := by
  have hm24 : 24 ≤ H.length := by omega
  have h₁ := FanoGraph.residue_length_le_six htr hl hN hdeg hno hm24 ha hb hab
  have h₂ := no_six_residue hm htr hl hN hno hdeg ha hb hab
  omega

#print axioms allSixOrbitRowsChecked
#print axioms no_six_residue
#print axioms residue_length_le_five
end ShanDenseSemantics.FanoMinus
