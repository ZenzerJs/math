import DenseFiveActualBridge
import ShanDenseFanoMinusNoSix
namespace ShanDenseSemantics.FanoMinus

theorem residue_length_le_four_of_five_rows {H : List Mask} {a b : Mask}
    (rows : TurboFiveRowsChecked) (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬ HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 := by
  have hcap : RemainderBound 5 H := by
    intro c hc d hd hcd
    exact residue_length_le_five hm htr hl hN hno hdeg hc hd hcd
  have hlt := Nat.lt_of_le_of_ne (hcap a ha b hb hab)
    (no_five_if_turborows rows hm htr hl hN hno hcap hdeg ha hb hab)
  omega

#print axioms residue_length_le_four_of_five_rows
end ShanDenseSemantics.FanoMinus
