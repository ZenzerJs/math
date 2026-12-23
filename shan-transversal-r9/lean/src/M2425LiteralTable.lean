import M2525LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2425Literal
open ShanDenseSearch M2525Literal
/-- Arithmetic 24-edge suffix evaluation on the same pinned literal table used for m25. -/
def eval24 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (24-5-2-5)
end ShanDenseSemantics.FanoMinus.M2425Literal
