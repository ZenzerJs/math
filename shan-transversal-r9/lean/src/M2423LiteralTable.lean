import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2423Literal
open ShanDenseSearch M2523
/-- Arithmetic 24-edge suffix evaluation on the same pinned literal table already used for m25. -/
def eval24 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (24-5-2-3)
end ShanDenseSemantics.FanoMinus.M2423Literal
