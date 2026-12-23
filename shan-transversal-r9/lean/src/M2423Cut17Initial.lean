import M2423LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2423Cut17
open ShanDenseSearch M2523 M2423Literal
deriving instance DecidableEq for CutState

def init17 : CutState :=
  let old := seed 5 2 ++ lit17
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init17_eval : turboEval 5 init17 = eval24 lit17 := rfl
#print axioms init17_eval
end ShanDenseSemantics.FanoMinus.M2423Cut17
