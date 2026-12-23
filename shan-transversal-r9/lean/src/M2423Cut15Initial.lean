import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut15
open ShanDenseSearch M2523 M2423Literal
def init15 : CutState :=
  let old := seed 5 2 ++ lit15
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init15_eval : turboEval 5 init15 = eval24 lit15 := rfl
#print axioms init15_eval
end ShanDenseSemantics.FanoMinus.M2423Cut15
