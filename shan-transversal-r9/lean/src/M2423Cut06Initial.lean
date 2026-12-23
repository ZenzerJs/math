import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut06
open ShanDenseSearch M2523 M2423Literal
def init06 : CutState :=
  let old := seed 5 2 ++ lit6
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init06_eval : turboEval 5 init06 = eval24 lit6 := rfl
#print axioms init06_eval
end ShanDenseSemantics.FanoMinus.M2423Cut06
