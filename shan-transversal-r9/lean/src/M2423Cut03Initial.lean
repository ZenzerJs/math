import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
def init03 : CutState :=
  let old := seed 5 2 ++ lit3
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init03_eval : turboEval 5 init03 = eval24 lit3 := rfl
#print axioms init03_eval
end ShanDenseSemantics.FanoMinus.M2423Cut03
