import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
def init04 : CutState :=
  let old := seed 5 2 ++ lit4
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init04_eval : turboEval 5 init04 = eval24 lit4 := rfl
#print axioms init04_eval
end ShanDenseSemantics.FanoMinus.M2423Cut04
