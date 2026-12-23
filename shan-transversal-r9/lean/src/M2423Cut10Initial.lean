import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut10
open ShanDenseSearch M2523 M2423Literal
def init10 : CutState :=
  let old := seed 5 2 ++ lit10
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init10_eval : turboEval 5 init10 = eval24 lit10 := rfl
#print axioms init10_eval
end ShanDenseSemantics.FanoMinus.M2423Cut10
