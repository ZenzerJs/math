import M2423Cut17Initial
namespace ShanDenseSemantics.FanoMinus.M2423Cut02
open ShanDenseSearch M2523 M2423Literal
def init02 : CutState :=
  let old := seed 5 2 ++ lit2
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-3)

theorem init02_eval : turboEval 5 init02 = eval24 lit2 := rfl
#print axioms init02_eval
end ShanDenseSemantics.FanoMinus.M2423Cut02
