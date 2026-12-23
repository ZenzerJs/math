import ShanDensePrefixActiveCover
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
def reps : List (List Mask) := [[769, 3073], [769, 3074], [769, 3080], [769, 3136], [832, 3136], [2177, 3074], [2177, 3080], [2177, 3136], [769, 2177], [770, 2177], [776, 2177], [832, 2177], [2240, 3073], [769, 2240], [832, 2240], [1153, 2178], [1153, 2184], [1153, 2240], [641, 2178], [641, 2184], [641, 2240]]
def active : List (List Mask) := reps.filter (fun B => !hasFourB (seed 5 2 ++ B))
def lit0 : List Mask := [769, 3073]
def lit1 : List Mask := [769, 3080]
def lit2 : List Mask := [2177, 3074]
def lit3 : List Mask := [2177, 3080]
def lit4 : List Mask := [769, 2177]
def lit5 : List Mask := [770, 2177]
def lit6 : List Mask := [776, 2177]
def lit7 : List Mask := [1153, 2178]
def lit8 : List Mask := [1153, 2184]
def lit9 : List Mask := [641, 2178]
def lit10 : List Mask := [641, 2184]
def activeLiteral : List (List Mask) := [lit0,lit1,lit2,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10]
def eval24 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (24-5-2-2)

deriving instance DecidableEq for CutState

def startEval (B : List Mask) : CutState :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (24-5-2-2)

theorem startEval_eq (B : List Mask) : turboEval 5 (startEval B) = eval24 B := rfl
end ShanDenseSemantics.FanoMinus.M2422
