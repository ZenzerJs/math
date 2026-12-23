import ShanDensePrefixActiveCover
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def reps : List (List Mask) := [[769, 2177, 3074], [769, 2177, 3080], [769, 2177, 3136], [770, 2177, 3074], [770, 2177, 3076], [770, 2177, 3080], [770, 2177, 3136], [776, 2177, 3074], [776, 2177, 3080], [776, 2177, 3088], [776, 2177, 3136], [832, 2177, 3074], [832, 2177, 3080], [832, 2177, 3136], [769, 2240, 3073], [769, 2240, 3074], [769, 2240, 3080], [832, 2240, 3073], [1153, 2178, 3076], [1153, 2178, 3080], [1153, 2178, 3136], [769, 1153, 2178], [772, 1153, 2178], [776, 1153, 2178], [832, 1153, 2178], [1153, 2184, 3074], [1153, 2184, 3136], [769, 1153, 2184], [770, 1153, 2184], [832, 1153, 2184], [1153, 2240, 3074], [1153, 2240, 3080], [769, 1153, 2240], [770, 1153, 2240], [776, 1153, 2240], [832, 1153, 2240], [641, 2178, 3073], [641, 2178, 3076], [641, 2178, 3080], [641, 2178, 3136], [641, 2184, 3073], [641, 2184, 3074], [641, 2184, 3088], [641, 2184, 3136], [641, 2240, 3073], [641, 2240, 3074], [641, 2240, 3080], [641, 770, 2240], [641, 776, 2240], [641, 832, 2240], [641, 1154, 2180], [641, 1154, 2184], [641, 1154, 2240], [641, 1160, 2192], [641, 1160, 2240], [704, 1153, 2178], [704, 1153, 2184]]
def active : List (List Mask) := reps.filter (fun B => !hasFourB (seed 5 2 ++ B))
def lit0 : List Mask := [769, 2177, 3080]
def lit1 : List Mask := [770, 2177, 3074]
def lit2 : List Mask := [770, 2177, 3080]
def lit3 : List Mask := [776, 2177, 3074]
def lit4 : List Mask := [776, 2177, 3080]
def lit5 : List Mask := [1153, 2178, 3076]
def lit6 : List Mask := [1153, 2178, 3080]
def lit7 : List Mask := [769, 1153, 2178]
def lit8 : List Mask := [772, 1153, 2178]
def lit9 : List Mask := [776, 1153, 2178]
def lit10 : List Mask := [1153, 2184, 3074]
def lit11 : List Mask := [769, 1153, 2184]
def lit12 : List Mask := [770, 1153, 2184]
def lit13 : List Mask := [641, 2178, 3073]
def lit14 : List Mask := [641, 2178, 3076]
def lit15 : List Mask := [641, 2178, 3080]
def lit16 : List Mask := [641, 2184, 3073]
def lit17 : List Mask := [641, 2184, 3074]
def lit18 : List Mask := [641, 2184, 3088]
def lit19 : List Mask := [641, 1154, 2180]
def lit20 : List Mask := [641, 1154, 2184]
def lit21 : List Mask := [641, 1160, 2192]
def activeLiteral : List (List Mask) := [lit0,lit1,lit2,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10,lit11,lit12,lit13,lit14,lit15,lit16,lit17,lit18,lit19,lit20,lit21]
def eval25 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (25-5-2-3)
end ShanDenseSemantics.FanoMinus.M2523
