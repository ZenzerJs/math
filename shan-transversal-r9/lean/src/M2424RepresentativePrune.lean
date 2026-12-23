import M2424CensusData
import ShanDensePrefixActiveCover

namespace ShanDenseSemantics.FanoMinus.M2424Census
def active : List (List Mask) := reps.filter (fun W => !hasFourB (seed 5 2 ++ W))
end ShanDenseSemantics.FanoMinus.M2424Census
