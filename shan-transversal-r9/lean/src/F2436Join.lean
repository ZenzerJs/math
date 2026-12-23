import F2436Rep0Entry
import F2436Rep1Entry
import F2436Rep2Entry
import F2436Rep3Entry
import F2436Rep4Entry
import F2436Rep5Entry
import F2436Rep6Entry
import F2436Rep7Entry
import F2436Rep8Entry
import F2436Rep9Entry
import F2436Rep10Entry
import F2436Rep11Entry
import F2436Rep12Entry
import F2436Rep13Entry
import F2436Rep14Entry
import Fano2436Rep15
import F2436Rep16Entry
import F2436RowJoinScaffold

namespace ShanDenseSearch
theorem w2436_all_reps_closed :
    ∀ rep ∈ repsW6, cutEval 4 (canonStateU3W6 24 rep) = false :=
  w2436_all_reps_closed_of_entries
    w2436_rep0_closed
    w2436_rep1_closed
    w2436_rep2_closed
    w2436_rep3_closed
    w2436_rep4_closed
    w2436_rep5_closed
    w2436_rep6_closed
    w2436_rep7_closed
    w2436_rep8_closed
    w2436_rep9_closed
    w2436_rep10_closed
    w2436_rep11_closed
    w2436_rep12_closed
    w2436_rep13_closed
    w2436_rep14_closed
    w2436_rep15_closed
    w2436_rep16_closed


theorem normalized_24_3_6_excluded (H E : List Mask) : ¬ DataU3W6 24 H E :=
  exclude_DataU3W6 w2436_all_reps_closed

#print axioms normalized_24_3_6_excluded
end ShanDenseSearch
