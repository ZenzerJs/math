import Historical18FiveClosed
import PhysicalW94X2
import PhysicalW95X2
import PhysicalW94X3
import PhysicalW95X3

namespace ShanDenseSemantics.Historical18Bridge
open Fano18Physical Fano19Physical HistoricalW9Replay22
def old8_after_W9 : List Profile := [
  (24,3,7), (24,3,8),(24,4,7),(24,4,8),(24,4,9),
  (25,3,8),(25,4,8),(25,4,9)]
theorem eight_after_four_W9 :
    ((((old12_unassembled.erase (24,2,9)).erase (25,2,9)).erase (24,3,9)).erase (25,3,9)) = old8_after_W9 :=
  by decide +kernel
theorem old12_after_W9 (other : Rows old8_after_W9) : Rows old12_unassembled := by
  apply restoreRow (24,2,9) (fun _ _ h => physical_24_2_9 h)
  apply restoreRow (25,2,9) (fun _ _ h => physical_25_2_9 h)
  apply restoreRow (24,3,9) (fun _ _ h => physical_24_3_9 h)
  apply restoreRow (25,3,9) (fun _ _ h => physical_25_3_9 h)
  rw [eight_after_four_W9]
  exact other
theorem nine_historical_closed (other : Rows old8_after_W9)
    (p2436 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E) : Rows historical18 :=
  five_historical_closed (old12_after_W9 other) p2436
#print nine_historical_closed
#print axioms nine_historical_closed
end ShanDenseSemantics.Historical18Bridge
