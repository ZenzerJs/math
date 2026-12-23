import Historical18NineClosed
import PhysicalSmall3
import HistoricalU4Rectangle22
namespace ShanDenseSemantics.Historical18Bridge
open Fano18Physical Fano19Physical
theorem last_two_historical
    (p2437 : ∀ H E : List Mask, ¬FanoSemanticRow 24 3 7 H E)
    (p2436 : ∀ H E : List Mask, ¬FanoSemanticRow 24 3 6 H E) : Rows historical18 := by
  apply nine_historical_closed _ p2436
  apply restoreRow (24,3,7) p2437
  apply restoreRow (24,3,8) (fun _ _ h => HistoricalReplay22.physical_24_3_8 h)
  apply restoreRow (24,4,7) (fun _ _ h => HistoricalReplay22.physical_24_4_7 h)
  apply restoreRow (24,4,8) (fun _ _ h => HistoricalReplay22.historical_u4_rectangle (by decide) (by decide) (by decide) (by decide) h)
  apply restoreRow (24,4,9) (fun _ _ h => HistoricalReplay22.historical_u4_rectangle (by decide) (by decide) (by decide) (by decide) h)
  apply restoreRow (25,3,8) (fun _ _ h => HistoricalReplay22.physical_25_3_8 h)
  apply restoreRow (25,4,8) (fun _ _ h => HistoricalReplay22.historical_u4_rectangle (by decide) (by decide) (by decide) (by decide) h)
  apply restoreRow (25,4,9) (fun _ _ h => HistoricalReplay22.historical_u4_rectangle (by decide) (by decide) (by decide) (by decide) h)
  change Rows ([] : List Profile)
  intro m u w hm
  cases hm
example :
    (∀ H E : List Mask, FanoSemanticRow 24 3 7 H E → False) →
    (∀ H E : List Mask, FanoSemanticRow 24 3 6 H E → False) → Rows historical18 :=
  last_two_historical
#print last_two_historical
#print axioms last_two_historical
end ShanDenseSemantics.Historical18Bridge
