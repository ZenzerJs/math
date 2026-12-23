import Historical18Split22
import Physical2459Easy22
import Physical2528
import Physical2428
namespace ShanDenseSemantics.Historical18Bridge
open Fano18Physical Fano19Physical
/-- The twelve historical statement slots other than the three direct
    physical results and the independently supplied 2537 transfer. -/
def old12_unassembled : List Profile := [
  (24,3,7),
  (24,2,9),(24,3,8),(24,3,9),(24,4,7),(24,4,8),(24,4,9),
  (25,2,9),(25,3,8),(25,3,9),(25,4,8),(25,4,9)]
theorem remaining_list : (old16.erase (24,2,8) |>.erase (25,2,8) |>.erase (24,5,9) |>.erase (25,3,7)) = old12_unassembled := by decide +kernel

theorem old16_front
    (prior : Rows old12_unassembled) (p2537 : ∀ H E, ¬FanoSemanticRow 25 3 7 H E) :
    Rows old16 := by
  apply restoreRow (24,2,8) (fun _ _ r => HistoricalReplay22.physical_24_2_8 r)
  apply restoreRow (25,2,8) (fun _ _ r => HistoricalReplay22.physical_25_2_8 r)
  apply restoreRow (24,5,9) (fun _ _ r => Historical18Easy22.physical2459 r)
  apply restoreRow (25,3,7) p2537
  rw [remaining_list]
  exact prior

theorem old18_front
    (prior : Rows old12_unassembled) (p2537 : ∀ H E, ¬FanoSemanticRow 25 3 7 H E)
    (p2436 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E) : Rows historical18 :=
  from_sixteen_and_2436 (old16_front prior p2537) p2436

#check @old18_front
#print axioms old18_front
end ShanDenseSemantics.Historical18Bridge
