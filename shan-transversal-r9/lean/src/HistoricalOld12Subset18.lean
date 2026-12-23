import HistoricalOld16Front22
namespace ShanDenseSemantics.Historical18Bridge
open Fano18Physical Fano19Physical
theorem old12_subset_of_18 : old12_unassembled ⊆ historical18 := by decide +kernel
theorem old12_rows_of_18 (z : Rows historical18) : Rows old12_unassembled :=
  fun m u w hm => z m u w (old12_subset_of_18 hm)
#print axioms old12_rows_of_18
end ShanDenseSemantics.Historical18Bridge
