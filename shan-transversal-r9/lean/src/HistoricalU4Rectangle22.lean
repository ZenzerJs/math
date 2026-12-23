import Physical2448
import Physical2548
import Physical2449
import Physical2549
namespace ShanDenseSemantics.HistoricalReplay22
theorem historical_u4_rectangle {m w : Nat} {H E : List Mask}
    (hm : 24 ≤ m) (hm' : m ≤ 25) (hw : 8 ≤ w) (hw' : w ≤ 9)
    (h : FanoSemanticRow m 4 w H E) : False := by
  have M : m=24 ∨ m=25 := by omega
  have W : w=8 ∨ w=9 := by omega
  rcases M with rfl | rfl <;> rcases W with rfl | rfl
  · exact physical_24_4_8 h
  · exact physical_24_4_9 h
  · exact physical_25_4_8 h
  · exact physical_25_4_9 h
example : ∀ {m w : Nat} {H E : List Mask},
    24 ≤ m → m ≤ 25 → 8 ≤ w → w ≤ 9 → FanoSemanticRow m 4 w H E → False :=
  @historical_u4_rectangle
#check @historical_u4_rectangle
#print axioms historical_u4_rectangle
end ShanDenseSemantics.HistoricalReplay22
