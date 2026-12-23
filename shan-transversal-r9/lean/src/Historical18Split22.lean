import Fano19Interface
import Physical2536From2435

namespace ShanDenseSemantics.Historical18Bridge
open Fano18Physical Fano19Physical

/-- This assembly uses the physical 2536-from-2435 transfer rather than
    the large historical numerical 2536 family. The sixteen physical rows
    and the distinct physical 2436 theorem remain explicit hypotheses. -/
theorem from_sixteen_and_2436
    (old : Rows old16) (p24 : ∀ H E, ¬ FanoSemanticRow 24 3 6 H E) :
    Rows historical18 := by
  intro m u w h H E hr
  change (m,u,w) ∈ old16 ++ [(24,3,6),(25,3,6)] at h
  rcases List.mem_append.mp h with h | h
  · exact old m u w h H E hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact p24 H E hr
    · exact ShanDenseSearch.HistoricalDiagonal22.physical2536 hr
#print from_sixteen_and_2436
#print axioms from_sixteen_and_2436
end ShanDenseSemantics.Historical18Bridge
