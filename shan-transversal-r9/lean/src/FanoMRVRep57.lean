import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan57 : Plan := #[
(3, #[0,0,0,0,0,0,0])
]
private theorem pass57 : check 4 aDomains plan57 16 0 [2305,2562,10244,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded57 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,10244,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass57
#print axioms excluded57
end ShanDenseSearch.FanoMRV
