import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan84 : Plan := #[
(3, #[0,0,0,0,0,0,0])
]
private theorem pass84 : check 4 aDomains plan84 16 0 [2561,8706,10244,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded84 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2561,8706,10244,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass84
#print axioms excluded84
end ShanDenseSearch.FanoMRV
