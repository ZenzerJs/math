import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan62 : Plan := #[
(11, #[0,0,0,0,0,0,0])
]
private theorem pass62 : check 4 aDomains plan62 16 0 [2305,4609,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded62 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,4609,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass62
#print axioms excluded62
end ShanDenseSearch.FanoMRV
