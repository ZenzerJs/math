import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan75 : Plan := #[
(3, #[0,0,2,0,0,0,0]),
(11, #[0,0,0,0,0,0,3]),
(7, #[0,0,0,0,0,0,0])
]
private theorem pass75 : check 4 aDomains plan75 16 0 [2305,6148,8706,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded75 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,6148,8706,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass75
#print axioms excluded75
end ShanDenseSearch.FanoMRV
