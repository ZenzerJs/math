import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan3 : Plan := #[
(0, #[2,0,0,0,0,7,0]),
(4, #[0,0,0,0,3,5,0]),
(8, #[0,0,0,0,0,4,0]),
(12, #[0,0,0,0,0,0,0]),
(8, #[0,0,0,0,6,0,0]),
(12, #[0,0,0,0,0,0,0]),
(4, #[8,0,0,0,10,0,0]),
(8, #[0,0,0,0,9,0,0]),
(12, #[0,0,0,0,0,0,0]),
(8, #[11,0,0,0,0,0,0]),
(12, #[0,0,0,0,0,0,0])
]
private theorem pass3 : check 4 aDomains plan3 16 0 [1544,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1544,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass3
#print axioms excluded3
end ShanDenseSearch.FanoMRV
