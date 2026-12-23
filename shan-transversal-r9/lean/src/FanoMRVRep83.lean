import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan83 : Plan := #[
(14, #[0,0,0,0,0,0,2]),
(12, #[0,3,0,0,0,0,0]),
(13, #[0,0,0,4,0,0,0]),
(0, #[5,0,0,11,0,14,0]),
(1, #[0,0,6,0,0,8,0]),
(3, #[0,0,0,0,0,7,0]),
(6, #[0,0,0,0,0,0,0]),
(3, #[0,0,9,0,0,0,0]),
(4, #[0,0,0,0,0,10,0]),
(8, #[0,0,0,0,0,0,0]),
(7, #[12,0,0,0,13,0,0]),
(10, #[0,0,0,0,0,0,0]),
(9, #[0,0,0,0,0,0,0]),
(6, #[0,15,0,0,0,0,0]),
(10, #[0,0,0,0,0,0,0])
]
private theorem pass83 : check 4 aDomains plan83 16 0 [2305,8712,10256,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded83 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8712,10256,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass83
#print axioms excluded83
end ShanDenseSearch.FanoMRV
