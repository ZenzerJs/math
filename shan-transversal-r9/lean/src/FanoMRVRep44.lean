import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan44 : Plan := #[
(14, #[0,0,2,0,0,0,0]),
(12, #[0,0,0,3,0,0,0]),
(13, #[0,0,0,0,0,4,0]),
(1, #[5,0,0,9,0,0,0]),
(3, #[0,0,0,0,0,0,6]),
(0, #[0,0,0,0,0,7,0]),
(5, #[0,0,0,0,8,0,0]),
(9, #[0,0,0,0,0,0,0]),
(3, #[10,0,0,0,0,0,12]),
(6, #[0,0,0,11,0,0,0]),
(10, #[0,0,0,0,0,0,0]),
(0, #[13,0,0,0,0,15,0]),
(5, #[0,14,0,0,0,0,0]),
(9, #[0,0,0,0,0,0,0]),
(5, #[0,0,0,0,16,0,0]),
(9, #[0,0,0,0,0,0,0])
]
private theorem pass44 : check 4 aDomains plan44 16 0 [2305,2568,8720,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded44 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,8720,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass44
#print axioms excluded44
end ShanDenseSearch.FanoMRV
