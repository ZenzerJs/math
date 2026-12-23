import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan10 : Plan := #[
(14, #[0,0,0,0,2,0,0]),
(12, #[0,0,3,0,0,4,0]),
(13, #[0,0,0,0,0,0,0]),
(0, #[5,0,12,14,0,0,0]),
(7, #[6,9,0,0,0,0,0]),
(11, #[0,7,0,0,0,0,0]),
(2, #[0,0,8,0,0,0,0]),
(5, #[0,0,0,0,0,0,0]),
(11, #[10,0,0,0,0,0,0]),
(2, #[0,0,11,0,0,0,0]),
(9, #[0,0,0,0,0,0,0]),
(5, #[0,0,0,0,0,13,0]),
(9, #[0,0,0,0,0,0,0]),
(7, #[15,0,0,0,0,0,18]),
(11, #[0,0,0,0,0,0,16]),
(5, #[0,0,0,17,0,0,0]),
(10, #[0,0,0,0,0,0,0]),
(11, #[19,0,0,0,0,0,0]),
(9, #[0,0,0,20,0,0,0]),
(6, #[0,0,0,0,0,0,0])
]
private theorem pass10 : check 4 aDomains plan10 16 0 [2305,2576,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded10 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2576,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass10
#print axioms excluded10
end ShanDenseSearch.FanoMRV
