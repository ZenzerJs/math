import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan31 : Plan := #[
(11, #[0,0,0,0,0,0,2]),
(3, #[0,0,3,4,0,0,0]),
(7, #[0,0,0,0,0,0,0]),
(0, #[5,0,0,0,0,14,15]),
(5, #[0,6,0,10,0,0,0]),
(6, #[0,0,0,7,0,0,0]),
(2, #[0,0,0,0,0,0,8]),
(8, #[0,9,0,0,0,0,0]),
(1, #[0,0,0,0,0,0,0]),
(6, #[0,11,0,0,0,0,0]),
(1, #[0,0,0,0,0,0,12]),
(2, #[0,0,13,0,0,0,0]),
(8, #[0,0,0,0,0,0,0]),
(5, #[0,0,0,0,0,0,0]),
(5, #[0,16,0,17,20,0,0]),
(2, #[0,0,0,0,0,0,0]),
(14, #[18,0,0,0,0,0,0]),
(2, #[0,0,19,0,0,0,0]),
(4, #[0,0,0,0,0,0,0]),
(14, #[0,0,0,0,0,0,0])
]
private theorem pass31 : check 4 aDomains plan31 16 0 [1544,2305,8706,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded31 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1544,2305,8706,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass31
#print axioms excluded31
end ShanDenseSearch.FanoMRV
