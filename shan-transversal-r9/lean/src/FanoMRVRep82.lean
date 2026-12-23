import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan82 : Plan := #[
(3, #[0,0,0,0,0,0,2]),
(11, #[0,3,0,0,14,0,0]),
(13, #[0,0,4,9,0,0,0]),
(14, #[0,0,0,5,0,0,0]),
(0, #[0,0,0,6,0,0,0]),
(2, #[0,0,7,0,0,0,0]),
(8, #[0,0,0,0,8,0,0]),
(6, #[0,0,0,0,0,0,0]),
(14, #[0,0,10,0,0,0,0]),
(0, #[0,0,0,11,0,0,0]),
(1, #[0,0,12,0,0,0,0]),
(8, #[0,0,0,0,13,0,0]),
(5, #[0,0,0,0,0,0,0]),
(7, #[0,15,0,0,0,0,0]),
(13, #[0,0,16,19,0,0,0]),
(14, #[0,0,0,17,0,0,0]),
(1, #[0,0,0,18,0,0,0]),
(0, #[0,0,0,0,0,0,0]),
(14, #[0,0,20,0,0,0,0]),
(1, #[0,0,21,0,0,0,0]),
(6, #[0,0,0,0,0,0,0])
]
private theorem pass82 : check 4 aDomains plan82 16 0 [2305,8712,10242,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded82 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8712,10242,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass82
#print axioms excluded82
end ShanDenseSearch.FanoMRV
