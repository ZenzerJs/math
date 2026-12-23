import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan41 : Plan := #[
(3, #[0,0,2,0,0,8,0]),
(11, #[0,0,0,0,0,3,0]),
(13, #[0,0,0,4,0,0,6]),
(14, #[0,0,0,0,0,0,5]),
(6, #[0,0,0,0,0,0,0]),
(14, #[0,0,0,7,0,0,0]),
(5, #[0,0,0,0,0,0,0]),
(11, #[0,0,0,0,9,0,0]),
(0, #[10,0,0,22,0,0,0]),
(7, #[11,0,0,0,0,0,15]),
(13, #[0,0,12,14,0,0,0]),
(14, #[0,0,0,13,0,0,0]),
(9, #[0,0,0,0,0,0,0]),
(10, #[0,0,0,0,0,0,0]),
(13, #[0,0,16,19,0,0,0]),
(14, #[0,0,0,17,0,0,0]),
(6, #[0,0,0,0,0,18,0]),
(9, #[0,0,0,0,0,0,0]),
(14, #[0,0,20,0,0,0,0]),
(5, #[0,0,0,0,0,21,0]),
(10, #[0,0,0,0,0,0,0]),
(5, #[0,0,0,23,0,0,0]),
(6, #[0,0,0,0,0,0,0])
]
private theorem pass41 : check 4 aDomains plan41 16 0 [2305,2562,8712,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded41 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,8712,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass41
#print axioms excluded41
end ShanDenseSearch.FanoMRV
