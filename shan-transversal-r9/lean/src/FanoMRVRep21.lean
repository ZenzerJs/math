import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan21 : Plan := #[
(7, #[2,0,0,0,0,9,0]),
(11, #[0,0,0,0,0,3,0]),
(3, #[0,0,0,0,0,0,4]),
(1, #[5,0,0,0,0,7,0]),
(2, #[0,0,0,0,0,6,0]),
(0, #[0,0,0,0,0,0,0]),
(2, #[8,0,0,0,0,0,0]),
(0, #[0,0,0,0,0,0,0]),
(11, #[10,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,11]),
(13, #[0,0,12,0,14,0,0]),
(14, #[0,0,0,0,13,0,0]),
(12, #[0,0,0,0,0,0,0]),
(14, #[0,0,15,0,0,0,0]),
(12, #[0,0,0,0,0,0,0])
]
private theorem pass21 : check 4 aDomains plan21 16 0 [1537,2305,2568,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded21 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1537,2305,2568,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass21
#print axioms excluded21
end ShanDenseSearch.FanoMRV
