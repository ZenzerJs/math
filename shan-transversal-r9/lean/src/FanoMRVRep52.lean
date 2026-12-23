import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan52 : Plan := #[
(14, #[0,0,2,0,0,0,0]),
(13, #[0,0,0,0,3,4,0]),
(12, #[0,0,0,0,0,0,0]),
(4, #[0,5,0,0,0,0,8]),
(8, #[0,0,0,0,0,0,6]),
(1, #[0,0,7,0,0,0,0]),
(5, #[0,0,0,0,0,0,0]),
(8, #[0,9,0,0,0,0,0]),
(1, #[0,0,10,0,0,0,0]),
(9, #[0,0,0,0,0,0,0])
]
private theorem pass52 : check 4 aDomains plan52 16 0 [2305,2568,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded52 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass52
#print axioms excluded52
end ShanDenseSearch.FanoMRV
