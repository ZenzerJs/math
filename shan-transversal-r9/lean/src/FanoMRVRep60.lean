import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan60 : Plan := #[
(14, #[0,0,0,0,2,0,0]),
(12, #[0,3,0,0,0,0,0]),
(13, #[0,0,0,0,0,4,0]),
(7, #[5,0,0,0,0,0,11]),
(11, #[0,0,0,0,0,0,6]),
(1, #[0,0,7,8,0,0,0]),
(4, #[0,0,0,0,0,0,0]),
(3, #[0,0,9,0,0,0,0]),
(2, #[0,0,0,0,0,10,0]),
(4, #[0,0,0,0,0,0,0]),
(11, #[12,0,0,0,0,0,0]),
(1, #[0,0,13,14,0,0,0]),
(8, #[0,0,0,0,0,0,0]),
(3, #[0,0,15,0,0,0,0]),
(2, #[0,0,0,0,0,16,0]),
(8, #[0,0,0,0,0,0,0])
]
private theorem pass60 : check 4 aDomains plan60 16 0 [2305,2568,10256,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded60 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,10256,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass60
#print axioms excluded60
end ShanDenseSearch.FanoMRV
