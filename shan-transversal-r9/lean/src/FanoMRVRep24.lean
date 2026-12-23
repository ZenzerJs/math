import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan24 : Plan := #[
(0, #[2,0,0,0,0,0,11]),
(7, #[3,0,0,0,0,7,0]),
(11, #[0,0,0,0,0,4,0]),
(3, #[0,0,0,0,0,0,5]),
(1, #[0,0,0,0,0,6,0]),
(2, #[0,0,0,0,0,0,0]),
(11, #[8,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,9]),
(1, #[0,0,0,0,0,10,0]),
(2, #[0,0,0,0,0,0,0]),
(7, #[12,0,0,0,0,14,0]),
(11, #[0,0,0,0,0,13,0]),
(3, #[0,0,0,0,0,0,0]),
(11, #[15,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,0])
]
private theorem pass24 : check 4 aDomains plan24 16 0 [1537,2305,4616,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded24 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1537,2305,4616,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass24
#print axioms excluded24
end ShanDenseSearch.FanoMRV
