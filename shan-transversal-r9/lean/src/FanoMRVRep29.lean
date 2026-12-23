import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan29 : Plan := #[
(0, #[2,0,0,0,0,11,0]),
(7, #[3,0,0,0,0,7,0]),
(11, #[0,0,0,0,0,4,0]),
(3, #[0,0,0,0,0,0,5]),
(1, #[0,0,0,0,0,6,0]),
(2, #[0,0,0,0,0,0,0]),
(11, #[8,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,9]),
(1, #[0,0,0,0,0,10,0]),
(2, #[0,0,0,0,0,0,0]),
(7, #[12,0,0,0,0,16,0]),
(11, #[0,0,0,0,0,13,0]),
(3, #[0,0,0,0,0,0,14]),
(1, #[15,0,0,0,0,0,0]),
(2, #[0,0,0,0,0,0,0]),
(11, #[17,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,18]),
(1, #[19,0,0,0,0,0,0]),
(2, #[0,0,0,0,0,0,0])
]
private theorem pass29 : check 4 aDomains plan29 16 0 [1537,2305,8712,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded29 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1537,2305,8712,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass29
#print axioms excluded29
end ShanDenseSearch.FanoMRV
