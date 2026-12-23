import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan85 : Plan := #[
(11, #[0,0,2,0,0,0,0]),
(3, #[0,0,0,3,0,0,0]),
(7, #[0,0,0,0,0,4,0]),
(12, #[5,11,0,0,0,0,0]),
(0, #[0,6,0,0,0,9,0]),
(4, #[0,0,0,7,0,0,0]),
(5, #[0,8,0,0,0,0,0]),
(6, #[0,0,0,0,0,0,0]),
(9, #[10,0,0,0,0,0,0]),
(10, #[0,0,0,0,0,0,0]),
(13, #[0,0,0,0,12,0,15]),
(14, #[0,0,0,0,0,0,13]),
(0, #[0,0,0,0,0,14,0]),
(5, #[0,0,0,0,0,0,0]),
(14, #[0,0,0,0,16,0,0]),
(1, #[0,17,0,0,0,0,0]),
(4, #[0,0,0,0,0,0,0])
]
private theorem pass85 : check 4 aDomains plan85 16 0 [2561,8706,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded85 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2561,8706,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass85
#print axioms excluded85
end ShanDenseSearch.FanoMRV
