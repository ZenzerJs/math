import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan49 : Plan := #[
(0, #[2,0,0,0,0,7,0]),
(1, #[0,0,3,0,0,5,0]),
(2, #[0,0,0,0,0,4,0]),
(3, #[0,0,0,0,0,0,0]),
(2, #[0,0,6,0,0,0,0]),
(3, #[0,0,0,0,0,0,0]),
(1, #[8,0,10,0,0,0,0]),
(2, #[0,0,9,0,0,0,0]),
(3, #[0,0,0,0,0,0,0]),
(2, #[11,0,0,0,0,0,0]),
(3, #[0,0,0,0,0,0,0])
]
private theorem pass49 : check 4 aDomains plan49 16 0 [2305,2568,9217,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded49 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,9217,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass49
#print axioms excluded49
end ShanDenseSearch.FanoMRV
