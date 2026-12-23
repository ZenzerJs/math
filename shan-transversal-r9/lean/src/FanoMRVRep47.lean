import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan47 : Plan := #[
(3, #[0,0,2,0,0,0,0]),
(7, #[0,0,0,0,0,0,3]),
(11, #[0,0,0,0,0,4,0]),
(0, #[5,0,0,13,0,18,20]),
(9, #[6,10,0,0,0,0,0]),
(10, #[0,7,0,0,0,0,0]),
(13, #[0,0,0,0,8,0,0]),
(1, #[0,0,0,0,0,0,9]),
(4, #[0,0,0,0,0,0,0]),
(10, #[11,0,0,0,0,0,0]),
(2, #[0,0,0,0,0,0,12]),
(4, #[0,0,0,0,0,0,0]),
(9, #[14,0,16,0,0,0,0]),
(10, #[0,0,15,0,0,0,0]),
(13, #[0,0,0,0,0,0,0]),
(10, #[17,0,0,0,0,0,0]),
(14, #[0,0,0,0,0,0,0]),
(9, #[19,0,0,0,0,0,0]),
(10, #[0,0,0,0,0,0,0]),
(5, #[21,0,0,0,0,23,0]),
(6, #[0,0,0,0,0,22,0]),
(9, #[0,0,0,0,0,0,0]),
(10, #[0,0,0,0,0,0,0])
]
private theorem pass47 : check 4 aDomains plan47 16 0 [2305,2562,9220,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded47 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,9220,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass47
#print axioms excluded47
end ShanDenseSearch.FanoMRV
