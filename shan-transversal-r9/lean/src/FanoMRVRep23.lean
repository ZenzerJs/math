import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan23 : Plan := #[
(7, #[2,0,0,0,0,0,0]),
(11, #[0,0,0,0,0,3,0]),
(3, #[0,0,0,0,0,0,0])
]
private theorem pass23 : check 4 aDomains plan23 16 0 [1537,2305,4610,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded23 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1537,2305,4610,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass23
#print axioms excluded23
end ShanDenseSearch.FanoMRV
