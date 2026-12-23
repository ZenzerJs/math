import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan65 : Plan := #[
(3, #[0,0,0,0,0,0,2]),
(11, #[0,0,0,0,3,0,0]),
(7, #[0,0,0,0,0,0,0])
]
private theorem pass65 : check 4 aDomains plan65 16 0 [2305,4609,10242,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded65 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,4609,10242,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass65
#print axioms excluded65
end ShanDenseSearch.FanoMRV
