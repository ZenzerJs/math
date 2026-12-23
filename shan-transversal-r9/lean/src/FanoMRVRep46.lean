import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan46 : Plan := #[
(11, #[0,0,0,0,0,0,0])
]
private theorem pass46 : check 4 aDomains plan46 16 0 [2305,2562,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded46 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass46
#print axioms excluded46
end ShanDenseSearch.FanoMRV
