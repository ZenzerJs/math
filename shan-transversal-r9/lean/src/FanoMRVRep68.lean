import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan68 : Plan := #[
(3, #[0,0,0,0,0,0,0])
]
private theorem pass68 : check 4 aDomains plan68 16 0 [2305,4610,10244,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded68 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,4610,10244,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass68
#print axioms excluded68
end ShanDenseSearch.FanoMRV
