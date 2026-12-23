import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan45 : Plan := #[
(11, #[0,0,0,0,0,0,0])
]
private theorem pass45 : check 4 aDomains plan45 16 0 [2305,2562,9217,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded45 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,9217,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass45
#print axioms excluded45
end ShanDenseSearch.FanoMRV
