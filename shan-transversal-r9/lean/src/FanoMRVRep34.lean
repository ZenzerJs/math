import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan34 : Plan := #[
(7, #[0,0,0,0,0,2,0]),
(11, #[0,0,0,0,3,0,0]),
(3, #[0,0,0,0,0,0,0])
]
private theorem pass34 : check 4 aDomains plan34 16 0 [2305,2562,4612,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded34 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2562,4612,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass34
#print axioms excluded34
end ShanDenseSearch.FanoMRV
