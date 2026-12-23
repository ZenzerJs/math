import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan74 : Plan := #[
(7, #[0,0,0,0,0,0,2]),
(11, #[0,0,0,0,0,0,0])
]
private theorem pass74 : check 4 aDomains plan74 16 0 [2305,6152,8705,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded74 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,6152,8705,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass74
#print axioms excluded74
end ShanDenseSearch.FanoMRV
