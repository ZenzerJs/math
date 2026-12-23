import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan51 : Plan := #[
(13, #[0,0,2,0,0,0,0]),
(14, #[0,0,0,0,0,0,0])
]
private theorem pass51 : check 4 aDomains plan51 16 0 [2305,2568,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded51 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass51
#print axioms excluded51
end ShanDenseSearch.FanoMRV
