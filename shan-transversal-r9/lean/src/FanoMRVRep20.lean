import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan20 : Plan := #[
(11, #[0,0,0,0,0,0,0])
]
private theorem pass20 : check 4 aDomains plan20 16 0 [1537,2305,2562,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded20 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1537,2305,2562,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass20
#print axioms excluded20
end ShanDenseSearch.FanoMRV
