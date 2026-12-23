import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def plan11 : Plan := #[
(3, #[2,0,0,0,0,0,0]),
(7, #[0,0,0,0,0,0,0])
]
private theorem pass11 : check 4 aDomains plan11 16 0 [2305,8450,9217,7,56,896,3200,12416,5376] = true := by decide +kernel
theorem excluded11 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8450,9217,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub pass11
#print axioms excluded11
end ShanDenseSearch.FanoMRV
