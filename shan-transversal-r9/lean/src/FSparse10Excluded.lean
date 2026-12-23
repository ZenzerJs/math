import FSparse10Join33

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hit : Hits B A H)
    (hsub : ShanDenseSearch.Fano2423Orbit.seed ⊆ H) : False := by
  have hh := ShanDenseSearch.Fano2526.h7_physical hit
  have hsub' := ShanDenseSearch.Fano2526.compact_seed_eq.symm ▸ hsub
  exact noFull_of_zero ((prefixThrough25350 coh hsub' hh) 25349 (by decide)) (by decide +kernel)
#print axioms excluded

end ShanDenseSearch.Fano2425Compress.FSparse10
