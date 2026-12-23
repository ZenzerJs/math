import F2427FU1A0Glue46

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem excluded : DomainExcluded B S := by
  intro G coh sub hits
  have sub' : Fano2424.seed ⊆ G := by simpa only [Fano2427Census.seed_eq] using sub
  have dead := prefixTo29662 coh sub' (Fano2427Census.h7_physical hits) 29661 (by decide)
  exact noFull_of_zero dead (by decide +kernel)

theorem exact_roster : DomainExcluded (FU[1]?.getD []) (Fano2427Design.AU[0]?.getD []) := excluded
#print axioms exact_roster

end ShanDenseSearch.Fano2427FU1.A0
