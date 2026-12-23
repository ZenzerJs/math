import F2426Q3Glue22

namespace ShanDenseSearch.Fano2426Numeric.Q3
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal3 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 16268) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo16269 coh sub hslots 16268 (by decide)

theorem ordinal3_matches_roster :
    Fano2426Compact.compactRoster[3] = (B,S) := by decide +kernel

theorem ordinal3_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[3].1 Fano2426Compact.compactRoster[3].2 := by
  rw [ordinal3_matches_roster]
  exact ordinal3

#print ordinal3_on_compact_roster
#print axioms ordinal3_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q3
