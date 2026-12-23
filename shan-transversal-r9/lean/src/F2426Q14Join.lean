import F2426Q14Glue28

namespace ShanDenseSearch.Fano2426Numeric.Q14
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal14 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 19171) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo19172 coh sub hslots 19171 (by decide)

theorem ordinal14_matches_roster :
    Fano2426Compact.compactRoster[14] = (B,S) := by decide +kernel

theorem ordinal14_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[14].1 Fano2426Compact.compactRoster[14].2 := by
  rw [ordinal14_matches_roster]
  exact ordinal14

#print ordinal14_on_compact_roster
#print axioms ordinal14_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q14
