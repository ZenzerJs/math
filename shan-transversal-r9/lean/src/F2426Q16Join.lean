import F2426Q16Glue20

namespace ShanDenseSearch.Fano2426Numeric.Q16
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal16 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 14623) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo14624 coh sub hslots 14623 (by decide)

theorem ordinal16_matches_roster :
    Fano2426Compact.compactRoster[16] = (B,S) := by decide +kernel

theorem ordinal16_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[16].1 Fano2426Compact.compactRoster[16].2 := by
  rw [ordinal16_matches_roster]
  exact ordinal16

#print ordinal16_on_compact_roster
#print axioms ordinal16_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q16
