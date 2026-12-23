import F2426Q12Glue57

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal12 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 36030) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo36031 coh sub hslots 36030 (by decide)

theorem ordinal12_matches_roster :
    Fano2426Compact.compactRoster[12] = (B,S) := by decide +kernel

theorem ordinal12_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[12].1 Fano2426Compact.compactRoster[12].2 := by
  rw [ordinal12_matches_roster]
  exact ordinal12

#print ordinal12_on_compact_roster
#print axioms ordinal12_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q12
