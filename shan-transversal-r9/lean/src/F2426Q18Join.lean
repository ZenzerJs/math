import F2426Q18Glue39

namespace ShanDenseSearch.Fano2426Numeric.Q18
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal18 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 25692) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo25693 coh sub hslots 25692 (by decide)

theorem ordinal18_matches_roster :
    Fano2426Compact.compactRoster[18] = (B,S) := by decide +kernel

theorem ordinal18_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[18].1 Fano2426Compact.compactRoster[18].2 := by
  rw [ordinal18_matches_roster]
  exact ordinal18

#print ordinal18_on_compact_roster
#print axioms ordinal18_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q18
