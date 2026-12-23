import F2426Q20Glue38

namespace ShanDenseSearch.Fano2426Numeric.Q20
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal20 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 24913) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo24914 coh sub hslots 24913 (by decide)

theorem ordinal20_matches_roster :
    Fano2426Compact.compactRoster[20] = (B,S) := by decide +kernel

theorem ordinal20_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[20].1 Fano2426Compact.compactRoster[20].2 := by
  rw [ordinal20_matches_roster]
  exact ordinal20

#print ordinal20_on_compact_roster
#print axioms ordinal20_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q20
