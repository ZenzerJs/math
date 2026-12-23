import F2426Q5Glue40

namespace ShanDenseSearch.Fano2426Numeric.Q5
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal5 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 26319) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo26320 coh sub hslots 26319 (by decide)

theorem ordinal5_matches_roster :
    Fano2426Compact.compactRoster[5] = (B,S) := by decide +kernel

theorem ordinal5_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[5].1 Fano2426Compact.compactRoster[5].2 := by
  rw [ordinal5_matches_roster]
  exact ordinal5

#print ordinal5_on_compact_roster
#print axioms ordinal5_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q5
