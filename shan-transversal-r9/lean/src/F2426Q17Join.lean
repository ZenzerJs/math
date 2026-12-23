import F2426Q17Glue40

namespace ShanDenseSearch.Fano2426Numeric.Q17
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal17 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 26321) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo26322 coh sub hslots 26321 (by decide)

theorem ordinal17_matches_roster :
    Fano2426Compact.compactRoster[17] = (B,S) := by decide +kernel

theorem ordinal17_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[17].1 Fano2426Compact.compactRoster[17].2 := by
  rw [ordinal17_matches_roster]
  exact ordinal17

#print ordinal17_on_compact_roster
#print axioms ordinal17_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q17
