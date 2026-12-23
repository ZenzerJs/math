import F2426Q11Glue28

namespace ShanDenseSearch.Fano2426Numeric.Q11
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem ordinal11 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 19202) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact prefixTo19203 coh sub hslots 19202 (by decide)

theorem ordinal11_matches_roster :
    Fano2426Compact.compactRoster[11] = (B,S) := by decide +kernel

theorem ordinal11_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[11].1 Fano2426Compact.compactRoster[11].2 := by
  rw [ordinal11_matches_roster]
  exact ordinal11

#print ordinal11_on_compact_roster
#print axioms ordinal11_on_compact_roster

end ShanDenseSearch.Fano2426Numeric.Q11
