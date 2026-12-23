import F2426CapQ9Join27

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 18398) ?_ (by decide +kernel)
  intro G coh sub hslots
  exact (prefixThrough18399 coh sub hslots) 18398 (by decide)
theorem excluded_on_roster : DomainExcluded Fano2426Compact.compactRoster[9].1 Fano2426Compact.compactRoster[9].2 := by
  rw [literal_eq]
  exact excluded
#print excluded_on_roster
#print axioms excluded_on_roster
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
