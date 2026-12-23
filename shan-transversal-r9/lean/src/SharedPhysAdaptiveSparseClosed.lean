import SharedPhysAdaptiveSparse
import F2426Q11Join
import F2426Q12Join
import F2426Q13Join
import F2426Q14Join
import F2426Q17Join
import FSparse0Excluded
import FSparse1Excluded
import FSparse2Excluded
import FSparse3Excluded
import FSparse4Excluded
import FSparse5Excluded
import FSparse6Excluded
import FSparse7Excluded
import FSparse9Excluded
import FSparse10Excluded
namespace ShanDenseSearch.SharedPhysical22.AdaptiveSparse
open ShanDenseSemantics Fano13 Fano12
set_option maxRecDepth 16000
theorem active_off : ∀ z ∈ activeRoster, DomainExcluded z.1 z.2 := by
  intro z hz
  simp only [activeRoster,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @ShanDenseSearch.Fano2426Numeric.Q11.ordinal11_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q12.ordinal12_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q13.ordinal13_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q14.ordinal14_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q17.ordinal17_on_compact_roster
  · intro G hc hs hh
    exact Fano2425Compress.FSparse0.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse1.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse2.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse3.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse4.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse5.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse6.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse7.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse9.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse10.excluded hc hh hs
theorem physical2425 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 5 H E → False := row_if_targets active_off
#print physical2425
#print axioms physical2425
end ShanDenseSearch.SharedPhysical22.AdaptiveSparse
