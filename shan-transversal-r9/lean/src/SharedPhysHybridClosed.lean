import SharedPhysHybrid
import F2426CapQ0Excluded
import F2426CapQ1Excluded
import F2426Q3Join
import F2426Q5Join
import F2426CapQ6Excluded
import F2426CapQ7Excluded
import F2426CapQ10Excluded
import F2526R1A0Join
import F2526R1A1Join
import F2526R1A2Join
import F2526R1A3Join
import F2526R1A4C23
import F2526R1A5C22
import F2526R2A0C23
namespace ShanDenseSearch.SharedPhysical22.Hybrid
open ShanDenseSemantics Fano12 Fano13
set_option maxRecDepth 12000
theorem all_hybrid : ∀ z ∈ hybridTargets, DomainExcluded z.1 z.2 := by
  intro z hz
  simp only [hybridTargets,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @ShanDenseSearch.Fano2426Cap012.F2426CapQ0.excluded_on_roster
  · exact @ShanDenseSearch.Fano2426Cap012.F2426CapQ1.excluded_on_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q3.ordinal3_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q5.ordinal5_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Cap012.F2426CapQ6.excluded_on_roster
  · exact @ShanDenseSearch.Fano2426Cap012.F2426CapQ7.excluded_on_roster
  · exact @ShanDenseSearch.Fano2426Cap012.F2426CapQ10.excluded_on_roster
  · intro G coh sub hit
    exact Fano2526.F2526R1A0.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R1A1.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R1A2.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R1A3.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R1A4.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R1A5.excluded coh hit sub
  · intro G coh sub hit
    exact Fano2526.F2526R2A0.excluded coh hit sub
theorem fano2526_actual {H E : List Mask} (h : FanoSemanticRow 25 2 6 H E) : False :=
  row_if_targets all_hybrid h
#print fano2526_actual
#print axioms fano2526_actual
end ShanDenseSearch.SharedPhysical22.Hybrid
