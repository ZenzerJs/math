import Fano2426BothRows
import F2426CapQ0Excluded
import F2426CapQ1Excluded
import F2426CapQ2Excluded
import F2426Q3Join
import F2426CapQ4Excluded
import F2426Q5Join
import F2426CapQ6Excluded
import F2426CapQ7Excluded
import F2426CapQ8Excluded
import F2426CapQ9Excluded
import F2426CapQ10Excluded
import F2426Q11Join
import F2426Q12Join
import F2426Q13Join
import F2426Q14Join
import F2426Q15Join
import F2426Q16Join
import F2426Q17Join
import F2426Q18Join
import F2426Q19Join
import F2426Q20Join
import F2426Q21Join
import F2426Q22Join
import F2426Q23Join

set_option autoImplicit false
namespace ShanDenseSearch.Fano2426Compact
open ShanDenseSemantics Fano12

/-- The exact roster statements, with all twenty-four positions discharged. -/
theorem actual_compact24 : ∀ z ∈ compactRoster, DomainExcluded z.1 z.2 := by
  intro z hz
  simp only [compactRoster,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fano2426Cap012.F2426CapQ0.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ1.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ2.excluded_on_roster
  · exact Fano2426Numeric.Q3.ordinal3_on_compact_roster
  · exact Fano2426Cap012.F2426CapQ4.excluded_on_roster
  · exact Fano2426Numeric.Q5.ordinal5_on_compact_roster
  · exact Fano2426Cap012.F2426CapQ6.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ7.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ8.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ9.excluded_on_roster
  · exact Fano2426Cap012.F2426CapQ10.excluded_on_roster
  · exact Fano2426Numeric.Q11.ordinal11_on_compact_roster
  · exact Fano2426Numeric.Q12.ordinal12_on_compact_roster
  · exact Fano2426Numeric.Q13.ordinal13_on_compact_roster
  · exact Fano2426Numeric.Q14.ordinal14_on_compact_roster
  · exact Fano2426Numeric.Q15.ordinal15_on_compact_roster
  · exact Fano2426Numeric.Q16.ordinal16_on_compact_roster
  · exact Fano2426Numeric.Q17.ordinal17_on_compact_roster
  · exact Fano2426Numeric.Q18.ordinal18_on_compact_roster
  · exact Fano2426Numeric.Q19.ordinal19_on_compact_roster
  · exact Fano2426Numeric.Q20.ordinal20_on_compact_roster
  · exact Fano2426Numeric.Q21.ordinal21_on_compact_roster
  · exact Fano2426Numeric.Q22.ordinal22_on_compact_roster
  · exact Fano2426Numeric.Q23.ordinal23_on_compact_roster

/-- These are actual semantic exclusions, not a dense-matcher or rank-nine theorem. -/
theorem compact24_both_rows :
    (∀ {H E : List Mask}, FanoSemanticRow 24 2 6 H E → False) ∧
      (∀ {H E : List Mask}, FanoSemanticRow 25 2 7 H E → False) :=
  both_rows_of_compact actual_compact24

theorem fano2426_excluded {H E : List Mask} (h : FanoSemanticRow 24 2 6 H E) : False :=
  compact24_both_rows.1 h

theorem fano2527_excluded {H E : List Mask} (h : FanoSemanticRow 25 2 7 H E) : False :=
  compact24_both_rows.2 h

#check fano2426_excluded
#check fano2527_excluded
#print axioms fano2426_excluded
#print axioms fano2527_excluded
end ShanDenseSearch.Fano2426Compact
