import ShanDenseFanoU3W9M24O1L00
import ShanDenseFanoU3W9M24O1L01
import ShanDenseFanoU3W9M24O1L02
import ShanDenseFanoU3W9M24O1L03
import ShanDenseFanoU3W9M24O1L04
import ShanDenseFanoU3W9M24O1L05
import ShanDenseFanoU3W9M24O1L06
import ShanDenseFanoU3W9M24O1L07
import ShanDenseFanoU3W9M24O1L08
import ShanDenseFanoU3W9M24O1L09
import ShanDenseFanoU3W9M24O1L10
import ShanDenseFanoU3W9M24O1L11
import ShanDenseFanoU3W9M24O1L12
import ShanDenseFanoU3W9M24O1L13
import ShanDenseFanoU3W9M24O1L14
import ShanDenseFanoU3W9M24HighL00
import ShanDenseFanoU3W9M24HighL01
import ShanDenseFanoU3W9M24HighL02
import ShanDenseFanoU3W9M24HighL03
import ShanDenseFanoU3W9M24HighL04
import ShanDenseFanoU3W9M24HighL05
import ShanDenseFanoU3W9M24HighL06
import ShanDenseFanoU3W9M24HighL07
import ShanDenseFanoU3W9M24HighL08
import ShanDenseFanoU3W9M24HighL09
import ShanDenseFanoU3W9M24HighL10
import ShanDenseFanoU3W9M24HighL11
import ShanDenseFanoU3W9M24HighL12
import ShanDenseFanoU3W9M24HighL13
import ShanDenseFanoU3W9M24HighL14
import ShanDenseFanoU3W9M24HighL15
namespace ShanDenseSearch

theorem cycle_closedOwner_u3_24 : cutAt 4 (canonCutU3W9 24 1) 1 = false := by
  apply complete_ownerCutU3W9 2
  intro i hi
  rw [u3ownerCount_24_1] at hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases_i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 <;> subst i
  · exact cut_u3_24_1_0
  · exact cut_u3_24_1_1
  · exact cut_u3_24_1_2
  · exact cut_u3_24_1_3
  · exact cut_u3_24_1_4
  · exact cut_u3_24_1_5
  · exact cut_u3_24_1_6
  · exact cut_u3_24_1_7
  · exact cut_u3_24_1_8
  · exact cut_u3_24_1_9
  · exact cut_u3_24_1_10
  · exact cut_u3_24_1_11
  · exact cut_u3_24_1_12
  · exact cut_u3_24_1_13
  · exact cut_u3_24_1_14

theorem cycle_high_false_u3_24 : highRunU3 24 = false := by
  apply complete_highCutU3 6
  intro i hi
  rw [highU3Count24] at hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases_i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 <;> subst i
  · exact cut_high_u3_24_0
  · exact cut_high_u3_24_1
  · exact cut_high_u3_24_2
  · exact cut_high_u3_24_3
  · exact cut_high_u3_24_4
  · exact cut_high_u3_24_5
  · exact cut_high_u3_24_6
  · exact cut_high_u3_24_7
  · exact cut_high_u3_24_8
  · exact cut_high_u3_24_9
  · exact cut_high_u3_24_10
  · exact cut_high_u3_24_11
  · exact cut_high_u3_24_12
  · exact cut_high_u3_24_13
  · exact cut_high_u3_24_14
  · exact cut_high_u3_24_15

theorem normalized_24_3_9_excluded (H E : List Mask) : ¬DataU3W9 24 H E :=
  exclude_DataU3W9_cycle (lowRun_false_from_ownerU3 (m := 24) (Or.inl rfl) cycle_closedOwner_u3_24)
    cycle_high_false_u3_24

#print axioms cycle_closedOwner_u3_24
#print axioms cycle_high_false_u3_24
#print axioms normalized_24_3_9_excluded
end ShanDenseSearch
