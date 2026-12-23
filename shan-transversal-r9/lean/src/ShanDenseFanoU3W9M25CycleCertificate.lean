import ShanDenseFanoU3W9M25O1L00
import ShanDenseFanoU3W9M25O1L01
import ShanDenseFanoU3W9M25O1L02
import ShanDenseFanoU3W9M25O1L03
import ShanDenseFanoU3W9M25O1L04
import ShanDenseFanoU3W9M25O1L05
import ShanDenseFanoU3W9M25O1L06
import ShanDenseFanoU3W9M25O1L07
import ShanDenseFanoU3W9M25O1L08
import ShanDenseFanoU3W9M25O1L09
import ShanDenseFanoU3W9M25O1L10
import ShanDenseFanoU3W9M25O1L11
import ShanDenseFanoU3W9M25O1L12
import ShanDenseFanoU3W9M25O1L13
import ShanDenseFanoU3W9M25O1L14
import ShanDenseFanoU3W9M25HighL00
import ShanDenseFanoU3W9M25HighL01
import ShanDenseFanoU3W9M25HighL02
import ShanDenseFanoU3W9M25HighL03
import ShanDenseFanoU3W9M25HighL04
import ShanDenseFanoU3W9M25HighL05
import ShanDenseFanoU3W9M25HighL06
import ShanDenseFanoU3W9M25HighL07
import ShanDenseFanoU3W9M25HighL08
import ShanDenseFanoU3W9M25HighL09
import ShanDenseFanoU3W9M25HighL10
import ShanDenseFanoU3W9M25HighL11
import ShanDenseFanoU3W9M25HighL12
import ShanDenseFanoU3W9M25HighL13
import ShanDenseFanoU3W9M25HighL14
import ShanDenseFanoU3W9M25HighL15
namespace ShanDenseSearch

theorem cycle_closedOwner_u3_25 : cutAt 4 (canonCutU3W9 25 1) 1 = false := by
  apply complete_ownerCutU3W9 2
  intro i hi
  rw [u3ownerCount_25_1] at hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases_i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 <;> subst i
  · exact cut_u3_25_1_0
  · exact cut_u3_25_1_1
  · exact cut_u3_25_1_2
  · exact cut_u3_25_1_3
  · exact cut_u3_25_1_4
  · exact cut_u3_25_1_5
  · exact cut_u3_25_1_6
  · exact cut_u3_25_1_7
  · exact cut_u3_25_1_8
  · exact cut_u3_25_1_9
  · exact cut_u3_25_1_10
  · exact cut_u3_25_1_11
  · exact cut_u3_25_1_12
  · exact cut_u3_25_1_13
  · exact cut_u3_25_1_14

theorem cycle_high_false_u3_25 : highRunU3 25 = false := by
  apply complete_highCutU3 6
  intro i hi
  rw [highU3Count25] at hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases_i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 <;> subst i
  · exact cut_high_u3_25_0
  · exact cut_high_u3_25_1
  · exact cut_high_u3_25_2
  · exact cut_high_u3_25_3
  · exact cut_high_u3_25_4
  · exact cut_high_u3_25_5
  · exact cut_high_u3_25_6
  · exact cut_high_u3_25_7
  · exact cut_high_u3_25_8
  · exact cut_high_u3_25_9
  · exact cut_high_u3_25_10
  · exact cut_high_u3_25_11
  · exact cut_high_u3_25_12
  · exact cut_high_u3_25_13
  · exact cut_high_u3_25_14
  · exact cut_high_u3_25_15

theorem normalized_25_3_9_excluded (H E : List Mask) : ¬DataU3W9 25 H E :=
  exclude_DataU3W9_cycle (lowRun_false_from_ownerU3 (m := 25) (Or.inr rfl) cycle_closedOwner_u3_25)
    cycle_high_false_u3_25

#print axioms cycle_closedOwner_u3_25
#print axioms cycle_high_false_u3_25
#print axioms normalized_25_3_9_excluded
end ShanDenseSearch
