import ShanDenseFano2449Leaf00
import ShanDenseFano2449Leaf01
import ShanDenseFano2449Leaf02
import ShanDenseFano2449Leaf03
import ShanDenseFano2449Leaf04
import ShanDenseFano2449Leaf05
import ShanDenseFano2449Leaf06
import ShanDenseFano2449Leaf07
import ShanDenseFano2449Leaf08
import ShanDenseFano2449Leaf09
import ShanDenseFano2449Leaf10
import ShanDenseFano2449Leaf11
import ShanDenseFano2449Leaf12
import ShanDenseFano2449Leaf13
import ShanDenseFano2449Leaf14
import ShanDenseFano2449Leaf15
import ShanDenseFano2449Leaf16
import ShanDenseFano2449Leaf17
import ShanDenseFano2449Leaf18
import ShanDenseFano2449Leaf19
import ShanDenseFano2449Leaf20
import ShanDenseFano2449Leaf21
import ShanDenseFano2449Leaf22
import ShanDenseFano2449Leaf23
import ShanDenseFano2449Leaf24
namespace ShanDenseSearch

theorem all_canon2449Leaves : ∀ i < (canonCut2449 3).length,
    cutAt 4 (canonCut2449 3) i = false := by
  intro i hi
  rw [canonCut2449_len3] at hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases cases_i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 <;> subst i
  · exact canon2449Leaf0
  · exact canon2449Leaf1
  · exact canon2449Leaf2
  · exact canon2449Leaf3
  · exact canon2449Leaf4
  · exact canon2449Leaf5
  · exact canon2449Leaf6
  · exact canon2449Leaf7
  · exact canon2449Leaf8
  · exact canon2449Leaf9
  · exact canon2449Leaf10
  · exact canon2449Leaf11
  · exact canon2449Leaf12
  · exact canon2449Leaf13
  · exact canon2449Leaf14
  · exact canon2449Leaf15
  · exact canon2449Leaf16
  · exact canon2449Leaf17
  · exact canon2449Leaf18
  · exact canon2449Leaf19
  · exact canon2449Leaf20
  · exact canon2449Leaf21
  · exact canon2449Leaf22
  · exact canon2449Leaf23
  · exact canon2449Leaf24

theorem rowCanon2449_false : rowCanon2449 = false :=
  complete_canonCut2449 3 all_canon2449Leaves

theorem normalized2449_excluded (H E : List Mask) : ¬ Data2449 H E :=
  exclude_Data2449 rowCanon2449_false

#print axioms all_canon2449Leaves
#print axioms rowCanon2449_false
#print axioms normalized2449_excluded
end ShanDenseSearch
