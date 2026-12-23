import FanoDiagonalCensus
namespace ShanDenseSemantics.Dense14Replay22
open FanoDiagonalCensus

/-- A name-independent six-row adapter; each input is the literal physical
    unnormalized-to-source row exclusion. No exact-five certificate appears. -/
theorem six_of_three_and_three
    (r2424 : RowOff 24 4) (r2425 : RowOff 24 5) (r2526 : RowOff 25 6)
    (modern : ∀ m w : Nat, (m,w) ∈ ([(24,6),(24,7),(25,7)] : List (Nat × Nat)) →
      RowOff m w) : ∀ m w : Nat, (m,w) ∈ six → RowOff m w := by
  intro m w h
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · cases h; exact @r2424
  · cases h; exact @r2425
  · cases h; exact @modern 24 6 (by decide +kernel)
  · cases h; exact @modern 24 7 (by decide +kernel)
  · cases h; exact @r2526
  · cases h; exact @modern 25 7 (by decide +kernel)

#print six_of_three_and_three
#print axioms six_of_three_and_three
end ShanDenseSemantics.Dense14Replay22
