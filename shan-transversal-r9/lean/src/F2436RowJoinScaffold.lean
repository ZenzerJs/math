import ShanDenseFanoU3W6

namespace ShanDenseSearch

theorem exact_w2436_repsW6 : repsW6 = [[1536, 2560, 4608], [1536, 2560, 6144], [1536, 2560, 8704], [1536, 2560, 9216], [1536, 2560, 10240], [1536, 4608, 6144], [1536, 4608, 8448], [1536, 4608, 10240], [1536, 6144, 8448], [1536, 6144, 8704], [1536, 6144, 9216], [1536, 6144, 10240], [1536, 8704, 9216], [1536, 8704, 10240], [2560, 6144, 9216], [2560, 8704, 10240], [6144, 9216, 10240]] := by decide +kernel

theorem w2436_all_reps_closed_of_entries
    (h0 : cutEval 4 (canonStateU3W6 24 [1536, 2560, 4608]) = false)
    (h1 : cutEval 4 (canonStateU3W6 24 [1536, 2560, 6144]) = false)
    (h2 : cutEval 4 (canonStateU3W6 24 [1536, 2560, 8704]) = false)
    (h3 : cutEval 4 (canonStateU3W6 24 [1536, 2560, 9216]) = false)
    (h4 : cutEval 4 (canonStateU3W6 24 [1536, 2560, 10240]) = false)
    (h5 : cutEval 4 (canonStateU3W6 24 [1536, 4608, 6144]) = false)
    (h6 : cutEval 4 (canonStateU3W6 24 [1536, 4608, 8448]) = false)
    (h7 : cutEval 4 (canonStateU3W6 24 [1536, 4608, 10240]) = false)
    (h8 : cutEval 4 (canonStateU3W6 24 [1536, 6144, 8448]) = false)
    (h9 : cutEval 4 (canonStateU3W6 24 [1536, 6144, 8704]) = false)
    (h10 : cutEval 4 (canonStateU3W6 24 [1536, 6144, 9216]) = false)
    (h11 : cutEval 4 (canonStateU3W6 24 [1536, 6144, 10240]) = false)
    (h12 : cutEval 4 (canonStateU3W6 24 [1536, 8704, 9216]) = false)
    (h13 : cutEval 4 (canonStateU3W6 24 [1536, 8704, 10240]) = false)
    (h14 : cutEval 4 (canonStateU3W6 24 [2560, 6144, 9216]) = false)
    (h15 : cutEval 4 (canonStateU3W6 24 [2560, 8704, 10240]) = false)
    (h16 : cutEval 4 (canonStateU3W6 24 [6144, 9216, 10240]) = false) :
    ∀ rep ∈ repsW6, cutEval 4 (canonStateU3W6 24 rep) = false := by
  intro rep h
  rw [exact_w2436_repsW6] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact h0
  · rw [h]
    exact h1
  · rw [h]
    exact h2
  · rw [h]
    exact h3
  · rw [h]
    exact h4
  · rw [h]
    exact h5
  · rw [h]
    exact h6
  · rw [h]
    exact h7
  · rw [h]
    exact h8
  · rw [h]
    exact h9
  · rw [h]
    exact h10
  · rw [h]
    exact h11
  · rw [h]
    exact h12
  · rw [h]
    exact h13
  · rw [h]
    exact h14
  · rw [h]
    exact h15
  · rw [h]
    exact h16

#print axioms w2436_all_reps_closed_of_entries
end ShanDenseSearch
