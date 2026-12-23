import CaroYusterExact

open CaroYuster

-- A separate elaboration against explicit propositions, with no extra proof inputs.
example (k r n : Nat) (hk : r + 1 ≤ k) (hr : 2 ≤ r) (hn : r ≤ n) :
    (∀ a b, z k r a b → a * (r + 1) ≤ b * r) ∧
    z k r (n - (r * f n k r + r * k * 2^k)) n ∧
    (∀ a b, z k r a b → b * (r * f n k r) + a * n ≤ b * (n + r * B k k)) :=
  bounded_error hk hr hn

example (k r : Nat) (hk : r + 1 ≤ k) (hr : 2 ≤ r) :
    ∃ P D N : Nat, 0 < P ∧ 0 < D ∧ r ≤ N ∧
      ∀ n, N ≤ n → f (n + P) k r = f n k r + D :=
  periodicity hk hr

example (k r N P D : Nat) (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ N) (hp : 0 < P)
    (period : ∀ n, N ≤ n → f (n + P) k r = f n k r + D) :
    r * D ≤ P ∧ (∀ a b, z k r a b ↔ 0 < b ∧ a * P ≤ b * (P - r * D)) :=
  exact_slope hk hr hn hp period

example (k r : Nat) (hk : r + 1 ≤ k) (hr : 2 ≤ r) :
    ∃ P D N : Nat, 0 < P ∧ 0 < D ∧ r ≤ N ∧
      (∀ n, N ≤ n → f (n + P) k r = f n k r + D) ∧
      r * D ≤ P ∧ (∀ a b, z k r a b ↔ 0 < b ∧ a * P ≤ b * (P - r * D)) :=
  periodicity_with_slope hk hr

#check @CaroYuster.bounded_error
#check @CaroYuster.periodicity
#check @CaroYuster.exact_slope
#check @CaroYuster.periodicity_with_slope

#print axioms CaroYuster.bounded_error
#print axioms CaroYuster.periodicity
#print axioms CaroYuster.exact_slope
#print axioms CaroYuster.periodicity_with_slope
