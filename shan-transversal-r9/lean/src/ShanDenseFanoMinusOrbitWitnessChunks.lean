import ShanDenseFanoMinusOrbitWitnessData

namespace ShanDenseSemantics.FanoMinus
theorem all_from_35_chunks (L : List Bool) (n : Nat) (hLen : L.length ≤ 35*n)
    (h : ∀ k < n, ((L.drop (35*k)).take 35).all id = true) : L.all id = true := by
  induction n generalizing L with
  | zero =>
      have he : L=[] := List.length_eq_zero_iff.mp (by omega)
      simp [he]
  | succ n ih =>
      have hHead : (L.take 35).all id = true := by simpa using h 0 (by omega)
      have hTailLen : (L.drop 35).length ≤ 35*n := by
        rw [List.length_drop]
        omega
      have hTail : (L.drop 35).all id = true := by
        apply ih _ hTailLen
        intro j hj
        rw [List.drop_drop,show 35+35*j = 35*(j+1) by omega]
        exact h (j+1) (by omega)
      have he := congrArg (fun X : List Bool => X.all id) (List.take_append_drop 35 L)
      rw [List.all_append,hHead,hTail] at he
      exact he.symm
#print axioms all_from_35_chunks
end ShanDenseSemantics.FanoMinus
