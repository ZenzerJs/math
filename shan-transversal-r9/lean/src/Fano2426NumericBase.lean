import Fano2426Compact
import Fano2526FastAdapter

namespace ShanDenseSearch.Fano2426Numeric
open ShanDenseSemantics Fano13 Fano12 Fano2424.DAG

/-- Generic bridge: a checked empty owner-assignment contradiction proves the
    exact Fano12 physical domain obligation, preserving Coherent 4. -/
theorem physical_of_empty_dead {R S : List Mask} {q : Nat}
    (dead : ∀ {G : List Mask}, Coherent 4 G → Fano2424.seed ⊆ G →
      H7 (block R S) G → Dead (block R S) G q)
    (empty : q = 0) : DomainExcluded R S := by
  intro G coh sub hits
  have sub' : Fano2424.seed ⊆ G := by
    simpa only [Fano2526.compact_seed_eq] using sub
  exact noFull_of_zero (m := fun _ : Nat => q) (i := 0)
    (dead coh sub' (Fano2526.h7_physical hits)) empty

#print axioms physical_of_empty_dead
end ShanDenseSearch.Fano2426Numeric
