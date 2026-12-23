import W273Strong
import W273Owners
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch
/-- This physical bound simultaneously rules out the normalized F-pair in
both remaining w=2 profiles, regardless of the total number m of edges. -/
theorem physical_cap_of_mem {m v : Nat} {H E : List Mask}
    (h : BBPhysical m 3 2 v H [73] E) (h1 : 3073 ∈ H) (h2 : 4616 ∈ H) : v ≤ 14 :=
  physical_cap h (exactF h h1 h2)
#print axioms physical_cap_of_mem
end ShanDenseSemantics.PaschW273Cert15
