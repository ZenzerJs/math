import PaschV17RepAudit
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open ShanDenseSearch
def quotaSearch (after : List Mask → Bool) : List (List Mask) → Nat → List Mask → Bool
  | [], n, old => n == 0 && after old
  | o::rest, n, old =>
    if n > rest.length+1 then false
    else quotaSearch after rest n old ||
      ((n != 0) && o.any (fun t => admissible 4 old t && quotaSearch after rest (n-1) (t::old)))

end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
