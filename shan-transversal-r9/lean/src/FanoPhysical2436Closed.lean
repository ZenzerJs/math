import F2436Join
import FanoPhysical2436Adapter

namespace ShanDenseSemantics

theorem exclude_physical_24_3_6 (H E : List Mask) : ¬ FanoSemanticRow 24 3 6 H E :=
  exclude_physical_24_3_6_of_normalized ShanDenseSearch.normalized_24_3_6_excluded H E

#print axioms exclude_physical_24_3_6

end ShanDenseSemantics
