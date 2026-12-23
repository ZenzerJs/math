import PaschU3OneOwnerRemain
import U3Exclude003
namespace ShanDenseSemantics.PaschU3W3V14
open ShanDenseSearch PaschU3Norm

/-- Full physical exclusion of the u=3, w=3, v=14 Pasch profile at m=24. -/
theorem bb_u3_w3_v14_excluded {H D E : List Mask}
    (h : BBPhysical 24 3 3 14 H D E) : False := by
  obtain ⟨K,E',hp,ho⟩ := PaschU3OneOwnerRemain.reduce_24_3_3_14_to_003 h
  exact PaschU3Pivot.exclude003 hp (by simpa only [show PaschU3Pivot.f003 = owners 3 by decide +kernel] using ho)

#print axioms bb_u3_w3_v14_excluded
end ShanDenseSemantics.PaschU3W3V14
