import PaschDoneUnified
import PaschRestUnified
namespace ShanDenseSemantics.PaschRowsRestJoin
open ShanDenseSearch
theorem exclude_geometry {H : List Mask} (hm : H.length = 24 ∨ H.length = 25)
    (hpattern : PaschFourPattern H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) : False :=
  bb_exclude_relabelled done_all rest_all hm hpattern hn htr hlin hno hcap hdeg
#print axioms exclude_geometry
end ShanDenseSemantics.PaschRowsRestJoin
