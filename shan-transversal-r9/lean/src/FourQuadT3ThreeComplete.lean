import FourTriplePreviousOnly
import FourTripleBoth5533
import FourTripleBoth5443
import FourTripleBoth5543
import FourTripleBoth5444
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
/-- Original four-star obstruction for the complete residual triple count three.
    There is no finite-table, distinguished-anchor or model premise. -/
theorem exclude_four_quad_t3_three_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) : False := by
  exact all_of_previous hH ht hm hd hQ hQ4 h3
    (fun _ ha hf h=>model5533 hH ht hm hQ hQ4 ha hf h3 h)
    (fun _ ha hf h=>model5443 hH ht hm hQ hQ4 ha hf h3 h)
    (fun _ ha hf h=>model5543 hH ht hm hQ hQ4 ha hf h3 h)
    (fun _ ha hf h=>model5444 hH ht hm hQ hQ4 ha hf h3 h)
#print axioms exclude_four_quad_t3_three_checked
end ShanRankNineArithmetic.B51Geometry.Four4444
