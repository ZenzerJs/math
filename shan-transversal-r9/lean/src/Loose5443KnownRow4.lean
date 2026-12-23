import Loose5443RowDispatch
import Loose5443Inert
import Loose5443R15948P0
import Loose5443R15948P3
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open OML.Loose5443
theorem rowphysical4 : RowPhysical [15,9,48] := by
  intro H hH ht hm Q hQ hQ4 a ha e f g j he h5e hf hg hj hN U hU hmU hc
  apply physical_loose_5443_at_inert_short hH ht hm hQ hQ4 ha he h5e hf hg hj hN hU hmU hc
    (by decide +kernel) (by decide +kernel) cover15
  have hh : inertBasis 15 = [R15948P0.sc,R15948P3.sc] := by decide +kernel
  rw [hh]; simp only [List.all_cons,List.all_nil,R15948P0.short_prefix,R15948P3.short_prefix,Bool.and_self]
#print axioms rowphysical4
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
