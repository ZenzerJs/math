import Loose5443Inert
import Loose5443R15X17X40P0
import Loose5443R15X17X40P3
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
theorem actual_descriptor_15_17_40_excluded
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose)
    (hcode : looseAuditHoleCodes (clear H Q) U j f g=[15,17,40]) : False := by
  exact physical_loose_5443_at_inert_short hH ht hm hQ hQ4 ha he h5e hf hg hj hN hU hMaskU hcode
    (by decide +kernel) (by decide +kernel) cover15 (by
      change ([R15X17X40P0.sc,R15X17X40P3.sc] : List (List Nat)).all (checkS 17 40) = true
      simp only [List.all_cons,List.all_nil,R15X17X40P0.short_prefix,R15X17X40P3.short_prefix,Bool.and_self])
#print axioms actual_descriptor_15_17_40_excluded
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
