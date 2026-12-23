import Four4444C3X9X20X33P0
import Four4444C3X9X20X33P1
import Four4444C3X9X20X33P2
import Four4444C3X9X20X33P3
import Four4444C3X9X20X33P4
import Four4444C3X9X20X33P5
import Four4444C3X9X20X33P6
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
open ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck B51Zero
open ShanRankNineArithmetic.B51Geometry.LooseTransport20 (domain looseApart)
theorem allChecked : prefixBasis.all (checkFirst4 33 3 9)=true := by
  change [sc0,sc1,sc2,sc3,sc4,sc5,sc6].all (checkFirst4 33 3 9)=true
  simp only [List.all_cons,List.all_nil,q0ok,q1ok,q2ok,q3ok,q4ok,q5ok,q6ok,Bool.and_self]
open ShanRankNineArithmetic ShanRankNineArithmetic.LoFaroGeometry ShanRankNineArithmetic.B50Common ShanRankNineArithmetic.B51Geometry
theorem excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e j f g : List Nat} (he : e∈H.star a) (hj : j∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMask : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm cm)
    (het : looseAuditLabelSetMask U (physicalHoleList (clear H Q) e)=33)
    (hjs : looseAuditLabelSetMask U (physicalHoleList (clear H Q) j)=20)
    (hfu : looseAuditLabelSetMask U (physicalHoleList (clear H Q) f)=3)
    (hgv : looseAuditLabelSetMask U (physicalHoleList (clear H Q) g)=9) : False :=
  physical_common_4444_at_inert_first hH ht hm hQ hQ4 ha he hf hg hj hN hU hMask prefixBasis
    het hjs hfu hgv (by decide +kernel) (by decide) coverage allChecked
#print axioms excluded
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck.C3X9X20X33
