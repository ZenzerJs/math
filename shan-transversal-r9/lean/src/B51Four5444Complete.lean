import B51Four5444Descriptor144
import B51Four5444Descriptor26
import B51Four5444Descriptor34
import B51Four5444Descriptor50
set_option autoImplicit false

namespace B51Zero
theorem all_5444_pinned_rows (R : List Nat) (hR : R ∈ canonical5444) : Pinned5444Rows R := by
  simp only [canonical5444, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl
  · exact fun _ h => numeric_5444_b18_cert h
  · exact fun _ h => numeric_5444_b144_cert h
  · exact fun _ h => numeric_5444_b26near_cert h
  · exact fun _ h => numeric_5444_b34near_cert h
  · exact fun _ h => numeric_5444_b50near_cert h
#print axioms all_5444_pinned_rows
end B51Zero

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem lift_free_5444_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0) : False := by
  exact lift_free_5444_cover_from_rows B51Zero.all_5444_pinned_rows
    hH ht hm hQ hQ4 h2 ha he hf hg hd hN h5e h4f h4g h4d hFree
#print axioms lift_free_5444_checked
end ShanRankNineArithmetic.B51Geometry
