import B51ThreeCommon5443HoleConstraints
import B51ThreeCommon5443D303365Physical
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon

theorem actual_common_5443_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples) : False := by

  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have hN' : ([j,f,g] : List (List Nat)).Nodup := by simp [hfj.symm,hgj.symm,hfg]
  obtain ⟨s,u,v,hCode,hs,hu,hv,hAd⟩ :=
    actual_common_5443_hole_constraints hH ht hm hQ hQ4 ha hf hg hj hN' h4f h4g h3j hFree hU hMaskU
  have hOrbit : physical5443HoleCodes (clear H Q) U j f g∈common5443Orbits := by
    rw [hCode]
    exact common5443_masks_exhaustive hs hu hv hAd
  simp only [common5443Orbits,List.mem_append,or_assoc] at hOrbit
  rcases hOrbit with hh0|hh1|hh2|hh3|hh4|hh5|hh6|hh7|hh8|hh9|hh10|hh11
  · exact actual_common_5443_descriptor_30_33_65_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh0
  · exact actual_common_5443_descriptor_15_17_96_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh1
  · exact actual_common_5443_descriptor_15_96_17_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh2
  · exact actual_common_5443_descriptor_15_17_33_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh3
  · exact actual_common_5443_descriptor_15_33_17_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh4
  · exact actual_common_5443_descriptor_15_33_65_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh5
  · exact actual_common_5443_descriptor_15_33_80_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh6
  · exact actual_common_5443_descriptor_15_48_65_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh7
  · exact actual_common_5443_descriptor_43_5_80_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh8
  · exact actual_common_5443_descriptor_43_20_65_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh9
  · exact actual_common_5443_descriptor_46_17_65_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh10
  · exact actual_common_5443_descriptor_43_5_17_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h4f h4g h3j hFree hU hMaskU hh11

#print axioms actual_common_5443_checked
end ShanRankNineArithmetic.B51Geometry
