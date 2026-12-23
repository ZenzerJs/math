import FourTripleAnchorProfiles
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49
local notation "QR" => b51Priv% ShanLoFaroSevenChecker.quadruple_of_length_four

theorem unpack_profile {H K : Hypergraph} (hH : H.Valid) {a x y z w : Nat}
    (h : ((H.star a).map (twoHits K)).Perm [x,y,z,w]) :
    ∃ e f g j, e∈H.star a ∧ f∈H.star a ∧ g∈H.star a ∧ j∈H.star a ∧
      ([e,f,g,j] : List (List Nat)).Nodup ∧ twoHits K e=x ∧ twoHits K f=y ∧
      twoHits K g=z ∧ twoHits K j=w := by
  obtain ⟨L,hL,hc⟩ := permute_labels_for_word _ _ _ h
  have h4 : L.length=4 := by simpa using congrArg List.length hc
  obtain ⟨e,f,g,j,hs⟩ := QR L h4
  rw [hs] at hL hc
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hc
  exact ⟨e,f,g,j,hL.subset (by simp),hL.subset (by simp),hL.subset (by simp),hL.subset (by simp),
    hL.nodup_iff.mpr (List.filter_sublist.nodup hH.2.1),hc⟩

theorem reverse_ends {α : Type} {e f g j : α} (h : [e,f,g,j].Nodup) : [e,j,f,g].Nodup := by
  have h1 := (List.nodup_cons.mp h).1
  have h2 := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
  have h3 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h).2).2).1
  have hef : e≠f := fun s=>h1 (by simp [s])
  have heg : e≠g := fun s=>h1 (by simp [s])
  have hej : e≠j := fun s=>h1 (by simp [s])
  have hfg : f≠g := fun s=>h2 (by simp [s])
  have hfj : f≠j := fun s=>h2 (by simp [s])
  have hgj : g≠j := fun s=>h3 (by simp [s])
  simp [hef,heg,hej,hfg,hfj.symm,hgj.symm]

end ShanRankNineArithmetic.B51Geometry.Four4444
