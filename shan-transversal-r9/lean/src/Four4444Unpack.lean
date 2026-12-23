import Four4444ActualRelabel
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero LooseTransport20
theorem unpack {H K : Hypergraph} (hH : H.Valid) {a : Nat} {V : List (List Nat)}
    {t s u v : Nat} (h : (reorderedCodes H K a V).Perm [t,s,u,v]) :
    ∃ e j f g, e∈H.star a ∧ j∈H.star a ∧ f∈H.star a ∧ g∈H.star a ∧
      ([e,j,f,g] : List (List Nat)).Nodup ∧
      looseAuditLabelSetMask V (physicalHoleList K e)=t ∧
      looseAuditLabelSetMask V (physicalHoleList K j)=s ∧
      looseAuditLabelSetMask V (physicalHoleList K f)=u ∧
      looseAuditLabelSetMask V (physicalHoleList K g)=v := by
  obtain ⟨L,hL,hCodes⟩ := permute_labels_for_word _ _ _ h
  have h4 : L.length=4 := by simpa using congrArg List.length hCodes
  rcases List.exists_cons_of_length_eq_add_one (n:=3) h4 with ⟨e,ls,rfl⟩
  have h3 : ls.length=3 := by simpa using h4
  rcases List.exists_cons_of_length_eq_add_one (n:=2) h3 with ⟨j,ls',rfl⟩
  have h2 : ls'.length=2 := by simpa using h3
  rcases List.exists_cons_of_length_eq_add_one (n:=1) h2 with ⟨f,ls'',rfl⟩
  have h1 : ls''.length=1 := by simpa using h2
  rcases List.exists_cons_of_length_eq_add_one (n:=0) h1 with ⟨g,tail,rfl⟩
  have ht : tail=[] := by simpa using h1
  subst tail
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hCodes
  have hN : (H.star a).Nodup := List.filter_sublist.nodup hH.2.1
  refine ⟨e,j,f,g,hL.subset (by simp),hL.subset (by simp),hL.subset (by simp),hL.subset (by simp),hL.nodup_iff.mpr hN,hCodes⟩

end ShanRankNineArithmetic.B51Geometry.Four4444
