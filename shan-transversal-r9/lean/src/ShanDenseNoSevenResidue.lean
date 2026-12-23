import ShanDenseFanoGraphObstruction
import ShanDenseFanoGraphExtraction

namespace ShanDenseSemantics
namespace FanoGraph

theorem plain_len_two {α : Type} {L : List α} (h : L.length = 2) :
    ∃ a b, L = [a,b] := by
  cases L with
  | nil => simp at h
  | cons a L =>
      cases L with
      | nil => simp at h
      | cons b L =>
          have hL : L.length = 0 := by
            simp only [List.length_cons] at h
            omega
          exact ⟨a,b,by rw [List.length_eq_zero_iff.mp hL]⟩

theorem plain_len_three {α : Type} {L : List α} (h : L.length = 3) :
    ∃ a b c, L = [a,b,c] := by
  cases L with
  | nil => simp at h
  | cons a L =>
      have hL : L.length = 2 := by simp only [List.length_cons] at h; omega
      obtain ⟨b,c,h⟩ := plain_len_two hL
      exact ⟨a,b,c,by rw [h]⟩

theorem sorted_triangle_edges_nodup : ∀ a b c : Vertex, a.val < b.val → b.val < c.val →
    (triangleEdgeList (a,b,c)).Nodup := by decide +kernel

theorem exterior_line_gives_triangle {H F : List Mask} (D : ResidualFano F)
    (htr : ∀ t ∈ H, triple t) {e : Mask} (he : e ∈ fanoExterior H F) :
    ∃ t ∈ sevenTriangles, (triangleEdgeList t).Nodup ∧
      ∀ a ∈ triangleEdgeList t, bit e (outsideAt D (endpoints a).1) ∧ bit e (outsideAt D (endpoints a).2) := by
  obtain ⟨heH,heN⟩ := List.mem_filter.mp he
  have heLen := beq_iff_eq.mp heN
  have hL := fano_mask_point_partition F e
  rw [heLen,(htr e heH).2,Nat.zero_add] at hL
  obtain ⟨p,q,r,hP⟩ := plain_len_three hL
  have hp : p ∈ fanoOutside F e := by rw [hP]; simp
  have hq : q ∈ fanoOutside F e := by rw [hP]; simp
  have hr : r ∈ fanoOutside F e := by rw [hP]; simp
  obtain ⟨hpE,hpF⟩ := fanoOutside_mem.mp hp
  obtain ⟨hqE,hqF⟩ := fanoOutside_mem.mp hq
  obtain ⟨hrE,hrF⟩ := fanoOutside_mem.mp hr
  let p' := outsideIndex D p
  let q' := outsideIndex D q
  let r' := outsideIndex D r
  have hp' : outsideAt D p' = p := outside_index_inverse D (fanoOutsideLabels_mem.mpr hpF)
  have hq' : outsideAt D q' = q := outside_index_inverse D (fanoOutsideLabels_mem.mpr hqF)
  have hr' : outsideAt D r' = r := outside_index_inverse D (fanoOutsideLabels_mem.mpr hrF)
  have hSort := fanoOut_sorted F e
  rw [hP] at hSort
  obtain ⟨hOld₁,hOld₂⟩ := List.pairwise_cons.mp hSort
  have hPQ := outsideIndex_lt D (fanoOutsideLabels_mem.mpr hpF) (fanoOutsideLabels_mem.mpr hqF) (hOld₁ q (by simp))
  have hQR := outsideIndex_lt D (fanoOutsideLabels_mem.mpr hqF) (fanoOutsideLabels_mem.mpr hrF)
    ((List.pairwise_cons.mp hOld₂).1 r (by simp))
  have hPR := Nat.lt_trans hPQ hQR
  refine ⟨(p',q',r'),sorted_tri_in_table hPQ hQR,sorted_triangle_edges_nodup p' q' r' hPQ hQR,?_⟩
  intro a ha
  simp only [triangleEdgeList,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rw [lookup_exact p' q' hPQ]
    change bit e (outsideAt D p') ∧ bit e (outsideAt D q')
    rw [hp',hq']
    exact ⟨hpE,hqE⟩
  · rw [lookup_exact p' r' hPR]
    change bit e (outsideAt D p') ∧ bit e (outsideAt D r')
    rw [hp',hr']
    exact ⟨hpE,hrE⟩
  · rw [lookup_exact q' r' hQR]
    change bit e (outsideAt D q') ∧ bit e (outsideAt D r')
    rw [hq',hr']
    exact ⟨hqE,hrE⟩

theorem exterior_pair_missing {H F : List Mask} (D : ResidualFano F) (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) {t : Mask} (ht : t ∈ fanoExterior H F) {a : Edge}
    (hP : bit t (outsideAt D (endpoints a).1)) (hQ : bit t (outsideAt D (endpoints a).2)) :
    a ∈ missingEdges (fanoGraph D H) := by
  apply missingEdges_mem.mpr
  intro ha
  obtain ⟨e,he,heq⟩ := List.mem_map.mp ha
  have heP' : incident (endpoints a).1 (crossingIndex D e) = true := by rw [heq]; simp [incident]
  have heQ' : incident (endpoints a).2 (crossingIndex D e) = true := by rw [heq]; simp [incident]
  have heP := (crossingIndex_incident D htr he _).mp heP'
  have heQ := (crossingIndex_incident D htr he _).mp heQ'
  have hne : outsideAt D (endpoints a).1 ≠ outsideAt D (endpoints a).2 := by
    intro h
    have hN : (fanoOutsideLabels F).Nodup := (List.nodup_finRange 14).filter _
    have hv := hN.getElem_inj.mp h
    have hl := endpoints_up a
    omega
  have heq' := coincident_centred_edges_unique hl hne (List.mem_filter.mp ht).1
    (List.mem_filter.mp he).1 hP heP hQ heQ
  subst t
  have hA := beq_iff_eq.mp (List.mem_filter.mp he).2
  have hB := beq_iff_eq.mp (List.mem_filter.mp ht).2
  omega

theorem fanoGraph_fifteen_missing_two_triangles {H F : List Mask} (D : ResidualFano F)
    (hFH : F ⊆ H) (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup)
    (hm : 24 ≤ H.length) (h15 : (fanoGraph D H).length = 15) :
    ∃ s ∈ sevenTriangles, ∃ t ∈ sevenTriangles,
      (missingEdges (fanoGraph D H)).Perm (triangleEdgeList s ++ triangleEdgeList t) := by
  have hC := fano_cross_exterior_partition D hFH hl hN
  have hP := fano_pair_capacity D htr hl hN
  have hA : (fanoCrossing H F).length = 15 := by
    simpa [fanoGraph] using h15
  rw [D.length_eq,hA] at hC
  rw [hA] at hP
  have hB : (fanoExterior H F).length = 2 := by omega
  obtain ⟨e,f,heF⟩ := plain_len_two hB
  have he : e ∈ fanoExterior H F := by rw [heF]; simp
  have hf : f ∈ fanoExterior H F := by rw [heF]; simp
  have hef : e ≠ f := by
    have hn : (fanoExterior H F).Nodup := hN.filter _
    rw [heF] at hn
    exact (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
  obtain ⟨s,hs,hsN,hsE⟩ := exterior_line_gives_triangle D htr he
  obtain ⟨t,ht,htN,htE⟩ := exterior_line_gives_triangle D htr hf
  have hBnodup : (triangleEdgeList s ++ triangleEdgeList t).Nodup := by
    apply no_dup_append_of_neq hsN htN
    intro a ha b hb hab
    subst b
    obtain ⟨hp,hq⟩ := hsE a ha
    obtain ⟨hp',hq'⟩ := htE a hb
    have hne : outsideAt D (endpoints a).1 ≠ outsideAt D (endpoints a).2 := by
      intro h
      have hn : (fanoOutsideLabels F).Nodup := (List.nodup_finRange 14).filter _
      have hv := hn.getElem_inj.mp h
      have hl := endpoints_up a
      omega
    exact hef (coincident_centred_edges_unique hl hne (List.mem_filter.mp he).1
      (List.mem_filter.mp hf).1 hp hp' hq hq')
  have hSub : triangleEdgeList s ++ triangleEdgeList t ⊆ missingEdges (fanoGraph D H) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact exterior_pair_missing D htr hl he (hsE a ha).1 (hsE a ha).2
    · exact exterior_pair_missing D htr hl hf (htE a ha).1 (htE a ha).2
  have hn : (fanoGraph D H).Nodup := nodup_map_of_injOn (hN.filter _)
    (fun _ hx _ hy => crossingIndex_unique D htr hl hx hy)
  have hu := (graph_complement_identities hn).1
  have hLen : (missingEdges (fanoGraph D H)).length = 6 := by omega
  have hp : (triangleEdgeList s ++ triangleEdgeList t).Perm (missingEdges (fanoGraph D H)) := by
    apply list_perm_of_nodup_subset_length hBnodup (missing_nodup _) hSub
    rw [hLen]
    rfl
  exact ⟨s,hs,t,ht,hp.symm⟩

theorem no_seven_residue {H : List Mask} {a b : Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) (hn : ¬HasFour H)
    (hm : 24 ≤ H.length) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≠ 7 := by
  intro h7
  let F := residue H a b
  have D : ResidualFano F := seven_residue_has_design htr hl hN hn ha hb hab h7
  have hFH : F ⊆ H := fun t ht => (mem_residue.mp ht).1
  have P := fanoGraph_extract D hFH htr hl hN hn
  have hall := fanoGraph_active_seven D hFH htr hl hN hMin
  have hMinG : 15 ≤ (fanoGraph D H).length := by
    rw [fanoGraph,List.length_map]
    exact (fano_15cross_min D hFH htr hl hN hm).1
  exact fanoGraph_dense_impossible D P hMinG hall (fanoGraph_fifteen_missing_two_triangles D hFH htr hl hN hm)

theorem residue_length_le_six {H : List Mask} {a b : Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) (hn : ¬HasFour H)
    (hm : 24 ≤ H.length) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 6 := by
  have h₁ := residue_length_le_seven htr hl hN hn ha hb hab
  have h₂ := no_seven_residue htr hl hN hMin hn hm ha hb hab
  omega

#print axioms fanoGraph_fifteen_missing_two_triangles
#print axioms no_seven_residue
#print axioms residue_length_le_six
end FanoGraph
end ShanDenseSemantics
