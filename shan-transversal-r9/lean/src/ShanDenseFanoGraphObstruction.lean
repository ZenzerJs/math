import ShanDenseFanoGraphMoments

namespace ShanDenseSemantics
namespace FanoGraph

abbrev Tri7 := Vertex × Vertex × Vertex

def triangleEdgeList (t : Tri7) : List Edge :=
  [edgeLookup t.1 t.2.1,edgeLookup t.1 t.2.2,edgeLookup t.2.1 t.2.2]

def sevenTriangles : List Tri7 :=
  (List.finRange 7).flatMap fun p => (List.finRange 7).flatMap fun q =>
    ((List.finRange 7).filter (fun r => decide (p.val < q.val ∧ q.val < r.val))).map (fun r => (p,q,r))

theorem sorted_tri_in_table {p q r : Vertex} (h₁ : p.val < q.val) (h₂ : q.val < r.val) :
    (p,q,r) ∈ sevenTriangles :=
  List.mem_flatMap.mpr ⟨p,List.mem_finRange p,List.mem_flatMap.mpr ⟨q,List.mem_finRange q,
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_finRange r,decide_eq_true ⟨h₁,h₂⟩⟩,rfl⟩⟩⟩

def triangleUnionOK (s t : Tri7) : Bool :=
  let M := triangleEdgeList s ++ triangleEdgeList t
  if M.Nodup then
    decide (degreeSquares M ≤ 32) && (List.finRange 7).all (fun v =>
      decide (degree M v ≤ 2) || (List.finRange 21).any (fun a =>
        !M.contains a && incident v a && decide ((rawCut M a).length ≤ 2)))
  else true

private def allTrianglePartners (s : Tri7) : Bool :=
  sevenTriangles.all (triangleUnionOK s)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_0 :
    (sevenTriangles.take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_1 :
    ((sevenTriangles.drop 5).take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_2 :
    ((sevenTriangles.drop 10).take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_3 :
    ((sevenTriangles.drop 15).take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_4 :
    ((sevenTriangles.drop 20).take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_5 :
    ((sevenTriangles.drop 25).take 5).all allTrianglePartners = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem pair_table_chunk_6 :
    ((sevenTriangles.drop 30).take 5).all allTrianglePartners = true := by
  decide +kernel

theorem two_triangles_closed_table :
    sevenTriangles.all (fun s => sevenTriangles.all (triangleUnionOK s)) = true := by
  change sevenTriangles.all allTrianglePartners = true
  have partition : sevenTriangles =
    (sevenTriangles.take 5) ++
    ((sevenTriangles.drop 5).take 5) ++
    ((sevenTriangles.drop 10).take 5) ++
    ((sevenTriangles.drop 15).take 5) ++
    ((sevenTriangles.drop 20).take 5) ++
    ((sevenTriangles.drop 25).take 5) ++
    ((sevenTriangles.drop 30).take 5) := by decide +kernel
  rw [partition]
  simp [List.all_append, pair_table_chunk_0, pair_table_chunk_1, pair_table_chunk_2, pair_table_chunk_3, pair_table_chunk_4, pair_table_chunk_5, pair_table_chunk_6]

theorem two_triangles_have_clean_anchor {s t : Tri7} (hs : s ∈ sevenTriangles) (ht : t ∈ sevenTriangles)
    {M : List Edge} (hM : M = triangleEdgeList s ++ triangleEdgeList t) (hN : M.Nodup) :
    degreeSquares M ≤ 32 ∧ (∀ v, 3 ≤ degree M v →
      ∃ a, a ∉ M ∧ incident v a = true ∧ (rawCut M a).length ≤ 2) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp two_triangles_closed_table s hs) t ht
  unfold triangleUnionOK at hh
  rw [← hM,ite_eq_left hN] at hh
  obtain ⟨hdeg,hcore⟩ := Bool.and_eq_true_iff.mp hh
  refine ⟨of_decide_eq_true hdeg,?_⟩
  intro v hv
  have hh := List.all_eq_true.mp hcore v (List.mem_finRange v)
  rcases Bool.or_eq_true_iff.mp hh with hlt | hAny
  · have h' := of_decide_eq_true hlt
    omega
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hAny
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
    have hi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2
    have hl := (Bool.and_eq_true_iff.mp ha).2
    exact ⟨a,fun ham => Bool.not_eq.mp hn (List.contains_iff_mem.mpr ham),hi,of_decide_eq_true hl⟩

theorem ProperFanoColoring.restrict {F : List Mask} {G E : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) (hn : E.Nodup) (hs : E ⊆ G) : ProperFanoColoring F E color := by
  refine ⟨hn,fun e he => h.active e (hs he),?_,?_⟩
  · intro u e f he hf ha hb hc
    exact h.proper u e f (hs he) (hs hf) ha hb hc
  · intro e f g he hf hg
    exact h.collinear e f g (hs he) (hs hf) (hs hg)

theorem rawCut_perm_of_perm {A B : List Edge} (h : A.Perm B) (e : Edge) :
    (rawCut A e).Perm (rawCut B e) := h.filter _

theorem fanoGraph_dense_impossible {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color)
    (hMin : 15 ≤ G.length)
    (hAll : ∀ p ∈ usedLabels F, ∃ e ∈ G, color e = p)
    (hL15 : G.length = 15 →
      ∃ s ∈ sevenTriangles, ∃ t ∈ sevenTriangles, (missingEdges G).Perm (triangleEdgeList s ++ triangleEdgeList t)) :
    False := by
  by_cases h17 : 17 ≤ G.length
  · let A := G.take 17
    have hAlen : A.length = 17 := by simp [A,Nat.min_eq_left h17]
    have hA : ProperFanoColoring F A color := h.restrict
      ((List.take_sublist 17 G).nodup h.nodup) (List.take_sublist 17 G).subset
    have ha := six_edge_cut_exists D hA (.inr (.inr hAlen)) (fun hbad => False.elim (by omega))
      (fun hbad => False.elim (by omega))
    obtain ⟨e,he,h6⟩ := ha
    obtain ⟨hUp,hEq⟩ := graph_five_vertex_restriction D hA he
    obtain ⟨v,hv,hIso⟩ := hEq (Nat.le_antisymm hUp h6)
    have hl := (graph_complement_identities hA.nodup).1
    exact no_iso_cut_with_five_missing D hA (by omega) hv hIso
  · have hG : G.length = 15 ∨ G.length = 16 := by omega
    have hLocal15 (hG15 : G.length = 15) :
        degreeSquares (missingEdges G) ≤ 32 ∧ (∀ v, 3 ≤ degree (missingEdges G) v →
          ∃ a, a ∈ G ∧ incident v a = true ∧ (rawCut (missingEdges G) a).length ≤ 2) := by
      obtain ⟨s,hs,t,ht,hp⟩ := hL15 hG15
      let M := triangleEdgeList s ++ triangleEdgeList t
      have hP : (missingEdges G).Perm M := hp
      have hn : M.Nodup := hP.nodup_iff.mp (missing_nodup G)
      obtain ⟨hD,hV⟩ := two_triangles_have_clean_anchor hs ht rfl hn
      have hDeg (v : Vertex) : degree (missingEdges G) v = degree M v := hP.countP_eq _
      have hSq : degreeSquares (missingEdges G) = degreeSquares M := by
        unfold degreeSquares
        apply congrArg List.sum
        apply List.map_congr_left
        intro v _
        rw [hDeg]
      refine ⟨hSq ▸ hD,?_⟩
      intro v hv
      rw [hDeg] at hv
      obtain ⟨a,ha,hav,haL⟩ := hV v hv
      have haG : a ∈ G := by
        by_cases ha' : a ∈ G
        · exact ha'
        · exact False.elim (ha (hP.mem_iff.mp (missingEdges_mem.mpr ha')))
      exact ⟨a,haG,hav,(rawCut_perm_of_perm hP a).length_eq ▸ haL⟩
    obtain ⟨e,he,h6⟩ := six_edge_cut_exists D h (hG.elim Or.inl (fun h => .inr (.inl h))) (fun _ => hAll)
      (fun h => (hLocal15 h).1)
    obtain ⟨hUp,hEq⟩ := graph_five_vertex_restriction D h he
    obtain ⟨v,hv,hIso⟩ := hEq (Nat.le_antisymm hUp h6)
    rcases hG with h15 | h16
    · have hSmall := iso_cut_degree_le_three h hv hIso
      have hTot := (graph_complement_identities h.nodup).2 v
      obtain ⟨a,ha,_,hm⟩ := (hLocal15 h15).2 v (by omega)
      exact clean_anchor_impossible D h ha hm
    · have hl := (graph_complement_identities h.nodup).1
      exact no_iso_cut_with_five_missing D h (by omega) hv hIso

#print axioms two_triangles_have_clean_anchor
#print axioms fanoGraph_dense_impossible
end FanoGraph
end ShanDenseSemantics
