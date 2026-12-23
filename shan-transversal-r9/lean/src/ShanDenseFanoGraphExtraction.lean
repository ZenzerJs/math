import ShanDenseFanoGraphLocal
import ShanDenseFanoCrossingParts

namespace ShanDenseSemantics
namespace FanoGraph

def outsideAt {F : List Mask} (D : ResidualFano F) (u : Vertex) : Label :=
  (fanoOutsideLabels F)[u.val]'(by rw [fanoOutsideLabels_len D]; exact u.isLt)

def outsideIndex {F : List Mask} (D : ResidualFano F) (p : Label) : Vertex :=
  if h : p ∈ fanoOutsideLabels F then
    ⟨(fanoOutsideLabels F).idxOf p,by
      have hi := List.idxOf_lt_length_of_mem h
      rw [fanoOutsideLabels_len D] at hi
      exact hi⟩
  else 0

theorem outside_index_inverse {F : List Mask} (D : ResidualFano F) {p : Label} (hp : p ∈ fanoOutsideLabels F) :
    outsideAt D (outsideIndex D p) = p := by
  unfold outsideIndex outsideAt
  rw [dite_eq_left hp]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)

theorem outsideAt_not_F {F : List Mask} (D : ResidualFano F) (u : Vertex) :
    outsideAt D u ∉ usedLabels F := fanoOutsideLabels_mem.mp (List.getElem_mem _)

theorem outsideIndex_lt {F : List Mask} (D : ResidualFano F) {p q : Label}
    (hp : p ∈ fanoOutsideLabels F) (hq : q ∈ fanoOutsideLabels F) (hlt : p.val < q.val) :
    (outsideIndex D p).val < (outsideIndex D q).val := by
  let u := outsideIndex D p
  let v := outsideIndex D q
  have hu : u.val < (fanoOutsideLabels F).length := by rw [fanoOutsideLabels_len D]; exact u.isLt
  have hv : v.val < (fanoOutsideLabels F).length := by rw [fanoOutsideLabels_len D]; exact v.isLt
  have hUp := outside_index_inverse D hp
  have hVq := outside_index_inverse D hq
  change outsideAt D u = p at hUp
  change outsideAt D v = q at hVq
  by_cases h : u.val < v.val
  · exact h
  have hne : u.val ≠ v.val := fun he => by
    have hEq : u = v := Fin.ext he
    rw [hEq,hVq] at hUp
    exact Nat.lt_irrefl _ (hUp ▸ hlt)
  have hgt : v.val < u.val := by omega
  have hrev := List.Pairwise.rel_getElem_of_lt hv hu (fanoOutsideLabels_sorted F) hgt
  change (outsideAt D v).val < (outsideAt D u).val at hrev
  rw [hUp,hVq] at hrev
  exact False.elim (Nat.lt_asymm hlt hrev)

def crossingIndex {F : List Mask} (D : ResidualFano F) (e : Mask) : Edge :=
  edgeLookup (outsideIndex D (fanoCrossEnds F e).1) (outsideIndex D (fanoCrossEnds F e).2)

theorem crossingIndex_ends {H F : List Mask} (D : ResidualFano F) (htr : ∀ t ∈ H, triple t)
    {e : Mask} (he : e ∈ fanoCrossing H F) :
    endpoints (crossingIndex D e) =
      (outsideIndex D (fanoCrossEnds F e).1,outsideIndex D (fanoCrossEnds F e).2) := by
  obtain ⟨hp,hq,h⟩ := fanoCross_ends_sorted htr he
  apply lookup_exact
  exact outsideIndex_lt D hp hq h

theorem crossingIndex_incident {H F : List Mask} (D : ResidualFano F) (htr : ∀ t ∈ H, triple t)
    {e : Mask} (he : e ∈ fanoCrossing H F) (u : Vertex) :
    incident u (crossingIndex D e) = true ↔ bit e (outsideAt D u) := by
  obtain ⟨hp,hq,_⟩ := fanoCross_ends_sorted htr he
  have hInside := fanoCross_color_mem htr he
  have hOther := outsideAt_not_F D u
  have hN : (fanoOutsideLabels F).Nodup := (List.nodup_finRange 14).filter _
  constructor
  · intro hu
    unfold incident at hu
    rw [crossingIndex_ends D htr he] at hu
    rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at hu
    apply (crossing_label_cases htr he).mpr
    apply Or.inr
    rcases hu with h | h
    · exact .inl (h ▸ outside_index_inverse D hp)
    · exact .inr (h ▸ outside_index_inverse D hq)
  · intro hb
    have hCases := (crossing_label_cases htr he).mp hb
    unfold incident
    rw [crossingIndex_ends D htr he]
    rw [Bool.or_eq_true]
    rcases hCases with heq | heq | heq
    · exact False.elim (hOther (heq.symm ▸ hInside))
    · left
      apply beq_iff_eq.mpr
      have h' : outsideAt D (outsideIndex D (fanoCrossEnds F e).1) = outsideAt D u :=
        (outside_index_inverse D hp).trans heq.symm
      exact Fin.ext (hN.getElem_inj.mp h').symm
    · right
      apply beq_iff_eq.mpr
      have h' : outsideAt D (outsideIndex D (fanoCrossEnds F e).2) = outsideAt D u :=
        (outside_index_inverse D hq).trans heq.symm
      exact Fin.ext (hN.getElem_inj.mp h').symm

theorem crossingIndex_unique {H F : List Mask} (D : ResidualFano F) (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    {e f : Mask} (he : e ∈ fanoCrossing H F) (hf : f ∈ fanoCrossing H F)
    (hEq : crossingIndex D e = crossingIndex D f) : e = f := by
  have hh := congrArg endpoints hEq
  rw [crossingIndex_ends D htr he,crossingIndex_ends D htr hf] at hh
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  obtain ⟨hpe,hqe,hlt⟩ := fanoCross_ends_sorted htr he
  obtain ⟨hpf,hqf,_⟩ := fanoCross_ends_sorted htr hf
  have hP : (fanoCrossEnds F e).1 = (fanoCrossEnds F f).1 := by
    have h := congrArg (outsideAt D) h₁
    rwa [outside_index_inverse D hpe,outside_index_inverse D hpf] at h
  have hQ : (fanoCrossEnds F e).2 = (fanoCrossEnds F f).2 := by
    have h := congrArg (outsideAt D) h₂
    rwa [outside_index_inverse D hqe,outside_index_inverse D hqf] at h
  have hpq : (fanoCrossEnds F e).1 ≠ (fanoCrossEnds F e).2 := fun heq => by
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hmemE (p : Label) := (crossing_label_cases htr he (p:=p)).mpr
  have hmemF (p : Label) := (crossing_label_cases htr hf (p:=p)).mpr
  exact coincident_centred_edges_unique hl hpq (List.mem_filter.mp he).1 (List.mem_filter.mp hf).1
    (hmemE _ (.inr (.inl rfl))) (hmemF _ (.inr (.inl hP))) (hmemE _ (.inr (.inr rfl))) (hmemF _ (.inr (.inr hQ)))

theorem graph_meet_false_implies_disjoint {H F : List Mask} (D : ResidualFano F)
    (htr : ∀ t ∈ H, triple t) {e f : Mask} (he : e ∈ fanoCrossing H F) (hf : f ∈ fanoCrossing H F)
    (hd : meet (crossingIndex D e) (crossingIndex D f) = false)
    (hne : fanoCrossColor F e ≠ fanoCrossColor F f) : disjoint e f := by
  apply (disjoint_labels_iff (htr e (List.mem_filter.mp he).1).1).mpr
  intro p h
  have he' := (crossing_label_cases htr he).mp h.1
  have hf' := (crossing_label_cases htr hf).mp h.2
  rcases he' with hp | hp | hp
  · have hE := fanoCross_color_mem htr he
    obtain ⟨hpF,hqF,_⟩ := fanoCross_ends_sorted htr hf
    rcases hf' with hEq | hEq | hEq
    · exact hne (hp.symm.trans hEq)
    · exact (fanoOutsideLabels_mem.mp hpF) ((hp.symm.trans hEq) ▸ hE)
    · exact (fanoOutsideLabels_mem.mp hqF) ((hp.symm.trans hEq) ▸ hE)
  · have hMem := (fanoCross_ends_sorted htr he).1
    have hf' := (crossingIndex_incident D htr hf (outsideIndex D (fanoCrossEnds F e).1)).mpr
      (by rw [outside_index_inverse D hMem,← hp]; exact h.2)
    unfold meet at hd
    rw [crossingIndex_ends D htr he] at hd
    rw [hf'] at hd
    contradiction
  · have hMem := (fanoCross_ends_sorted htr he).2.1
    have hf' := (crossingIndex_incident D htr hf (outsideIndex D (fanoCrossEnds F e).2)).mpr
      (by rw [outside_index_inverse D hMem,← hp]; exact h.2)
    unfold meet at hd
    rw [crossingIndex_ends D htr he] at hd
    rw [hf',Bool.or_true] at hd
    contradiction

theorem fano_line_disjoint_of_avoiding_color {H F : List Mask}
    (_D : ResidualFano F) (htr : ∀ t ∈ H, triple t) {e t : Mask}
    (he : e ∈ fanoCrossing H F) (ht : t ∈ F) (htc : ¬ bit t (fanoCrossColor F e)) : disjoint e t := by
  apply (disjoint_labels_iff (htr e (List.mem_filter.mp he).1).1).mpr
  intro p hp
  have hi : p ∈ usedLabels F := mem_usedLabels.mpr ⟨t,ht,hp.2⟩
  obtain ⟨ha,hb,_⟩ := fanoCross_ends_sorted htr he
  rcases (crossing_label_cases htr he).mp hp.1 with h | h | h
  · exact htc (h ▸ hp.2)
  · exact fanoOutsideLabels_mem.mp ha (h ▸ hi)
  · exact fanoOutsideLabels_mem.mp hb (h ▸ hi)

#print axioms crossingIndex_unique
#print axioms graph_meet_false_implies_disjoint
end FanoGraph
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoGraph

def fanoGraph {F : List Mask} (D : ResidualFano F) (H : List Mask) : List Edge :=
  (fanoCrossing H F).map (crossingIndex D)

noncomputable def fanoGraphColor {F : List Mask} (D : ResidualFano F) (H : List Mask) (a : Edge) : Label := by
  classical
  exact if h : ∃ e ∈ fanoCrossing H F, crossingIndex D e = a then
    fanoCrossColor F (Classical.choose h) else 0

theorem graph_color_recovery {H F : List Mask} (D : ResidualFano F) (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) {e : Mask} (he : e ∈ fanoCrossing H F) :
    fanoGraphColor D H (crossingIndex D e) = fanoCrossColor F e := by
  unfold fanoGraphColor
  have hx : ∃ t ∈ fanoCrossing H F, crossingIndex D t = crossingIndex D e := ⟨e,he,rfl⟩
  rw [dite_eq_left hx]
  obtain ⟨h₁,h₂⟩ := Classical.choose_spec hx
  rw [crossingIndex_unique D htr hl h₁ he h₂]

theorem fanoGraph_extract {H F : List Mask} (D : ResidualFano F)
    (hFH : F ⊆ H) (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hn : ¬ HasFour H) :
    ProperFanoColoring F (fanoGraph D H) (fanoGraphColor D H) := by
  refine ⟨nodup_map_of_injOn (hN.filter _) (fun _ hp _ hq => crossingIndex_unique D htr hl hp hq),?_,?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    rw [graph_color_recovery D htr hl he]
    exact fanoCross_color_mem htr he
  · intro u a b ha hb hia hib hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    rw [graph_color_recovery D htr hl he,graph_color_recovery D htr hl hf] at hc
    have hp := (crossingIndex_incident D htr he u).mp hia
    have hq := (crossingIndex_incident D htr hf u).mp hib
    have hec := (crossing_label_cases htr he).mpr (Or.inl rfl)
    have hfc := (crossing_label_cases htr hf).mpr (Or.inl rfl)
    have heq : outsideAt D u ≠ fanoCrossColor F e := by
      intro heq
      exact outsideAt_not_F D u (heq.symm ▸ fanoCross_color_mem htr he)
    apply congrArg (crossingIndex D)
    exact coincident_centred_edges_unique hl heq (List.mem_filter.mp he).1
      (List.mem_filter.mp hf).1 hp hq hec (hc.symm ▸ hfc)
  · intro a b c ha hb hc hab hac hbc hna hnb hnc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    rw [graph_color_recovery D htr hl he,graph_color_recovery D htr hl hf] at hna
    rw [graph_color_recovery D htr hl he,graph_color_recovery D htr hl hg] at hnb
    rw [graph_color_recovery D htr hl hf,graph_color_recovery D htr hl hg] at hnc
    rw [graph_color_recovery D htr hl he,graph_color_recovery D htr hl hf,graph_color_recovery D htr hl hg]
    classical
    by_cases hx : ∃ t ∈ F, bit t (fanoCrossColor F e) ∧ bit t (fanoCrossColor F f) ∧ bit t (fanoCrossColor F g)
    · exact hx
    obtain ⟨t,ht,hte,htf,htg⟩ := noncollinear_fano_complement_line D
      (fanoCross_color_mem htr he) (fanoCross_color_mem htr hf) (fanoCross_color_mem htr hg) hna hnb hnc hx
    exact False.elim (hn ⟨e,(List.mem_filter.mp he).1,f,(List.mem_filter.mp hf).1,g,(List.mem_filter.mp hg).1,t,hFH ht,
      graph_meet_false_implies_disjoint D htr he hf hab hna,
      graph_meet_false_implies_disjoint D htr he hg hac hnb,fano_line_disjoint_of_avoiding_color D htr he ht hte,
      graph_meet_false_implies_disjoint D htr hf hg hbc hnc,fano_line_disjoint_of_avoiding_color D htr hf ht htf,
      fano_line_disjoint_of_avoiding_color D htr hg ht htg⟩)

theorem fanoGraph_active_seven {H F : List Mask} (D : ResidualFano F) (hFH : F ⊆ H)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) :
    ∀ p ∈ usedLabels F, ∃ e ∈ fanoGraph D H, fanoGraphColor D H e = p := by
  intro p hp
  obtain ⟨t,ht,hp⟩ := crossing_all_colors_used D hFH htr hl hN hMin hp
  exact ⟨crossingIndex D t,List.mem_map.mpr ⟨t,ht,rfl⟩,(graph_color_recovery D htr hl ht).trans hp⟩

#print axioms fanoGraph_extract
#print axioms fanoGraph_active_seven
end FanoGraph
end ShanDenseSemantics
