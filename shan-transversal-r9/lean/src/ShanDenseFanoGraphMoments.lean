import ShanDenseDisjointMoment
import ShanDenseFanoGraphLocal

namespace ShanDenseSemantics
namespace FanoGraph

def degree (G : List Edge) (u : Vertex) : Nat := G.countP (incident u)

def degreeSquares (G : List Edge) : Nat :=
  ((List.finRange 7).map (fun v => degree G v ^ 2)).sum

def disjointCount (G : List Edge) (e : Edge) : Nat :=
  G.countP (fun f => !meet e f)

def missingEdges (G : List Edge) : List Edge :=
  (List.finRange 21).filter (fun e => !G.contains e)

theorem endpoints_single_star : ∀ e : Edge,
    (List.finRange 7).filter (fun v => incident v e) =
      [(endpoints e).1,(endpoints e).2] := by decide +kernel

theorem full_vertex_degree : ∀ v : Vertex, (List.finRange 21).countP (incident v) = 6 := by
  decide +kernel

theorem edge_intersect_endpoints_both : ∀ e f : Edge,
    (incident (endpoints e).1 f && incident (endpoints e).2 f) = true ↔ f = e := by
  decide +kernel

theorem countP_single_own {α : Type} [DecidableEq α] {L : List α} (hN : L.Nodup)
    {a : α} (ha : a ∈ L) :
    L.countP (fun b => decide (b = a)) = 1 := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq (l₂ := [a])
  apply (List.perm_ext_iff_of_nodup (hN.filter _) (by simp)).mpr
  intro b
  constructor
  · intro h
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  · intro h
    have h' := List.mem_singleton.mp h
    subst b
    exact List.mem_filter.mpr ⟨ha,decide_eq_true rfl⟩

theorem edge_degree_balance {G : List Edge} (hN : G.Nodup) {e : Edge} (he : e ∈ G) :
    disjointCount G e + degree G (endpoints e).1 + degree G (endpoints e).2 = G.length+1 := by
  let u := (endpoints e).1
  let v := (endpoints e).2
  have hSum (L : List Edge) :
      L.countP (fun f => !meet e f) + L.countP (incident u) + L.countP (incident v) =
        L.length + L.countP (fun f => incident u f && incident v f) := by
    induction L with
    | nil => rfl
    | cons f L ih =>
        have hm : (meet e f) = (incident u f || incident v f) := rfl
        simp only [List.countP_cons,List.length_cons,hm]
        cases incident u f <;> cases incident v f <;> simp <;> omega
  have hq : G.countP (fun f => incident u f && incident v f) = G.countP (fun f => decide (f=e)) := by
    apply List.countP_congr
    intro f _
    rw [decide_eq_true_eq]
    exact edge_intersect_endpoints_both e f
  have h := hSum G
  rw [hq,countP_single_own hN he] at h
  exact h

theorem total_graph_degrees (G : List Edge) :
    ((List.finRange 7).map (degree G)).sum = 2*G.length := by
  unfold degree
  rw [countP_transpose]
  apply sum_map_constant_nat
  intro e _
  rw [List.countP_eq_length_filter,endpoints_single_star]
  rfl

theorem squares_as_edge_degree_sum (G : List Edge) :
    (G.map (fun e => degree G (endpoints e).1 + degree G (endpoints e).2)).sum = degreeSquares G := by
  let V := List.finRange 7
  have hmap : G.map (fun e => degree G (endpoints e).1 + degree G (endpoints e).2) =
      G.map (fun e => (V.map (fun v => if incident v e then degree G v else 0)).sum) := by
    apply List.map_congr_left
    intro e _
    rw [← sum_filter_if_nat_moment,endpoints_single_star]
    simp
  rw [hmap,sum_map_transpose_nat_moment]
  unfold degreeSquares
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [sum_weighted_bools,Nat.pow_succ,Nat.pow_one]
  rfl

theorem disjoint_sum_degree_square_balance {G : List Edge} (hN : G.Nodup) :
    (G.map (disjointCount G)).sum + degreeSquares G = G.length*(G.length+1) := by
  have hh :
      (G.map (fun e => disjointCount G e + (degree G (endpoints e).1 + degree G (endpoints e).2))).sum =
        (G.length+1)*G.length := by
    apply sum_map_constant_nat
    intro e he
    simpa [Nat.add_assoc] using edge_degree_balance hN he
  rw [sum_map_add_nat_moment,squares_as_edge_degree_sum,Nat.mul_comm (G.length+1)] at hh
  exact hh

theorem missing_nodup (G : List Edge) : (missingEdges G).Nodup := (List.nodup_finRange 21).filter _

theorem missingEdges_mem {G : List Edge} {e : Edge} : e ∈ missingEdges G ↔ e ∉ G := by
  simp [missingEdges,List.mem_finRange]

theorem graph_complement_perm {G : List Edge} (hN : G.Nodup) :
    (G ++ missingEdges G).Perm (List.finRange 21) := by
  have hn := no_dup_append_of_neq hN (missing_nodup G) (fun a ha b hb he => by
    subst b
    exact missingEdges_mem.mp hb ha)
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange 21)).mpr
  intro e
  rw [List.mem_append,missingEdges_mem]
  simp only [List.mem_finRange,iff_true]
  exact Classical.em _

theorem graph_complement_identities {G : List Edge} (hN : G.Nodup) :
    G.length + (missingEdges G).length = 21 ∧
      (∀ v, degree G v + degree (missingEdges G) v = 6) := by
  have hp := graph_complement_perm hN
  refine ⟨by simpa using hp.length_eq,?_⟩
  intro v
  have h := hp.countP_eq (incident v)
  rw [List.countP_append,full_vertex_degree] at h
  exact h

theorem degree_square_complement_identity {G : List Edge} (hN : G.Nodup) :
    degreeSquares G + 24*(missingEdges G).length = 252 + degreeSquares (missingEdges G) := by
  let V := List.finRange 7
  let L := missingEdges G
  have hD : ∀ v, degree G v + degree L v = 6 := (graph_complement_identities hN).2
  have h (v : Vertex) : degree G v^2 + 12*degree L v = 36 + degree L v^2 := by
    have hB : degree L v ≤ 6 := by have hb := hD v; omega
    have hi (q : Fin 7) (d : Nat) (he : d+q.val=6) :
        d^2+12*q.val=36+q.val^2 := by
      have hh : d = 6-q.val := by omega
      subst d
      have hf : ∀ k : Fin 7, (6-k.val)^2+12*k.val=36+k.val^2 := by decide +kernel
      exact hf q
    exact hi ⟨degree L v,by omega⟩ (degree G v) (hD v)
  have hm := congrArg List.sum (List.map_congr_left (l:=V) (fun v _ => h v))
  rw [sum_map_add_nat_moment,sum_map_add_nat_moment,sum_map_mul_nat_moment] at hm
  have hC : (V.map (fun _ => 36)).sum = 36*7 := sum_map_constant_nat (fun _ _ => rfl)
  rw [hC,total_graph_degrees] at hm
  change degreeSquares G+12*(2*L.length)=36*7+degreeSquares L at hm
  change degreeSquares G + 24*L.length = 252 + degreeSquares L
  omega

theorem degree_square_leave_bound (G : List Edge) :
    degreeSquares (missingEdges G) ≤ (missingEdges G).length*((missingEdges G).length+1) := by
  have h' := disjoint_sum_degree_square_balance (missing_nodup G)
  omega

#print axioms disjoint_sum_degree_square_balance
#print axioms degree_square_complement_identity
end FanoGraph
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoGraph

def colorBucket (G : List Edge) (color : Edge → Label) (p : Label) : List Edge :=
  G.filter (fun e => decide (color e = p))

def colorSize (G : List Edge) (color : Edge → Label) (p : Label) : Nat :=
  (colorBucket G color p).length

def crossRemainderScore (G : List Edge) (color : Edge → Label) : Nat :=
  (G.map (fun e => (cutRemainder G color e).length)).sum

def colorPenalty (G : List Edge) (color : Edge → Label) : Nat :=
  (G.map (fun e => colorSize G color (color e)-1)).sum

theorem colorBucket_mem {G : List Edge} {color : Edge → Label} {p : Label} {e : Edge} :
    e ∈ colorBucket G color p ↔ e ∈ G ∧ color e = p := by simp [colorBucket]

theorem sum_list_upper {α : Type} {L : List α} {f : α → Nat} {k : Nat}
    (h : ∀ x ∈ L, f x ≤ k) : (L.map f).sum ≤ k*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hh := h a (by simp)
      have hL := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega

theorem colorBucket_degree_le_one {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) (p : Label) (v : Vertex) :
    degree (colorBucket G color p) v ≤ 1 := by
  rw [degree,List.countP_eq_length_filter]
  apply nodup_length_le_one_of_equal ((h.nodup.filter _).filter _)
  intro a ha b hb
  obtain ⟨hA,hIA⟩ := List.mem_filter.mp ha
  obtain ⟨hB,hIB⟩ := List.mem_filter.mp hb
  obtain ⟨haG,hca⟩ := colorBucket_mem.mp hA
  obtain ⟨hbG,hcb⟩ := colorBucket_mem.mp hB
  exact h.proper v a b haG hbG hIA hIB (hca.trans hcb.symm)

theorem color_size_le_three {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) (p : Label) : colorSize G color p ≤ 3 := by
  have hh : ((List.finRange 7).map (degree (colorBucket G color p))).sum ≤ 1*(List.finRange 7).length :=
    sum_list_upper (fun v _ => colorBucket_degree_le_one h p v)
  rw [total_graph_degrees,List.length_finRange] at hh
  exact show (colorBucket G color p).length ≤ 3 by omega

theorem color_disjoint_balance {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) {e : Edge} (he : e ∈ G) :
    (cutRemainder G color e).length + (colorSize G color (color e)-1) = disjointCount G e := by
  let C := colorBucket G color (color e)
  have heC : e ∈ C := colorBucket_mem.mpr ⟨he,rfl⟩
  have hEq (f : Edge) (hf : f ∈ G) :
      (meet e f && decide (color f = color e)) = true ↔ f = e := by
    constructor
    · intro z
      obtain ⟨hm,hc⟩ := Bool.and_eq_true_iff.mp z
      have hc' := of_decide_eq_true hc
      have hi := Bool.or_eq_true_iff.mp hm
      rcases hi with hI | hI
      · have hS : incident (endpoints e).1 e = true := by simp [incident]
        exact h.proper _ f e hf he hI hS hc'
      · have hS : incident (endpoints e).2 e = true := by simp [incident]
        exact h.proper _ f e hf he hI hS hc'
    · rintro rfl
      simp [meet,incident]
  have hSplit (L : List Edge) :
      L.countP (fun f => !meet e f && decide (color f ≠ color e)) +
      L.countP (fun f => !meet e f && decide (color f = color e)) = L.countP (fun f => !meet e f) := by
    induction L with
    | nil => rfl
    | cons f L ih =>
        by_cases hc : color f = color e <;> cases hm : meet e f <;> simp [hc,hm] at ih ⊢ <;> omega
  have hC : C.length = G.countP (fun f => !meet e f && decide (color f = color e)) + 1 := by
    have hB (L : List Edge) :
        L.countP (fun f => decide (color f = color e)) =
          L.countP (fun f => !meet e f && decide (color f = color e)) +
          L.countP (fun f => meet e f && decide (color f = color e)) := by
      induction L with
      | nil => rfl
      | cons f L ih =>
          by_cases hc : color f = color e <;> cases hm : meet e f <;> simp [hc,hm] <;> omega
    have hm : G.countP (fun f => meet e f && decide (color f = color e)) =
        G.countP (fun f => decide (f=e)) := by
      apply List.countP_congr
      intro f hf
      rw [decide_eq_true_eq]
      exact hEq f hf
    have hh := hB G
    rw [hm,countP_single_own h.nodup he,List.countP_eq_length_filter] at hh
    exact hh
  have hh := hSplit G
  rw [List.countP_eq_length_filter (p:=fun f => !meet e f && decide (color f ≠ color e))] at hh
  change (cutRemainder G color e).length + G.countP (fun f => !meet e f && decide (color f = color e))
    = disjointCount G e at hh
  change (cutRemainder G color e).length + (C.length - 1) = disjointCount G e
  omega

theorem ordered_colored_disjoint_balance {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) :
    crossRemainderScore G color + colorPenalty G color + degreeSquares G = G.length*(G.length+1) := by
  have hm :
      G.map (fun e => (cutRemainder G color e).length + (colorSize G color (color e)-1)) =
        G.map (disjointCount G) := List.map_congr_left (fun _ he => color_disjoint_balance h he)
  have hh := congrArg List.sum hm
  rw [sum_map_add_nat_moment] at hh
  have hsum := disjoint_sum_degree_square_balance h.nodup
  unfold crossRemainderScore colorPenalty
  omega

theorem colorPenalty_at_most_two_per_edge {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) :
    colorPenalty G color ≤ 2*G.length := by
  apply sum_list_upper
  intro a _
  have h' := color_size_le_three h (color a)
  omega

theorem color_weight_transpose {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) (w : Label → Nat) :
    (G.map (fun a => w (color a))).sum =
      ((usedLabels F).map (fun p => w p*colorSize G color p)).sum := by
  let V := usedLabels F
  have hV : V.Nodup := (List.nodup_finRange 14).filter _
  have hm : G.map (fun a => w (color a)) =
      G.map (fun a => (V.map (fun p => if color a = p then w p else 0)).sum) := by
    apply List.map_congr_left
    intro a ha
    have hn : (V.filter (fun p => decide (color a = p))).Nodup := hV.filter _
    have hperm : (V.filter (fun p => decide (color a = p))).Perm [color a] := by
      apply (List.perm_ext_iff_of_nodup hn (by simp)).mpr
      intro p
      rw [List.mem_filter,List.mem_singleton,decide_eq_true_eq]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨h.active a ha,rfl⟩
    have hp := sum_map_nat_perm hperm w
    rw [sum_filter_if_nat_moment] at hp
    simp only [decide_eq_true_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hp
    exact hp.symm
  rw [hm,sum_map_transpose_nat_moment]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  have hh := sum_weighted_bools G (fun e => decide (color e = p)) (w p)
  simp only [decide_eq_true_eq] at hh
  simpa [colorSize,colorBucket,List.countP_eq_length_filter] using hh

theorem colorPenalty_seven_active {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color)
    (hAll : ∀ p ∈ usedLabels F, ∃ e ∈ G, color e = p) :
    colorPenalty G color + 21 ≤ 3*G.length := by
  let V := usedLabels F
  let n := colorSize G color
  have hm : (V.map n).sum = G.length := by
    have h' := color_weight_transpose h (fun _ => 1)
    simp only [Nat.one_mul] at h'
    change (G.map (fun _ => 1)).sum = (V.map n).sum at h'
    have hOne : (G.map (fun _ => 1)).sum = 1*G.length := sum_map_constant_nat (fun _ _ => rfl)
    rw [hOne,Nat.one_mul] at h'
    exact h'.symm
  have hw : (V.map (fun p => (n p-1)*n p+3)).sum ≤ (V.map (fun p => 3*n p)).sum := by
    have hle (L : List Label) (hL : L ⊆ V) :
        (L.map (fun p => (n p-1)*n p+3)).sum ≤ (L.map (fun p => 3*n p)).sum := by
      induction L with
      | nil => exact Nat.le_refl 0
      | cons p L ih =>
          have hp := hL (by simp : p ∈ p::L)
          obtain ⟨e,he,heq⟩ := hAll p hp
          have heC := colorBucket_mem.mpr ⟨he,heq⟩
          have hlo : 0 < n p := List.length_pos_of_mem heC
          have hup : n p ≤ 3 := color_size_le_three h p
          have hP : (n p-1)*n p+3 ≤ 3*n p := by
            have hn : n p = 1 ∨ n p = 2 ∨ n p = 3 := by omega
            rcases hn with he | he | he <;> rw [he] <;> decide
          have hRest := ih (fun q hq => hL (List.mem_cons_of_mem _ hq))
          simp only [List.map_cons,List.sum_cons]
          omega
    exact hle V (fun _ => id)
  rw [sum_map_add_nat_moment,sum_map_mul_nat_moment,hm] at hw
  have hThree : (V.map (fun _ => 3)).sum = 21 := by
    have h' : (V.map (fun _ => 3)).sum = 3*V.length := sum_map_constant_nat (fun _ _ => rfl)
    rw [h',D.labels_eq]
  rw [hThree] at hw
  unfold colorPenalty
  rw [color_weight_transpose h (fun p => colorSize G color p-1)]
  exact hw

#print axioms ordered_colored_disjoint_balance
#print axioms colorPenalty_seven_active
end FanoGraph
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoGraph

theorem six_edge_cut_exists {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color)
    (hs : G.length = 15 ∨ G.length = 16 ∨ G.length = 17)
    (hAll : G.length ≤ 16 → ∀ p ∈ usedLabels F, ∃ e ∈ G, color e = p)
    (hL15 : G.length = 15 → degreeSquares (missingEdges G) ≤ 32) :
    ∃ e ∈ G, 6 ≤ (cutRemainder G color e).length := by
  have hQ := (graph_complement_identities h.nodup).1
  have hD := degree_square_complement_identity h.nodup
  have hL := degree_square_leave_bound G
  have hM := ordered_colored_disjoint_balance h
  have hP := colorPenalty_at_most_two_per_edge h
  have hN : 5*G.length < crossRemainderScore G color := by
    rcases hs with hG | hG | hG
    · have hLB := hL15 hG
      have hPB := colorPenalty_seven_active D h (hAll (by omega))
      rw [hG] at hQ hM hPB ⊢
      omega
    · have hPB := colorPenalty_seven_active D h (hAll (by omega))
      rw [hG] at hQ hM hPB ⊢
      have hQ' : (missingEdges G).length = 5 := by omega
      rw [hQ'] at hL
      omega
    · rw [hG] at hQ hM hP ⊢
      have hQ' : (missingEdges G).length = 4 := by omega
      rw [hQ'] at hL
      omega
  classical
  by_cases hz : ∃ e ∈ G, 6 ≤ (cutRemainder G color e).length
  · exact hz
  exfalso
  have hh : crossRemainderScore G color ≤ 5*G.length := by
    apply sum_list_upper
    intro e he
    have hn : ¬ 6 ≤ (cutRemainder G color e).length := fun h' => hz ⟨e,he,h'⟩
    omega
  omega

#print axioms six_edge_cut_exists
end FanoGraph
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoGraph

def rawCut (G : List Edge) (e : Edge) : List Edge := G.filter (fun f => !meet e f)

theorem rawCut_mem {G : List Edge} {e f : Edge} :
    f ∈ rawCut G e ↔ f ∈ G ∧ meet e f = false := by
  simp [rawCut]

theorem full_cut_size : ∀ e : Edge, (rawCut (List.finRange 21) e).length = 10 := by
  decide +kernel

theorem full_cut_vertex_degree : ∀ e : Edge, ∀ v : Vertex, incident v e = false →
    degree (rawCut (List.finRange 21) e) v = 4 := by
  decide +kernel

theorem full_hit_degree_at_outside : ∀ e : Edge, ∀ v : Vertex, incident v e = false →
    degree ((List.finRange 21).filter (meet e)) v = 2 := by
  decide +kernel

theorem hit_not_incident_of_disjoint : ∀ e f : Edge, ∀ v : Vertex, incident v e = true →
    meet e f = false → incident v f = false := by
  decide +kernel

theorem edge_meets_self : ∀ e : Edge, meet e e = true := by decide +kernel

theorem countP_length_le {α : Type} (L : List α) (c : α → Bool) : L.countP c ≤ L.length := by
  rw [List.countP_eq_length_filter]
  exact List.filter_sublist.length_le

theorem filt_count_partition {α : Type} (L : List α) (c d : α → Bool) :
    (L.filter c).countP d + (L.filter (fun x => !c x)).countP d = L.countP d := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      cases hc : c a <;> cases hd : d a <;> simp [hc,hd] <;> omega

theorem filter_count_split_nat {α : Type} (L : List α) (c : α → Bool) :
    (L.filter c).length + (L.filter (fun x => !c x)).length = L.length := by
  have h := (List.length_eq_countP_add_countP c (l:=L)).symm
  simp only [List.countP_eq_length_filter] at h
  have hE : L.filter (fun x => decide (¬ c x = true)) = L.filter (fun x => !c x) := by
    apply List.filter_congr
    intro a _
    cases c a <;> rfl
  rw [hE] at h
  exact h

theorem rawCut_complement_perm {G : List Edge} (hN : G.Nodup) (e : Edge) :
    (rawCut G e ++ rawCut (missingEdges G) e).Perm (rawCut (List.finRange 21) e) := by
  have h := (graph_complement_perm hN).filter (fun f => !meet e f)
  unfold rawCut
  rwa [List.filter_append] at h

theorem iso_cut_raw_degree_le_one {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) {e : Edge} {v : Vertex}
    (hIso : ∀ f ∈ cutRemainder G color e, incident v f = false) :
    degree (rawCut G e) v ≤ 1 := by
  rw [degree,List.countP_eq_length_filter]
  have hn : ((rawCut G e).filter (incident v)).Nodup := (h.nodup.filter _).filter _
  have hsub : (rawCut G e).filter (incident v) ⊆ (colorBucket G color (color e)).filter (incident v) := by
    intro f hf
    obtain ⟨hf,hv⟩ := List.mem_filter.mp hf
    obtain ⟨hfG,hfDis⟩ := rawCut_mem.mp hf
    have hEq : color f = color e := by
      by_cases hc : color f = color e
      · exact hc
      · have hz := hIso f (mem_cutRemainder.mpr ⟨hfG,hfDis,hc⟩)
        rw [hv] at hz
        contradiction
    exact List.mem_filter.mpr ⟨colorBucket_mem.mpr ⟨hfG,hEq⟩,hv⟩
  have hle := hn.length_le_of_subset hsub
  have hc := colorBucket_degree_le_one h (color e) v
  change ((rawCut G e).filter (incident v)).length ≤ ((colorBucket G color (color e)).filter (incident v)).length at hle
  rw [degree,List.countP_eq_length_filter] at hc
  omega

theorem clean_anchor_impossible {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color) {e : Edge} (he : e ∈ G)
    (hMiss : (rawCut (missingEdges G) e).length ≤ 2) : False := by
  let P := rawCut G e
  let Q := rawCut (missingEdges G) e
  let N := P.filter (fun f => decide (color f = color e))
  let R := cutRemainder G color e
  have hPk := (rawCut_complement_perm h.nodup e).length_eq
  rw [List.length_append,full_cut_size] at hPk
  change P.length + Q.length = 10 at hPk
  have hNn : (e::N).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,(h.nodup.filter _).filter _⟩
    intro hh
    have hd := (rawCut_mem.mp (List.mem_filter.mp hh).1).2
    rw [edge_meets_self] at hd
    contradiction
  have hNs : e::N ⊆ colorBucket G color (color e) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact colorBucket_mem.mpr ⟨he,rfl⟩
    · obtain ⟨hc,hfC⟩ := List.mem_filter.mp hf
      exact colorBucket_mem.mpr ⟨(rawCut_mem.mp hc).1,of_decide_eq_true hfC⟩
  have hNlen := hNn.length_le_of_subset hNs
  have hC := color_size_le_three h (color e)
  have hNP : N.length ≤ 2 := by
    change N.length+1 ≤ colorSize G color (color e) at hNlen
    omega
  have hNR : N.length + R.length = P.length := by
    have hh := filter_count_split_nat P (fun f => decide (color f = color e))
    have hp : (P.filter (fun f => !decide (color f = color e))).Perm R := by
      apply (List.perm_ext_iff_of_nodup ((h.nodup.filter _).filter _) (h.nodup.filter _)).mpr
      intro f
      change f ∈ P.filter _ ↔ f ∈ cutRemainder G color e
      simp [P,rawCut_mem,mem_cutRemainder,and_assoc]
    rw [hp.length_eq] at hh
    exact hh
  obtain ⟨hLen,hEq⟩ := graph_five_vertex_restriction D h he
  have hMiss' : Q.length ≤ 2 := hMiss
  have hEq' : R.length = 6 := by
    change R.length ≤ 6 at hLen
    omega
  obtain ⟨v,hv,hIso⟩ := hEq hEq'
  have hI := iso_cut_raw_degree_le_one h hIso
  have hAP := (rawCut_complement_perm h.nodup e).countP_eq (incident v)
  rw [List.countP_append] at hAP
  change degree P v + degree Q v = degree (rawCut (List.finRange 21) e) v at hAP
  rw [full_cut_vertex_degree e v hv] at hAP
  have hQ := countP_length_le Q (incident v)
  change degree Q v ≤ Q.length at hQ
  change degree P v ≤ 1 at hI
  omega

theorem iso_cut_degree_le_three {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) {e : Edge} {v : Vertex} (hv : incident v e = false)
    (hIso : ∀ f ∈ cutRemainder G color e, incident v f = false) :
    degree G v ≤ 3 := by
  have hD := iso_cut_raw_degree_le_one h hIso
  have hsub : (G.filter (meet e)).filter (incident v) ⊆
      ((List.finRange 21).filter (meet e)).filter (incident v) := by
    intro f hf
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hf
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange f,(List.mem_filter.mp h₁).2⟩,h₂⟩
  have hN : ((G.filter (meet e)).filter (incident v)).Nodup := (h.nodup.filter _).filter _
  have hH := hN.length_le_of_subset hsub
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter] at hH
  change degree (G.filter (meet e)) v ≤ degree ((List.finRange 21).filter (meet e)) v at hH
  rw [full_hit_degree_at_outside e v hv] at hH
  have hSplit : degree (G.filter (meet e)) v + degree (rawCut G e) v = degree G v :=
    filt_count_partition G (meet e) (incident v)
  omega

theorem no_iso_cut_with_five_missing {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color)
    (hm : (missingEdges G).length ≤ 5) {e : Edge}
    {v : Vertex} (hv : incident v e = false) (hIso : ∀ f ∈ cutRemainder G color e, incident v f = false) :
    False := by
  let M := missingEdges G
  have hDeg := iso_cut_degree_le_three h hv hIso
  have hTot : degree G v + degree M v = 6 := (graph_complement_identities h.nodup).2 v
  have hM : degree M v ≤ M.length := countP_length_le M (incident v)
  have hM5 : M.length ≤ 5 := hm
  have hG : 0 < degree G v := by omega
  have hG' : 0 < (G.filter (incident v)).length := by rw [← List.countP_eq_length_filter]; exact hG
  have he' : ∃ a, a ∈ G.filter (incident v) := by
    cases hh : G.filter (incident v) with
    | nil => rw [hh] at hG'; contradiction
    | cons a as => exact ⟨a,by simp⟩
  obtain ⟨a,ha⟩ := he'
  obtain ⟨haG,hav⟩ := List.mem_filter.mp ha
  have hs : rawCut M a ⊆ M.filter (fun f => !incident v f) := by
    intro f hf
    obtain ⟨hfM,hDis⟩ := rawCut_mem.mp hf
    exact List.mem_filter.mpr ⟨hfM,by simp [hit_not_incident_of_disjoint a f v hav hDis]⟩
  have hNr : (rawCut M a).Nodup := (missing_nodup G).filter _
  have hSz := hNr.length_le_of_subset hs
  have hC := filter_count_split_nat M (incident v)
  rw [← List.countP_eq_length_filter] at hC
  change degree M v + (M.filter (fun f => !incident v f)).length = M.length at hC
  apply clean_anchor_impossible D h haG
  change (rawCut M a).length ≤ 2
  omega

#print axioms clean_anchor_impossible
#print axioms no_iso_cut_with_five_missing
end FanoGraph
end ShanDenseSemantics
