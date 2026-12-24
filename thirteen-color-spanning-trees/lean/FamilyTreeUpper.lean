import Std
import Tree13InfiniteWitness
import GeneralConventionalTree
open Tree13.Infinite
namespace FamilyTreeUpper

theorem allVertices_nodup (h : Nat) : (allVertices h).Nodup := by
  unfold allVertices
  rw [List.nodup_append]
  constructor
  · rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro l hl
      rw [List.pairwise_map]
      exact (List.nodup_finRange h).imp (fun hn he=>hn (congrArg Prod.snd (Sum.inl.inj he)))
    · exact (List.nodup_finRange 13).imp (by
        intro l m hn x hx y hy he
        obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,eb⟩ := List.mem_map.mp hy
        exact hn (congrArg Prod.fst (Sum.inl.inj (ea.trans (he.trans eb.symm)))))
  · constructor
    · simp
    · intro a ha b hb he
      obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp ha
      obtain ⟨i,hi,he'⟩ := List.mem_map.mp hm
      simp at hb
      rcases hb with h0|h1
      · have hz := he'.trans (he.trans h0); cases hz
      · have hz := he'.trans (he.trans h1); cases hz

def decode (h : Nat) (v : Fin (13*h+2)) : Vertex h :=
    (allVertices h).get ⟨v.val,by rw [allVertices_length]; exact v.isLt⟩

theorem decode_injective (h : Nat) :
    ∀ v w, decode h v=decode h w → v=w := by
  intro v w he
  unfold decode at he
  rw [List.get_eq_getElem,List.get_eq_getElem] at he
  exact Fin.ext ((List.Nodup.getElem_inj (allVertices_nodup h)).mp he)

theorem decode_surjective (h : Nat) (a : Vertex h) : ∃ v, decode h v=a := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (allVertices_mem h a)
  let v : Fin (13*h+2) := ⟨i.val,by have h1:=i.isLt; have hlen:=allVertices_length h; omega⟩
  exact ⟨v,hi⟩

def layerSig (h : Nat) (v : Fin (13*h+2)) : List (Fin 13 × Bool) :=
  (((List.finRange 13).filter (fun c=>decide (decode h v∈mainMembers h c))).map (fun c=>(c,false))) ++
  (((List.finRange 13).filter (fun c=>decide (decode h v∈extraMembers h c))).map (fun c=>(c,true)))

theorem main_mem (h : Nat) (v : Fin (13*h+2)) (c : Fin 13) :
    (c,false)∈layerSig h v ↔ decode h v∈mainMembers h c := by
  simp [layerSig,List.mem_map,List.mem_filter,List.mem_finRange]
theorem extra_mem (h : Nat) (v : Fin (13*h+2)) (c : Fin 13) :
    (c,true)∈layerSig h v ↔ decode h v∈extraMembers h c := by
  simp [layerSig,List.mem_map,List.mem_filter,List.mem_finRange]

theorem onePerColour (h : Nat) (v : Fin (13*h+2)) :
    GraphSignature.onePerColour (layerSig h v) := by
  intro c a b ha hb
  cases a <;> cases b
  · rfl
  · exfalso
    exact layer_disjoint c (decode h v) ⟨(main_mem h v c).mp ha,(extra_mem h v c).mp hb⟩
  · exfalso
    exact layer_disjoint c (decode h v) ⟨(main_mem h v c).mp hb,(extra_mem h v c).mp ha⟩
  · rfl

theorem pair_intersection (h : Nat) (v w : Fin (13*h+2)) :
    SunflowerReplacement.intersection (layerSig h v) (layerSig h w) := by
  obtain ⟨c,hc⟩ := pair_cover (decode h v) (decode h w)
  rcases hc with ⟨hv,hw⟩|⟨hv,hw⟩
  · exact ⟨(c,false),(main_mem h v c).mpr hv,(main_mem h w c).mpr hw⟩
  · exact ⟨(c,true),(extra_mem h v c).mpr hv,(extra_mem h w c).mpr hw⟩

theorem incidence_filter {A B : Type} [DecidableEq B] (l : B) (xs : List A) (f : A→List B) :
    SunflowerReplacement.incidence l (xs.map f)=(xs.filter (fun a=>decide (l∈f a))).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases he : l∈f a <;> simp [SunflowerReplacement.incidence,he,ih] <;> omega

theorem main_incidence (h : Nat) (c : Fin 13) :
    SunflowerReplacement.incidence (c,false) ((GraphSignature.vertexList (13*h+2)).map (layerSig h))≤
      (mainMembers h c).length := by
  rw [incidence_filter]
  let S := (GraphSignature.vertexList (13*h+2)).filter (fun v=>decide ((c,false)∈layerSig h v))
  have hnd : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have hd : (S.map (decode h)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hnd.imp (fun h he=>h (decode_injective _ _ _ he))
  have hsub : S.map (decode h) ⊆ mainMembers h c := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (main_mem h v c).mp (of_decide_eq_true (List.mem_filter.mp hv).2)
  have he := hd.length_le_of_subset hsub
  simpa only [List.length_map,S] using he

theorem extra_incidence (h : Nat) (c : Fin 13) :
    SunflowerReplacement.incidence (c,true) ((GraphSignature.vertexList (13*h+2)).map (layerSig h))≤
      (extraMembers h c).length := by
  rw [incidence_filter]
  let S := (GraphSignature.vertexList (13*h+2)).filter (fun v=>decide ((c,true)∈layerSig h v))
  have hnd : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have hd : (S.map (decode h)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hnd.imp (fun h he=>h (decode_injective _ _ _ he))
  have hsub : S.map (decode h) ⊆ extraMembers h c := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (extra_mem h v c).mp (of_decide_eq_true (List.mem_filter.mp hv).2)
  have he := hd.length_le_of_subset hsub
  simpa only [List.length_map,S] using he

theorem layer_rank_bound (h : Nat) (hh : 1≤h) (c : Fin 13) :
    SunflowerReplacement.rankSum ([(c,false),(c,true)])
      ((GraphSignature.vertexList (13*h+2)).map (layerSig h))≤4*h := by
  have h1:=main_incidence h c
  have h2:=extra_incidence h c
  have hcap:=rank_cap h hh c
  simp only [SunflowerReplacement.rankSum,Nat.add_zero]
  omega

/-- Explicit symbolic conventional upper bound for every h≥1. -/
theorem conventional_upper (h : Nat) (hh : 1≤h) :
    ∃ colour : Fin (13*h+2)→Fin (13*h+2)→Fin 13,
      (∀ v w,colour v w=colour w v) ∧
      ∀ (c : Fin 13) (R : Fin (13*h+2)→Fin (13*h+2)→Prop),
        GeneralForest.Tree.GraphTree R → GeneralForest.Tree.graphColourEdges colour c R≤4*h := by
  letI : NeZero (13*h+2) := ⟨by omega⟩
  let colour := GraphSignature.symColour (layerSig h) (pair_intersection h)
  have hs : ∀ v w, colour v w=colour w v := GraphSignature.symColour_symmetric _ _
  refine ⟨colour,hs,?_⟩
  intro c R hR
  have htree := (GeneralForest.Tree.monochromatic_tree_exact_conventional colour hs c).1 R hR
  have hrank := GraphSignature.reverse_numeric_rank_bound (layerSig h) (onePerColour h)
    (pair_intersection h) c [false,true] (by decide) (by intro v l hm; cases l <;> simp)
  change _ ≤ SunflowerReplacement.rankSum [(c,false),(c,true)]
    ((GraphSignature.vertexList (13*h+2)).map (layerSig h)) at hrank
  exact Nat.le_trans htree (Nat.le_trans hrank (layer_rank_bound h hh c))

#print axioms decode_injective
#print axioms decode_surjective
#print axioms layer_rank_bound
#print axioms conventional_upper
end FamilyTreeUpper
