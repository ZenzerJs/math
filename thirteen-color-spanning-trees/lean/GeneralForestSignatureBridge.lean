import GeneralForest
import GraphSignature
namespace GeneralForest.SignatureBridge
variable {N K : Nat}
local notation "V" => Fin N
local notation "C" => Fin K
open GeneralForest
theorem signature_connected_iff (colour : V → V → C) (c : C) (v w : V) :
    GraphSignature.Connected colour c v w ↔ Reach (colourRel colour c) v w := by
  constructor
  · intro h
    induction h with
    | refl => exact reach_refl _ _
    | step he _ ih => exact reach_trans (reach_edge he) ih
  · intro h
    obtain ⟨n,hp⟩ := h
    induction hp with
    | nil => exact GraphSignature.Connected.refl _
    | cons he _ ih => exact GraphSignature.Connected.step he ih
theorem roots_exact (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v)
    (c : C) (v w : V) :
    components colour c v = components colour c w ↔ GraphSignature.Connected colour c v w := by
  constructor
  · intro h
    exact (signature_connected_iff colour c v w).mpr (reach_of_root_eq (colourRel_symm colour hs c) h)
  · intro h
    exact root_eq_of_reach (colourRel_symm colour hs c) ((signature_connected_iff colour c v w).mp h)
theorem positive_bucket_iff (f : V → V) (l : V) :
    0 < (bucket f l).length ↔ l ∈ (List.finRange N).map f := by
  rw [List.length_pos_iff]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
    exact List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩
  · intro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hv,decide_eq_true he⟩)
theorem count_eq_distinct (f : V → V) :
    componentCount f = GraphSignature.distinctCount (GraphSignature.vertexList N) f := by
  let active := (List.finRange N).filter (fun l => decide (0 < (bucket f l).length))
  let names := GraphSignature.uniqueList ((List.finRange N).map f)
  have ha : componentCount f = active.length := by
    unfold componentCount
    rw [List.filter_map,List.length_map]
    rfl
  have hsub : active ⊆ names := by
    intro l hl
    exact (GraphSignature.mem_uniqueList _ _).mpr ((positive_bucket_iff f l).mp (of_decide_eq_true (List.mem_filter.mp hl).2))
  have hsub' : names ⊆ active := by
    intro l hl
    have hm := (GraphSignature.mem_uniqueList _ _).mp hl
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ((positive_bucket_iff f l).mpr hm)⟩
  have hd : active.Nodup := List.filter_sublist.nodup (List.nodup_finRange N)
  have hd' : names.Nodup := GraphSignature.uniqueList_nodup _
  rw [ha]
  exact Nat.le_antisymm (hd.length_le_of_subset hsub) (hd'.length_le_of_subset hsub')
theorem componentCount_eq_signature (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v) (c : C) :
    componentCount (components colour c) =
      GraphSignature.distinctCount (GraphSignature.vertexList N) (GraphSignature.componentNat colour c) := by
  rw [count_eq_distinct]
  apply Nat.le_antisymm
  · apply GraphSignature.distinctCount_mono
    intro v w h
    exact (roots_exact colour hs c v w).mpr ((GraphSignature.componentNat_exact hs c v w).mp h)
  · apply GraphSignature.distinctCount_mono
    intro v w h
    exact (GraphSignature.componentNat_exact hs c v w).mpr ((roots_exact colour hs c v w).mp h)
variable [NeZero N]
/-- Exact fixed-colour spanning parent-tree threshold using exactly the
component identifiers and distinct-count endpoint of GraphSignature. -/
theorem monochromatic_tree_exact_signature (colour : V → V → C)
    (hs : ∀ v w, colour v w = colour w v) (c : C) :
    (∀ (p : V → Option V) (ht : V → Nat), (∀ v w, p v = some w → ht w < ht v) →
      ((List.finRange N).filter (chosenColour colour c p)).length ≤
        N - GraphSignature.distinctCount (GraphSignature.vertexList N) (GraphSignature.componentNat colour c)) ∧
    (∃ p : V → Option V, ∃ ht : V → Nat, ∃ root : V,
      (∀ v, p v = none ↔ v = root) ∧ (∀ v w, p v = some w → ht w < ht v) ∧
      ((List.finRange N).filter (chosenColour colour c p)).length =
        N - GraphSignature.distinctCount (GraphSignature.vertexList N) (GraphSignature.componentNat colour c)) := by
  rw [← componentCount_eq_signature colour hs c]
  exact monochromatic_tree_exact colour hs c
#print axioms componentCount_eq_signature
#print axioms monochromatic_tree_exact_signature
end GeneralForest.SignatureBridge
