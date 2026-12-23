import PaschU3DegreeCutA
namespace ShanDenseSemantics.Pasch033
open ShanDenseSearch PaschU3Norm PaschDegreeCut
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def rootOld : List Mask := paschPartialSeed [193] ++ threeMasks 0 3 3
def opts0 : List Mask := [529,1041,2065,4113,545,1057,2081,4129]
def opts3 : List Mask := [266,8202,268,8204,328,8264,392,8328]

theorem rootF {H : List Mask} (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) :
    threeMasks 0 3 3 ⊆ H := by
  intro x hx
  change x ∈ [8449,4616,3080] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem base_subset {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) : rootOld ⊆ H := by
  intro x hx
  rcases List.mem_append.mp hx with hs | hf
  · exact h.perm.mem_iff.mp (List.mem_append_left _ hs)
  · exact rootF a b c hf

theorem forc {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) (i : Label) (xs : List Mask)
    (less : ((stockA [193] rootOld (xs ++ [])).filter (fun t => t.testBit i.val)).length < 4) :
    ∃ t ∈ xs, t ∈ H := by
  have hF := allF_in_prefix h (i:=0) (j:=3) (k:=3) (by decide) (by decide) (by decide) (rootF a b c)
  exact physical_degree_hitsA h (by decide +kernel : rootOld.Nodup) (base_subset h a b c)
    (fun _ ht => List.mem_append_left _ ht) (ban:=[]) (by simp)
    (fun t ht he => List.mem_append_right _ (hF t ht he)) i less

theorem force0 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) : ∃ t ∈ opts0, t ∈ H :=
  forc h a b c 0 opts0 (by decide +kernel)
theorem force3 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) : ∃ t ∈ opts3, t ∈ H :=
  forc h a b c 3 opts3 (by decide +kernel)
#print axioms force0
#print axioms force3
end ShanDenseSemantics.Pasch033

