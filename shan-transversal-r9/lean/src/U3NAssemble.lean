import U3NDefs
namespace ShanDenseSemantics.PaschU3Norm
open ShanDenseSearch
theorem physical_18_of_tables {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 3 v H D E)
    (bookOK : ∀ d ∈ [73,193], checkedBook d = true)
    (canonOK : ∀ d ∈ [73,193], checkedCanon d = true)
    (points : ∀ d ∈ [73,193], ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, ∀ k ∈ List.range 8, pointOK d i j k = true) :
    ∃ d ∈ ([73,193] : List Nat), ∃ c ∈ can18 d, ∃ K E', BBPhysical m 3 3 v K [d] E' ∧ owners c ⊆ K := by
  obtain ⟨d,hd,K,E',h'⟩ := physical_twoD h
  obtain ⟨d1,eq,_,hs⟩ := physical_three_owners h'
  obtain ⟨i,hi,h0⟩ := hs 8448 (by decide)
  obtain ⟨j,hj,h1⟩ := hs 4608 (by decide)
  obtain ⟨k,hk,h2⟩ := hs 3072 (by decide)
  have hsub : threeMasks i j k ⊆ K := by
    intro t ht
    simp only [threeMasks,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  let code := pointCode d i j k
  have ht := points d hd i hi j hj k hk
  change (match (fixedBook d)[code%200]? with
    | none => false
    | some pq => (canon d).contains (code/200) && ((threeMasks i j k).map (renameMask (roleN pq.1))).isPerm (owners (code/200))) = true at ht
  cases he : (fixedBook d)[code%200]? with
  | none =>
    rw [he] at ht
    exact Bool.noConfusion ht
  | some pq =>
    have ok : (canon d).contains (code/200) = true ∧ ((threeMasks i j k).map (renameMask (roleN pq.1))).isPerm (owners (code/200)) = true := by
      apply Bool.and_eq_true_iff.mp
      rw [he] at ht
      exact ht
    have inC := List.contains_iff_mem.mp ok.1
    have actYes := List.all_eq_true.mp (bookOK d hd) pq (List.mem_of_getElem? he)
    have phys := act_sound actYes h'
    have ob : owners (code/200) ⊆ K.map (renameMask (roleN pq.1)) := by
      intro x hx
      obtain ⟨t,hm,eq⟩ := List.mem_map.mp ((List.isPerm_iff.mp ok.2).mem_iff.mpr hx)
      exact List.mem_map.mpr ⟨t,hsub hm,eq⟩
    have two := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (canonOK d hd) _ inC)
    have ss : (owners (code/200) ++ paschPartialSeed [d]) ⊆ K.map (renameMask (roleN pq.1)) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ob hx
      · exact phys.perm.mem_iff.mp (List.mem_append_left _ hx)
    have seed := seedOK_of_coherent (coherent_of_semantics phys.triples phys.linear phys.noFour phys.residue) (fun _ hx=>ss hx) (of_decide_eq_true two.1)
    have hgood : (can18 d).contains (code/200) = true := by
      rcases Bool.or_eq_true_iff.mp two.2 with a | a
      · exact a
      · rw [seed] at a
        exact Bool.noConfusion a
    exact ⟨d,hd,code/200,List.contains_iff_mem.mp hgood,_,_,phys,ob⟩
#print axioms physical_18_of_tables
end ShanDenseSemantics.PaschU3Norm

