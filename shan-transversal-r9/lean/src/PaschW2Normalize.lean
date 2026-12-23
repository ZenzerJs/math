import PaschW2TableRows
namespace ShanDenseSemantics.PaschW2Normalize
open ShanDenseSearch PaschU3Norm

private theorem pair_len {E : List Mask} {m v} {H D : List Mask}
    (h : BBPhysical m 3 2 v H D E) : (E.filter (hasTwoOn paschF)).length = 2 := by
  have eq : (fun t => hasTwoOn paschF t == true) = hasTwoOn paschF := by
    funext t; cases hasTwoOn paschF t <;> rfl
  have hc := h.countF
  rwa [eq,List.countP_eq_length_filter] at hc

private theorem perm_two {F : List Mask} {a b : Mask}
    (hlen : F.length = 2) (hn : a ≠ b) (ha : a ∈ F) (hb : b ∈ F) :
    F.Perm [a,b] := by
  have he := List.eq_getElem_of_length_eq_two F hlen
  generalize F[0]'(by omega) = x at he
  generalize F[1]'(by omega) = y at he
  rw [he] at ha hb ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hn rfl)
  · exact .refl _
  · exact .swap _ _ _
  · exact False.elim (hn rfl)

private theorem normalize {m v d : Nat} {K E : List Mask} {a b : Mask}
    (hd : d ∈ ([73,193] : List Nat)) (hp : BBPhysical m 3 2 v K [d] E)
    (hab : a < b) (ha : a ∈ E.filter (hasTwoOn paschF)) (hb : b ∈ E.filter (hasTwoOn paschF)) :
    ∃ r ∈ reps d, ∃ L E', BBPhysical m 3 2 v L [d] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  have pc : Pasch25U2W0Audit.PaschCompletion K [d] E :=
    ⟨hp.nodup,hp.triples,hp.linear,hp.noFour,hp.residue,hp.deg,hp.perm,hp.pureA,hp.pureF⟩
  obtain ⟨Z,fit,eqE,_⟩ := pc.fits
  have sep : ∀ i ∈ paschA, i ∉ paschF := fun i ha hF =>
    Nat.not_le_of_lt (mem_paschA.mp ha) (mem_paschF.mp hF).1
  have tags := fit.tag_property (P := fun z u => z = hasTwoOn paschF u) (slot_tag_hasTwoOn sep)
  have opt := fit.tag_property (P := fun z u => z = true → u ∈ options d)
    (fun s sh q qh sk => List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr ⟨sh,sk⟩,qh⟩)
  have bits := Bool.and_eq_true_iff.mp (List.all_eq_true.mp options_good d hd)
  have memF (t) (ht : t ∈ E.filter (hasTwoOn paschF)) : t ∈ Fnums := by
    obtain ⟨he,hf⟩ := List.mem_filter.mp ht
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp (eqE.mem_iff.mpr he)
    have hopt : t ∈ options d := ez ▸ opt z hz ((tags z hz).trans (ez ▸ hf))
    exact List.contains_iff_mem.mp (List.all_eq_true.mp bits.1 t hopt)
  have good : Fnums.all (fun x => Fnums.all (rowOK d x)) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact rows73
    · exact rows193
  have chk := List.all_eq_true.mp (List.all_eq_true.mp good _ (memF _ ha)) _ (memF _ hb)
  have hn := List.nodup_append.mp (hp.perm.symm.nodup hp.nodup)
  have aE := (List.mem_filter.mp ha).1
  have bE := (List.mem_filter.mp hb).1
  have andis : a ∉ paschPartialSeed [d] := fun hh => hn.2.2 _ hh _ aE rfl
  have bndis : b ∉ paschPartialSeed [d] := fun hh => hn.2.2 _ hh _ bE rfl
  have nd : (a::b::paschPartialSeed [d]).Nodup :=
    List.nodup_cons.mpr ⟨by simp [Nat.ne_of_lt hab,andis],List.nodup_cons.mpr ⟨bndis,hn.1⟩⟩
  have sub : a::b::paschPartialSeed [d] ⊆ K := by
    apply List.cons_subset.mpr
    refine ⟨hp.perm.mem_iff.mp (List.mem_append_right _ aE),List.cons_subset.mpr ⟨hp.perm.mem_iff.mp (List.mem_append_right _ bE),?_⟩⟩
    exact fun _ ht => hp.perm.mem_iff.mp (List.mem_append_left _ ht)
  have ok := seedOK_of_coherent (coherent_of_semantics hp.triples hp.linear hp.noFour hp.residue) (fun _ hx=>sub hx) nd
  simp [rowOK,hab,ok] at chk
  obtain ⟨pq,hl,hr⟩ : ∃ pq, look d a b = some pq ∧ ordered (renameMask (roleN pq.1) a) (renameMask (roleN pq.1) b) ∈ reps d := by
    cases he : look d a b with
    | none => simp [he] at chk
    | some pq => exact ⟨pq,rfl,by simpa [he] using chk⟩
  have hpq : pq ∈ fixedBook d := List.mem_of_getElem? hl
  have book : checkedBook d = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact books73
    · exact books193
  have h' := act_sound (List.all_eq_true.mp book pq hpq) hp
  let f := renameMask (roleN pq.1)
  let r := ordered (f a) (f b)
  have hrep : r ∈ reps d := hr
  have mask := List.all_eq_true.mp bits.2 r hrep
  obtain ⟨⟨hlt,ht1⟩,ht2⟩ := Bool.and_eq_true_iff.mp mask |>.imp_left Bool.and_eq_true_iff.mp
  have m1 : f a ∈ E.map f := List.mem_map.mpr ⟨a,aE,rfl⟩
  have m2 : f b ∈ E.map f := List.mem_map.mpr ⟨b,bE,rfl⟩
  have ordmem : r.1 ∈ E.map f ∧ r.2 ∈ E.map f := by
    rcases Nat.le_total (f a) (f b) with h | h
    · simpa [r,ordered,Nat.min_eq_left h,Nat.max_eq_right h] using And.intro m1 m2
    · simpa [r,ordered,Nat.min_eq_right h,Nat.max_eq_left h] using And.intro m2 m1
  exact ⟨r,hrep,_,_,h',perm_two (pair_len h') (Nat.ne_of_lt (of_decide_eq_true hlt))
    (List.mem_filter.mpr ⟨ordmem.1,ht1⟩) (List.mem_filter.mpr ⟨ordmem.2,ht2⟩)⟩

theorem physical_w2 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ reps d, ∃ K E',
      BBPhysical m 3 2 v K [d] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,K,E',hp⟩ := physical_twoD h
  refine ⟨d,hd,?_⟩
  have le := pair_len hp
  obtain he := List.eq_getElem_of_length_eq_two _ le
  generalize (E'.filter (hasTwoOn paschF))[0]'(by omega) = a at he
  generalize (E'.filter (hasTwoOn paschF))[1]'(by omega) = b at he
  have ha : a ∈ E'.filter (hasTwoOn paschF) := by simp [he]
  have hb : b ∈ E'.filter (hasTwoOn paschF) := by simp [he]
  have hn : (E'.filter (hasTwoOn paschF)).Nodup := (List.nodup_append.mp (hp.perm.symm.nodup hp.nodup)).2.1.filter _
  rw [he] at hn
  have hne : a ≠ b := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · exact normalize hd hp lt ha hb
  · exact normalize hd hp gt hb ha

#print axioms physical_w2
end ShanDenseSemantics.PaschW2Normalize
