import U3NFinal
namespace ShanDenseSemantics.PaschW1Normalize
open ShanDenseSearch PaschU3Norm

def reps (d : Nat) : List Mask :=
  if d=73 then [3073,3074,3136,3200] else [3073,3074,3080,3136]
def options (d : Nat) : List Mask := ((paschSlots [d]).filter Prod.fst).flatMap Prod.snd
def look (d t : Nat) :=
    (fixedBook d).find? (fun pq => (reps d).contains (renameMask (roleN pq.1) t))

private theorem verified : ([73,193] : List Nat).all (fun d => (options d).all
    (fun t => (look d t).isSome)) = true := by decide +kernel
private theorem maskKind : ([73,193] : List Nat).all (fun d => (reps d).all
    (hasTwoOn paschF)) = true := by decide +kernel

theorem filtered_eq {m v : Nat} {K D E : List Mask} (h : BBPhysical m 3 1 v K D E)
    {r : Mask} (hr : r ∈ E) (ht : hasTwoOn paschF r = true) :
    E.filter (hasTwoOn paschF) = [r] := by
  have h1 := h.countF
  have ep : (fun t => hasTwoOn paschF t == true) = hasTwoOn paschF := by funext t; cases hasTwoOn paschF t <;> rfl
  rw [ep] at h1
  rw [List.countP_eq_length_filter] at h1
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp h1
  have hm : r ∈ E.filter (hasTwoOn paschF) := List.mem_filter.mpr ⟨hr,ht⟩
  simp only [hy,List.mem_singleton] at hm
  exact hm ▸ hy

/-- A physical u=3,w=1 witness transports to one of eight D/F-edge representatives;
    the extra F-edge list is exactly the singleton shown. -/
theorem physical_w1 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 1 v H D E) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ reps d, ∃ K E',
      BBPhysical m 3 1 v K [d] E' ∧ E'.filter (hasTwoOn paschF) = [r] := by
  obtain ⟨d,hd,K,E',hp⟩ := physical_twoD h
  have hc := hp.countF
  have ep : (fun t => hasTwoOn paschF t == true) = hasTwoOn paschF := by funext t; cases hasTwoOn paschF t <;> rfl
  rw [ep] at hc
  rw [List.countP_eq_length_filter] at hc
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp hc
  have hm : t ∈ E'.filter (hasTwoOn paschF) := by simp [ht]
  obtain ⟨he,hf⟩ := List.mem_filter.mp hm
  have pc : Pasch25U2W0Audit.PaschCompletion K [d] E' :=
    ⟨hp.nodup,hp.triples,hp.linear,hp.noFour,hp.residue,hp.deg,hp.perm,hp.pureA,hp.pureF⟩
  obtain ⟨Z,fit,eqE,_⟩ := pc.fits
  obtain ⟨z,hz,ezt⟩ := List.mem_map.mp (eqE.mem_iff.mpr he)
  have sep : ∀ i ∈ paschA, i ∉ paschF := fun i ha hF =>
    Nat.not_le_of_lt (mem_paschA.mp ha) (mem_paschF.mp hF).1
  have tags := fit.tag_property (P := fun b u => b = hasTwoOn paschF u) (slot_tag_hasTwoOn sep)
  have opt := fit.tag_property (P := fun b u => b = true → u ∈ options d)
    (fun s sh q qh sk => List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr ⟨sh,sk⟩,qh⟩)
  have hopt : t ∈ options d := ezt ▸ opt z hz ((tags z hz).trans (ezt ▸ hf))
  have ck := List.all_eq_true.mp (List.all_eq_true.mp verified d hd) t hopt
  cases hh : look d t with
  | none => simp [hh] at ck
  | some pq =>
    change (fixedBook d).find? _ = some pq at hh
    have hpq := List.mem_of_find?_eq_some hh
    have hy := List.find?_some hh
    have hr : renameMask (roleN pq.1) t ∈ reps d := List.contains_iff_mem.mp hy
    let r := renameMask (roleN pq.1) t
    have book : checkedBook d = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · exact books73
      · exact books193
    have phys := act_sound (List.all_eq_true.mp book pq hpq) hp
    have rk := List.all_eq_true.mp (List.all_eq_true.mp maskKind d hd) r hr
    exact ⟨d,hd,r,hr,_,_,phys,filtered_eq phys (List.mem_map.mpr ⟨t,he,rfl⟩) rk⟩

#print axioms physical_w1
end ShanDenseSemantics.PaschW1Normalize
