import Fano2426Compact

namespace ShanDenseSearch.Fano2426Compact
open ShanDenseSemantics Fano12 Fano13

private theorem fr_axes : ∀ R ∈ FR, R ⊆ fAxes := by
  have val : FR.all (fun r => r.all fAxes.contains) = true := by decide +kernel
  intro R hR b hb
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp val R hR) b hb)

private theorem ar_axes : ∀ S ∈ AR, S ⊆ aAxes := by
  have val : AR.all (fun s => s.all aAxes.contains) = true := by decide +kernel
  intro S hS b hb
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp val S hS) b hb)

private theorem comp_f_axes : ∀ p ∈ compactRoster, p.1 ⊆ fAxes := by
  have val : compactRoster.all (fun p => p.1.all fAxes.contains) = true := by decide +kernel
  intro p hp b hb
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp val p hp) b hb)

private theorem canonical12_actual {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=12) (hw : 6 ≤ w) :
    ∃ R ∈ FR, ∃ S ∈ AR, ∃ G E' : List Mask,
      FanoSemanticRow m 2 w G E' ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h ha hw
  have bsub := (choose_spec.mp hB).1.subset
  have asub := (choose_spec.mp hA).1.subset
  obtain ⟨n,R,hR,no,fix,hp⟩ := orbit_transport Fcheck hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fix asub]
  obtain ⟨h1,fit1⟩ := row_transport h no bsub asub hp ap hit
  have rsub : R ⊆ fAxes := by
    have cover : FR.all (fun rs => rs.all fAxes.contains) = true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hR) v hv)
  obtain ⟨q,S,hS,qo,qfix,qp⟩ := orbit_transport Acheck hA
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed qfix rsub]
  obtain ⟨h2,fit2⟩ := row_transport h1 qo rsub asub rp qp fit1
  exact ⟨R,hR,S,hS,_,_,h2,fit2⟩



private theorem one_pick {m w : Nat} {H E R S : List Mask} (h : FanoSemanticRow m 2 w H E)
    (hR : R ∈ FR) (hS : S ∈ AR) (hit : Hits R S H)
    (off : ∀ z ∈ compactRoster, DomainExcluded z.1 z.2) : False := by
  have full : (R,S) ∈ fullRoster := List.mem_flatMap.mpr ⟨R,hR,List.mem_map.mpr ⟨S,hS,rfl⟩⟩
  obtain ⟨p,_,ok⟩ := zip_sound list_length_exact.2.2 finite_plan_pass full
  unfold validPick at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cf,ca,bf,ba,bt,epf,epa⟩ := ok
  let nf := fMaps[p.fMap]
  let na := AM[p.aMap]
  let z := compactRoster[p.target]
  have hz : z ∈ compactRoster := List.getElem_mem bt
  have fp : (p.subF.map (ren nf)).Perm z.1 := by
    apply List.isPerm_iff.mp
    simpa [nf,z,Array.getElem?_eq_getElem bf,List.getElem?_eq_getElem bt] using epf
  have ap : (p.subA.map (ren na)).Perm z.2 := by
    apply List.isPerm_iff.mp
    simpa [na,z,Array.getElem?_eq_getElem ba,List.getElem?_eq_getElem bt] using epa
  have fn : moveOK nf = true ∧ fixOK aAxes nf = true := by
    have hm : nf ∈ fMaps.toList := by
      exact Array.getElem_mem_toList bf
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp Fmoves nf hm)
  have an : moveOK na = true ∧ fixOK fAxes na = true := by
    have hm : na ∈ AM.toList := by
      exact Array.getElem_mem_toList ba
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp Amoves na hm)
  have sf : p.subF ⊆ R := fun b hb => List.contains_iff_mem.mp (List.all_eq_true.mp cf b hb)
  have sa : p.subA ⊆ S := fun b hb => List.contains_iff_mem.mp (List.all_eq_true.mp ca b hb)
  have sy : p.subA ⊆ aAxes := sa.trans (ar_axes S hS)
  have ap0 : (p.subA.map (ren nf)).Perm p.subA := by rw [map_fixed fn.2 sy]
  have op : Hits p.subF p.subA H :=
    ⟨fun b hb => hit.1 b (sf hb),fun b hb => hit.2 b (sa hb)⟩
  obtain ⟨h1,hit1⟩ := row_transport h fn.1 (sf.trans (fr_axes R hR)) sy fp ap0 op
  have zx : z.1 ⊆ fAxes := comp_f_axes z hz
  have fp1 : (z.1.map (ren na)).Perm z.1 := by rw [map_fixed an.2 zx]
  obtain ⟨h2,hit2⟩ := row_transport h1 an.1 zx sy fp1 ap hit1
  exact off z hz (coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue)
    (fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht)) hit2


/-- The same 24 checked physical coverage inputs also suffice for the
    (25,2,7) profile. The canonical relabeling retains the actual row. -/
theorem fano2527_of_compact (off : ∀ z ∈ compactRoster, DomainExcluded z.1 z.2)
    {H E : List Mask} (h : FanoSemanticRow 25 2 7 H E) : False := by
  obtain ⟨R,hR,S,hS,G,E',row,hits⟩ := canonical12_actual h (by decide) (by decide)
  exact one_pick row hR hS hits off

theorem both_rows_of_compact (off : ∀ z ∈ compactRoster, DomainExcluded z.1 z.2) :
    (∀ {H E : List Mask}, FanoSemanticRow 24 2 6 H E → False) ∧
    (∀ {H E : List Mask}, FanoSemanticRow 25 2 7 H E → False) :=
  ⟨fun h => fano2426_of_compact off h, fun h => fano2527_of_compact off h⟩

#print both_rows_of_compact
#print axioms both_rows_of_compact
end ShanDenseSearch.Fano2426Compact
