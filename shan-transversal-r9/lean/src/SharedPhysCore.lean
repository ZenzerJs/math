import Fano2426Compact
import Fano13Urgent
namespace ShanDenseSearch.SharedPhysical22
open ShanDenseSemantics Fano13 Fano12 Fano2426Compact
open Fano2423Orbit (seed)
set_option maxRecDepth 15000
set_option maxHeartbeats 0
def validShared (T : List AxisPair) (xy : AxisPair) (p : Pick) : Bool :=
  p.subF.all xy.1.contains &&
  (p.subA.all xy.2.contains &&
  (decide (p.fMap < fMaps.size) &&
  (decide (p.aMap < AM.size) &&
  (decide (p.target < T.length) &&
  (((p.subF.map (ren (fMaps[p.fMap]?.getD 0))).isPerm (T[p.target]?.getD ([],[])).1) &&
    ((p.subA.map (ren (AM[p.aMap]?.getD 0))).isPerm (T[p.target]?.getD ([],[])).2))))))

theorem transfer_shared {m w : Nat} {R S H E : List Mask} {T : List AxisPair} (p : Pick)
    (row : FanoSemanticRow m 2 w H E) (hit : Hits R S H)
    (hR : R ⊆ fAxes) (hS : S ⊆ aAxes) (tF : ∀ z ∈ T, z.1 ⊆ fAxes)
    (off : ∀ z ∈ T, DomainExcluded z.1 z.2) (ok : validShared T (R,S) p = true) : False := by
  unfold validShared at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cf,ca,bf,ba,bt,epf,epa⟩ := ok
  let nf := fMaps[p.fMap]
  let na := AM[p.aMap]
  let z := T[p.target]
  have hz : z ∈ T := List.getElem_mem bt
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
  have sy : p.subA ⊆ aAxes := sa.trans hS
  have ap0 : (p.subA.map (ren nf)).Perm p.subA := by rw [map_fixed fn.2 sy]
  have op : Hits p.subF p.subA H :=
    ⟨fun b hb => hit.1 b (sf hb),fun b hb => hit.2 b (sa hb)⟩
  obtain ⟨h1,hit1⟩ := row_transport row fn.1 (sf.trans hR) sy fp ap0 op
  have zx : z.1 ⊆ fAxes := tF z hz
  have fp1 : (z.1.map (ren na)).Perm z.1 := by rw [map_fixed an.2 zx]
  obtain ⟨h2,hit2⟩ := row_transport h1 an.1 zx sy fp1 ap hit1
  exact off z hz (coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue)
    (fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht)) hit2

abbrev PlanEntry := AxisPair × Pick
def testEntry (T : List AxisPair) (x : PlanEntry) := validShared T x.1 x.2
theorem roster_sound {T : List AxisPair} {entries : List PlanEntry}
    (checked : entries.all (testEntry T) = true)
    (tf : ∀ z ∈ T, z.1 ⊆ fAxes)
    (off : ∀ z ∈ T, DomainExcluded z.1 z.2)
    {m w : Nat} {H E R S : List Mask} (h : FanoSemanticRow m 2 w H E)
    (hb : R ⊆ fAxes) (ha : S ⊆ aAxes) (hit : Hits R S H)
    (mem : (R,S) ∈ entries.map Prod.fst) : False := by
  obtain ⟨⟨xy,p⟩,hxy,eq⟩ := List.mem_map.mp mem
  change xy = (R,S) at eq
  subst xy
  exact transfer_shared p h hit hb ha tf off (List.all_eq_true.mp checked _ hxy)
theorem sub_of_axis_table {ll : List (List Mask)} {L axes : List Mask}
    (eq : ll.all (fun v => v.all axes.contains) = true) (mem : L ∈ ll) : L ⊆ axes := by
  intro z hz
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp eq _ mem) _ hz)
#print axioms transfer_shared
#print axioms roster_sound
theorem canonical_subset_actual {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=13) (hw : 5 ≤ w) :
    ∃ R ∈ fReps, ∃ S ∈ aReps, ∃ G E' : List Mask,
      FanoSemanticRow m 2 w G E' ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h ha hw
  have bsub := (choose_spec.mp hB).1.subset
  have asub := (choose_spec.mp hA).1.subset
  obtain ⟨n,R,hR,no,fix,hp⟩ := orbit_transport fCheck hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fix asub]
  obtain ⟨h1,fit1⟩ := row_transport h no bsub asub hp ap hit
  have rsub : R ⊆ fAxes := by
    have cover : fReps.all (fun rs => rs.all fAxes.contains) = true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hR) v hv)
  obtain ⟨q,S,hS,qo,qfix,qp⟩ := orbit_transport aCheck hA
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed qfix rsub]
  obtain ⟨h2,fit2⟩ := row_transport h1 qo rsub asub rp qp fit1
  exact ⟨R,hR,S,hS,_,_,h2,fit2⟩
theorem canonical_six_actual {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=13) (hw : 6 ≤ w) :
    ∃ R ∈ fUrgent, ∃ S ∈ aReps, ∃ G E' : List Mask,
      FanoSemanticRow m 2 w G E' ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h ha hw
  have bsub := (choose_spec.mp hB).1.subset
  have asub := (choose_spec.mp hA).1.subset
  obtain ⟨C,hC,n,R,hR,no,fix,hp⟩ := urgent_cover hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fix asub]
  have hit' : Hits C A H := ⟨fun x hx => hit.1 x (hC.subset hx),hit.2⟩
  obtain ⟨h1,fit1⟩ := row_transport h no (hC.subset.trans bsub) asub hp ap hit'
  have rsub : R ⊆ fAxes := by
    have cover : fUrgent.all (fun rs => rs.all fAxes.contains) = true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hR) v hv)
  obtain ⟨q,S,hS,qo,qfix,qp⟩ := orbit_transport aCheck hA
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed qfix rsub]
  obtain ⟨h2,fit2⟩ := row_transport h1 qo rsub asub rp qp fit1
  exact ⟨R,hR,S,hS,_,_,h2,fit2⟩

end ShanDenseSearch.SharedPhysical22
