import Fano2427Join276
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def table : List Record := r276
theorem input_eq : table.map raw = choose 11 aAxes := by
  have axes_eq : aAxes = [9,17,33,65,10,18,34,66,12,20,36,68,72,80,96] := by decide +kernel
  unfold table
  rw [axes_eq]
  simpa only [List.nil_append,List.map_id_fun',id_eq] using src276
theorem all_ok : table.all okA=true := chk276
theorem compressed_exact {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) :
    ∃ R ∈ FU, ∃ S ∈ AU, ∃ G : List Mask, Coherent 4 G ∧ seed ⊆ G ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h (q:=7) (a:=11) (by decide) (by decide)
  have hb := (choose_spec.mp hB).1.subset
  have ha := (choose_spec.mp hA).1.subset
  obtain ⟨C,hC,n,R,hr,no,fi,fp⟩ := urgent_cover12 hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fi ha]
  obtain ⟨h1,hit1⟩ := row_transport h no (hC.subset.trans hb) ha fp ap
    ⟨fun p hp=>hit.1 _ (hC.subset hp),hit.2⟩
  obtain ⟨K,hK,q,S,hs,qo,fj,qp⟩ := transfer_table input_eq all_ok hA
  have rsub : R⊆ fAxes := by
    have cover : FU.all (fun rs=>rs.all fAxes.contains)=true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hr) v hv)
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed fj rsub]
  obtain ⟨h2,hit2⟩ := row_transport h1 qo rsub (hK.trans ha) rp qp
    ⟨hit1.1,fun p hp=>hit1.2 _ (hK hp)⟩
  exact ⟨R,hr,S,hs,_,coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue,
    fun t ht=>h2.perm.mem_iff.mp (List.mem_append_left _ ht),hit2⟩

theorem fano2427_by_33_domains (off : ∀ R∈FU, ∀ S∈AU, DomainExcluded R S)
    {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) : False := by
  obtain ⟨R,hr,S,hs,G,c,b,d⟩ := compressed_exact h
  exact off R hr S hs c b d
theorem count : FU.length*AU.length=33 := by decide +kernel
#print axioms fano2427_by_33_domains

end ShanDenseSearch.Fano2427Design
