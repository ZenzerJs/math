import Fano12RecoveredA
import Fano12RecoveredF
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def urgentCheck12 (L : List Mask) (row : Nat × Nat × Nat) : Bool :=
  let small := choose 6 L
  (row.1 < small.length) && (row.2.1 < fMaps.size) &&
    witness fMaps FU fAxes (small[row.1]?.getD []) row.2

theorem urgent_witnesses12 :
    (choose 7 fAxes).length = FWU.length ∧
    (List.zipWith urgentCheck12 (choose 7 fAxes) FWU).all id = true := by decide +kernel

theorem urgent_cover12 {L : List Mask} (h : L ∈ choose 7 fAxes) :
    ∃ B : List Mask, B.Sublist L ∧ ∃ n R, R ∈ FU ∧
      moveOK n = true ∧ fixOK aAxes n = true ∧ (B.map (ren n)).Perm R := by
  obtain ⟨w,_,good⟩ := zip_sound urgent_witnesses12.1 urgent_witnesses12.2 h
  unfold urgentCheck12 at good
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨bnd,bm⟩,ht⟩ := good
  have is : w.1 < (choose 6 L).length := by simpa using bnd
  have mb : w.2.1 < fMaps.size := by simpa using bm
  dsimp [witness] at ht
  simp only [Bool.and_eq_true,Array.getElem?_eq_getElem mb,Option.getD_some,
    List.getElem?_eq_getElem is] at ht
  have jr : w.2.2 < FU.length := by simpa using ht.1
  have bs := (choose_spec.mp (List.getElem_mem is)).1
  have z := fCheck
  unfold check at z
  simp only [Bool.and_eq_true] at z
  have ok := List.all_eq_true.mp z.1.1.1 _ (List.getElem_mem (l:=fMaps.toList)
    (n:=w.2.1) (by simpa using mb))
  simp only [Array.getElem_toList,Bool.and_eq_true] at ok
  exact ⟨(choose 6 L)[w.1],bs,fMaps[w.2.1],FU[w.2.2],List.getElem_mem jr,
    ok.1,ok.2,List.isPerm_iff.mp (by simpa [List.getElem?_eq_getElem jr] using ht.2)⟩

theorem canonical_seven {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=12) (hw : 7 ≤ w) :
    ∃ R ∈ FU, ∃ S ∈ AR, ∃ G : List Mask,
      Coherent 4 G ∧ seed.Nodup ∧ seed ⊆ G ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h ha hw
  have bsub := (choose_spec.mp hB).1.subset
  have asub := (choose_spec.mp hA).1.subset
  obtain ⟨C,hC,n,R,hR,no,fix,hp⟩ := urgent_cover12 hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fix asub]
  have hit' : Hits C A H := ⟨fun x hx => hit.1 x (hC.subset hx),hit.2⟩
  obtain ⟨h1,fit1⟩ := row_transport h no (hC.subset.trans bsub) asub hp ap hit'
  have rsub : R ⊆ fAxes := by
    have cover : FU.all (fun rs => rs.all fAxes.contains) = true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hR) v hv)
  obtain ⟨q,S,hS,qo,qfix,qp⟩ := orbit_transport Acheck hA
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed qfix rsub]
  obtain ⟨h2,fit2⟩ := row_transport h1 qo rsub asub rp qp fit1
  exact ⟨R,hR,S,hS,_,coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue,
    by decide,fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht),fit2⟩

theorem canonical12 {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=12) (hw : 6 ≤ w) :
    ∃ R ∈ FR, ∃ S ∈ AR, ∃ G : List Mask,
      Coherent 4 G ∧ seed.Nodup ∧ seed ⊆ G ∧ Hits R S G := by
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
  exact ⟨R,hR,S,hS,_,coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue,
    by decide,fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht),fit2⟩

def DomainExcluded (R S : List Mask) : Prop :=
  ∀ {G : List Mask}, Coherent 4 G → seed ⊆ G → Hits R S G → False

theorem fano2527_by_51_domains (off : ∀ R ∈ FU, ∀ S ∈ AR, DomainExcluded R S)
    {H E : List Mask} (h : FanoSemanticRow 25 2 7 H E) : False := by
  obtain ⟨R,hR,S,hS,G,coh,_,sub,hit⟩ := canonical_seven h (by decide) (by decide)
  exact off R hR S hS coh sub hit

theorem both12_by_domains (off : ∀ R ∈ FR, ∀ S ∈ AR, DomainExcluded R S) :
    (∀ {H E : List Mask}, FanoSemanticRow 24 2 6 H E → False) ∧
    (∀ {H E : List Mask}, FanoSemanticRow 25 2 7 H E → False) := by
  have kill {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
      (ha : m-4-2-w=12) (hw : 6≤w) : False := by
    obtain ⟨R,hR,S,hS,G,coh,_,sub,hit⟩ := canonical12 h ha hw
    exact off R hR S hS coh sub hit
  exact ⟨fun h=>kill h (by decide) (by decide),fun h=>kill h (by decide) (by decide)⟩

theorem exact_counts : (choose 12 aAxes).length=455 ∧ (choose 6 fAxes).length=84 ∧
    (choose 7 fAxes).length=36 ∧ AR.length=17 ∧ FR.length=17 ∧ FU.length=3 := by decide +kernel

#print axioms fano2527_by_51_domains
#print axioms both12_by_domains

end ShanDenseSearch.Fano12
