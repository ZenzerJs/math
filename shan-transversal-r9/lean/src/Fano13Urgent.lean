import Fano13Orbit

namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0

def fUrgent : List (List Mask) := [[1536, 2304, 2560, 4608, 8704], [1536, 2304, 4608, 6144, 8448], [1536, 2304, 8448, 8704, 10240], [1536, 2560, 4608, 9216, 10240], [1536, 2560, 6144, 8448, 8704]]
def fUrWitness : List (Nat × Nat × Nat) := [(4,5,0),(2,3,1),(2,5,1),(3,3,2),(3,1,3),(3,4,3),(2,5,2),(2,2,1),(5,0,3),(4,4,0),(1,3,1),(1,5,1),(2,5,2),(0,3,1),(0,3,1),(0,5,1),(2,2,1),(1,5,2),(1,5,2),(0,2,1),(2,1,3),(2,4,3),(1,3,2),(3,0,1),(1,3,2),(1,3,2),(0,1,3),(0,1,3),(0,4,3),(4,2,0),(2,0,1),(4,0,4),(4,2,3),(0,0,1),(5,0,0),(0,5,0),(0,5,0),(0,5,0),(3,4,1),(4,4,4),(2,4,0),(5,2,2),(3,4,2),(2,4,0),(2,4,0),(2,4,1),(3,4,2),(4,2,3),(0,4,1),(1,4,2),(0,3,4),(0,3,4),(4,2,3),(1,4,4),(3,2,0),(1,0,4),(0,3,0),(0,3,0),(0,3,0),(3,1,1),(2,0,3),(2,2,4),(1,5,4),(2,0,3),(0,5,4),(1,0,3),(2,1,1),(4,1,0),(3,1,4),(0,1,1),(2,1,4),(5,0,2),(4,1,0),(2,1,2),(2,1,2),(4,0,0),(1,1,0),(3,2,2),(2,5,3),(4,3,3),(1,5,3),(0,2,2),(2,3,3),(0,0,2)]

def urgentCheck (L : List Mask) (row : Nat × Nat × Nat) : Bool :=
  let small := choose 5 L
  (row.1 < small.length) && (row.2.1 < fMaps.size) &&
    witness fMaps fUrgent fAxes (small[row.1]?.getD []) row.2

theorem urgent_witnesses :
    (choose 6 fAxes).length = fUrWitness.length ∧
    (List.zipWith urgentCheck (choose 6 fAxes) fUrWitness).all id = true := by decide +kernel

theorem urgent_cover {L : List Mask} (h : L ∈ choose 6 fAxes) :
    ∃ B : List Mask, B.Sublist L ∧ ∃ n R, R ∈ fUrgent ∧
      moveOK n = true ∧ fixOK aAxes n = true ∧ (B.map (ren n)).Perm R := by
  obtain ⟨w,_,good⟩ := zip_sound urgent_witnesses.1 urgent_witnesses.2 h
  unfold urgentCheck at good
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨bnd,bm⟩,ht⟩ := good
  have is : w.1 < (choose 5 L).length := by simpa using bnd
  have mb : w.2.1 < fMaps.size := by simpa using bm
  dsimp [witness] at ht
  simp only [Bool.and_eq_true,Array.getElem?_eq_getElem mb,Option.getD_some,
    List.getElem?_eq_getElem is] at ht
  have jr : w.2.2 < fUrgent.length := by simpa using ht.1
  have bs := (choose_spec.mp (List.getElem_mem is)).1
  have z := fCheck
  unfold check at z
  simp only [Bool.and_eq_true] at z
  have ok := List.all_eq_true.mp z.1.1.1 _ (List.getElem_mem (l:=fMaps.toList)
    (n:=w.2.1) (by simpa using mb))
  simp only [Array.getElem_toList,Bool.and_eq_true] at ok
  exact ⟨(choose 5 L)[w.1],bs,fMaps[w.2.1],fUrgent[w.2.2],List.getElem_mem jr,
    ok.1,ok.2,List.isPerm_iff.mp (by simpa [List.getElem?_eq_getElem jr] using ht.2)⟩

theorem canonical_six {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=13) (hw : 6 ≤ w) :
    ∃ R ∈ fUrgent, ∃ S ∈ aReps, ∃ G : List Mask,
      Coherent 4 G ∧ seed.Nodup ∧ seed ⊆ G ∧ Hits R S G := by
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
  exact ⟨R,hR,S,hS,_,coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue,
    by decide,fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht),fit2⟩

def UrgentNumeric : Prop :=
  ∀ R ∈ fUrgent, ∀ S ∈ aReps, ∃ plan fuel ix, FanoMRV.check 4 (block R S) plan fuel ix seed = true

theorem fano2526_of_30 (hc : UrgentNumeric) {H E : List Mask} (h : FanoSemanticRow 25 2 6 H E) :
    False := by
  obtain ⟨R,hR,S,hS,G,coh,nd,sub,hits⟩ := canonical_six h (by decide) (by decide)
  obtain ⟨plan,fuel,ix,ok⟩ := hc R hR S hS
  exact FanoMRV.impossible coh (block_hits hits) nd sub ok

#print axioms fano2526_of_30
end ShanDenseSearch.Fano13
