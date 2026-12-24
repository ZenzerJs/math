import UniversalCross
namespace UniversalExact
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross GeneralForest GeneralForest.Tree

def crossingTest (n k : Nat) : Prop := 1≤k ∧ 3*(k-1)<n-1 ∧
    13*((2*k)*(k-1))<n*((n-1)+5*(k-1)) ∧
    9*cap k+4*((k-1)*(k-2))<(n-1)*(n-2)

theorem universal_component_contradiction {n k : Nat} (htest : crossingTest n k)
    (f : LayerMap n) (hc : covers f) (hr : ∀ c,rank (f c)≤k-1) : False := by
  classical
  obtain ⟨hk,hn,hcost,hstrict⟩ := htest
  obtain ⟨v,hv⟩ := four_list_K k hk hn hcost f hc hr
  obtain ⟨p,t,htm,hts,henum,hassign,hpart,hcover⟩ := actual_assignmentK k hk f hc hr v hv
  let X := (vs n).erase v
  let A := ActiveSignature.activeColours f v
  let B := cs.filter (fun c=> !(decide (1<size (f c) (f c v))))
  let a (i : Fin 4) := size (f (t i)) (f (t i) v)-1
  let b (i : Fin 4) := counts (X.map p) i
  let g (c : Fin 13) := layerCross X p (f c)
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have Xlen : X.length=n-1 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hA : A.length=4 := by simpa [ActiveSignature.sig,A] using hv
  have hB : B.length=9 := by
    have hh := sn_filter_split cs (fun c=>decide (1<size (f c) (f c v))) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hh
    change cs.length*1=A.length*1+B.length*1 at hh
    have hlen : cs.length=13 := rfl
    omega
  have ha (i : Fin 4) : 1≤a i := by
    have hh := htm i
    have hl := of_decide_eq_true (List.mem_filter.mp hh).2
    unfold a
    omega
  have hak (i : Fin 4) : a i≤k-1 := by
    unfold a
    have hs := size_bound (f (t i)) k (hr (t i)) hk (f (t i) v)
    omega
  have hsumA (r : Fin 13→Nat) : sn A r=sn (List.finRange 4) (fun i=>r (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have ht (i : Fin 4) : g (t i)+b i*(b i-1)≤(k-1)*(k-2) := by
    have hh := throughK k hk v p i (f (t i)) (hr (t i)) (by intro w hw; have he := hassign w; rw [hw] at he; exact he.symm)
    change g (t i)+b i*(b i-1)≤a i*(a i-1)+cap (k-a i) at hh
    exact Nat.le_trans hh (through_uniform_phi k (a i) (ha i) (hak i))
  have hta := sn_le (List.finRange 4) _ _ (fun i _=>ht i)
  rw [sn_add,←hsumA,sn_const] at hta
  change sn A g+within (X.map p)≤4*((k-1)*(k-2)) at hta
  have hob := sn_le B g (fun _=>cap k) (fun c _=>general_capK k hk X hX p (f c) (hr c))
  rw [sn_const,hB] at hob
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen] at hw
  have he : (n-1-1)=n-2 := by omega
  rw [he] at hw
  omega

theorem universal_actual_lower {n k : Nat} [NeZero n] (htest : crossingTest n k)
    (colour : Colouring n 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13,∃ R : Fin n→Fin n→Prop,GraphTree R ∧ k≤graphColourEdges colour c R := by
  classical
  have hk := htest.1
  apply Classical.byContradiction
  intro hn
  have hr (c : Fin 13) : rank (components colour c)≤k-1 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh : graphColourEdges colour c R≤k-1 := by
      apply Classical.byContradiction; intro h; exact hn ⟨c,R,hR,by omega⟩
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by intro v w; exact ⟨colour v w,components_consistent colour hs v w⟩
  exact universal_component_contradiction htest (actualLayers colour) hc hr

theorem universal_exact (n k : Nat) (hn : 3≤n) (htest : crossingTest n k) (hF : TreeUpperRestriction.F n=k) : SmallExact.Exact n k := by
  letI : NeZero n := ⟨by omega⟩
  constructor
  · exact universal_actual_lower htest
  · rw [←hF]
    exact TreeUpperRestriction.upper_all n hn

def jumpN (h : Nat) (b : Fin 4) : Nat := 13*h+([1,3,6,10] : List Nat).get b
def jumpK (h : Nat) (b : Fin 4) : Nat := 4*h+b.val

theorem finite_cross_scan : ∀ h : Fin 14, ∀ b : Fin 4,
    crossingTest (jumpN h.val b) (jumpK h.val b) ↔
      (h.val=0 ∧ b≠0) ∨ (1≤h.val ∧ h.val≤11 ∧ b=0) ∨ (1≤h.val ∧ h.val≤4 ∧ b=3) := by
  unfold crossingTest
  decide

theorem exact3 : SmallExact.Exact 3 1 := universal_exact 3 1 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact6 : SmallExact.Exact 6 2 := universal_exact 6 2 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact10 : SmallExact.Exact 10 3 := universal_exact 10 3 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact14 : SmallExact.Exact 14 4 := universal_exact 14 4 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact23 : SmallExact.Exact 23 7 := universal_exact 23 7 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact27 : SmallExact.Exact 27 8 := universal_exact 27 8 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact36 : SmallExact.Exact 36 11 := universal_exact 36 11 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact40 : SmallExact.Exact 40 12 := universal_exact 40 12 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact49 : SmallExact.Exact 49 15 := universal_exact 49 15 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact53 : SmallExact.Exact 53 16 := universal_exact 53 16 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact62 : SmallExact.Exact 62 19 := universal_exact 62 19 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact66 : SmallExact.Exact 66 20 := universal_exact 66 20 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact79 : SmallExact.Exact 79 24 := universal_exact 79 24 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact92 : SmallExact.Exact 92 28 := universal_exact 92 28 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact105 : SmallExact.Exact 105 32 := universal_exact 105 32 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact118 : SmallExact.Exact 118 36 := universal_exact 118 36 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact131 : SmallExact.Exact 131 40 := universal_exact 131 40 (by decide) (by unfold crossingTest; decide) (by decide)
theorem exact144 : SmallExact.Exact 144 44 := universal_exact 144 44 (by decide) (by unfold crossingTest; decide) (by decide)

#print axioms finite_cross_scan
#print axioms exact3
#print axioms exact6
#print axioms exact10
#print axioms exact14
#print axioms exact23
#print axioms exact27
#print axioms exact36
#print axioms exact40
#print axioms exact49
#print axioms exact53
#print axioms exact62
#print axioms exact66
#print axioms exact79
#print axioms exact92
#print axioms exact105
#print axioms exact118
#print axioms exact131
#print axioms exact144
#print axioms universal_component_contradiction
#print axioms universal_actual_lower
#print axioms universal_exact
end UniversalExact
