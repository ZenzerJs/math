import Capacity29
namespace Reduction29
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity29 Order29 GeneralForest GeneralForest.Tree

def phi (a : Nat) : Nat := a*(a-1)+(8-a)*(9-a)

theorem phi_bound (a : Nat) (h1 : 4≤a) (h2 : a≤8) : phi a≤56 ∧ (a<8→phi a≤44) := by
  exact (show ∀ a : Fin 9,4≤a.val → phi a.val≤56 ∧ (a.val<8→phi a.val≤44) from by decide) ⟨a,by omega⟩ h1

/-- Rank cap eight and a four-list force every color to contain a size-nine clique.
In particular the four through cliques are all size nine, giving redundancy four. -/
theorem forced_full29 (f : LayerMap 29) (hc : covers f) (hr : ∀ c,rank (f c)≤8)
    (v : Fin 29) (hv : (ActiveSignature.sig f v).length=4) :
    (∀ c∈ActiveSignature.activeColours f v,size (f c) (f c v)=9) ∧
    (∀ c,∃ l : Fin 29,size (f c) l=9) := by
  classical
  obtain ⟨p,t,htm,hts,henum,hassign,hpart,hcover⟩ := actual_assignment29 f hc hr v hv
  let X := (vs 29).erase v
  let A := ActiveSignature.activeColours f v
  let B := cs.filter (fun c=> !(decide (1<size (f c) (f c v))))
  let a (i : Fin 4) := size (f (t i)) (f (t i) v)-1
  let b (i : Fin 4) := counts (X.map p) i
  let g (c : Fin 13) := layerCross X p (f c)
  have hX : X.Nodup := (List.nodup_finRange 29).erase _
  have Xlen : X.length=28 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hA : A.length=4 := by simpa [ActiveSignature.sig,A] using hv
  have hB : B.length=9 := by
    have hh := sn_filter_split cs (fun c=>decide (1<size (f c) (f c v))) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hh
    change cs.length*1=A.length*1+B.length*1 at hh
    have hlen : cs.length=13 := rfl
    omega
  have hab (i : Fin 4) : b i≤a i := by
    unfold b a
    rw [count_eq_filter,←root_size v (f (t i))]
    have hnd : (X.filter (fun w=>decide (p w=i))).Nodup := List.filter_sublist.nodup hX
    apply hnd.length_le_of_subset
    intro w hw
    have he := of_decide_eq_true (List.mem_filter.mp hw).2
    have hh := hassign w
    rw [he] at hh
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true hh.symm⟩
  have ha8 (i : Fin 4) : a i≤8 := by
    unfold a
    have hs := size_bound (f (t i)) 9 (hr (t i)) (by decide) (f (t i) v)
    omega
  have hbs : b 0+b 1+b 2+b 3=28 := by
    have hh := countsum (X.map p)
    rw [sum_fin4,List.length_map,Xlen] at hh
    exact hh
  have ha4 (i : Fin 4) : 4≤a i := by
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
    have h4 := ha8 0; have h5 := ha8 1; have h6 := ha8 2; have h7 := ha8 3
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    rcases he with he|he|he|he <;> subst i <;> omega
  have hsumA (k : Fin 13→Nat) : sn A k=sn (List.finRange 4) (fun i=>k (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have ht (i : Fin 4) : g (t i)+b i*(b i-1)≤phi (a i) := by
    exact through29 v p i (f (t i)) (hr (t i)) (by intro w hw; have hh := hassign w; rw [hw] at hh; exact hh.symm)
  have hta := sn_le (List.finRange 4) _ _ (fun i _=>ht i)
  rw [sn_add,←hsumA] at hta
  change sn A g+within (X.map p)≤sn (List.finRange 4) (fun i=>phi (a i)) at hta
  have hob := sn_le B g (fun _=>60) (fun c _=>general_cap29 X hX p (f c) (hr c))
  rw [sn_const,hB] at hob
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen] at hw
  have hphi := sn_le (List.finRange 4) (fun i=>phi (a i)) (fun _=>56) (fun i _=>(phi_bound (a i) (ha4 i) (ha8 i)).1)
  rw [sn_const] at hphi
  have hlen : (List.finRange 4).length=4 := rfl
  have hall : ∀ i,a i=8 := by
    intro i
    apply Classical.byContradiction
    intro hne
    have h44 := (phi_bound (a i) (ha4 i) (ha8 i)).2 (by have :=ha8 i; omega)
    have hh := sn_le (List.finRange 4) (fun j=>phi (a j)) (fun j=>if j=i then 44 else 56) (by
      intro j hj
      by_cases he:j=i
      · subst j; simpa using h44
      · simpa [he] using (phi_bound (a j) (ha4 j) (ha8 j)).1)
    have he : sn (List.finRange 4) (fun j=>if j=i then 44 else 56)=212 := by
      have hi := sn_filter_split (List.finRange 4) (fun j=>decide (j=i)) (fun _=>1)
      rw [sn_const,sn_const,sn_const,hlen] at hi
      have hx : ((List.finRange 4).filter (fun j=>decide (j=i))).length=1 := by
        rw [←sn_indicator]
        simp only [decide_eq_true_eq]
        rw [sn_count,List.Nodup.count (List.nodup_finRange _)]
        simp
      -- one_label has the equality oriented in the other direction; simp handles it.
      rw [hx] at hi
      have hnot : ((List.finRange 4).filter (fun j=> !(decide (j=i)))).length=3 := by omega
      have hsplit : sn (List.finRange 4) (fun j=>if j=i then 44 else 56)=sn ((List.finRange 4).filter (fun j=>decide (j=i))) (fun _=>44)+sn ((List.finRange 4).filter (fun j=> !(decide (j=i)))) (fun _=>56) := by
        rw [sn_filter,sn_filter,←sn_add]
        apply sn_congr; intro j hj; by_cases h:j=i <;> simp [h]
      rw [hsplit,sn_const,sn_const,hx,hnot]
    rw [he] at hh
    omega
  constructor
  · intro c hcA
    obtain ⟨i,hi⟩ := hts c hcA
    have hh := hall i
    unfold a at hh
    rw [hi] at hh
    omega
  · intro c
    by_cases hm : c∈A
    · obtain ⟨i,hi⟩ := hts c hm
      have hh := hall i
      unfold a at hh
      rw [hi] at hh
      exact ⟨f c v,by omega⟩
    · apply Classical.byContradiction
      intro hn
      have hs (l : Fin 29) : size (f c) l≤8 := by
        have hh := size_bound (f c) 9 (hr c) (by decide) l
        have hne : size (f c) l≠9 := fun h=>hn ⟨l,h⟩
        omega
      have h50 := unfull_cap29 X hX p (f c) (hr c) hs
      have hmB : c∈B := by
        unfold A ActiveSignature.activeColours at hm
        unfold B
        apply List.mem_filter.mpr
        refine ⟨List.mem_finRange _,?_⟩
        by_cases hh : 1<size (f c) (f c v)
        · exact False.elim (hm (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hh⟩))
        · simp [hh]
      have hh := sn_le B g (fun d=>if d=c then 50 else 60) (by
        intro d hd
        by_cases he:d=c
        · subst d; simpa using h50
        · simpa [he] using general_cap29 X hX p (f d) (hr d))
      have hnd : B.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
      have hlen1 : (B.filter (fun d=>decide (d=c))).length=1 := by
        rw [←sn_indicator]
        simp only [decide_eq_true_eq]
        rw [sn_count,List.Nodup.count hnd]
        simp [hmB]
      have hlen2 : (B.filter (fun d=> !(decide (d=c)))).length=8 := by
        have h:=sn_filter_split B (fun d=>decide (d=c)) (fun _=>1)
        rw [sn_const,sn_const,sn_const,hB,hlen1] at h
        omega
      have hsum : sn B (fun d=>if d=c then 50 else 60)=530 := by
        rw [sn_congr _ _ (fun d=>(if d=c then 50 else 0)+(if !(decide (d=c)) then 60 else 0)) (by intro d hd; by_cases h:d=c <;> simp [h]),sn_add]
        have he1 := sn_weight B (fun d=>decide (d=c)) 50
        have he2 := sn_weight B (fun d=> !(decide (d=c))) 60
        rw [hlen1] at he1; rw [hlen2] at he2
        simp only [decide_eq_true_eq,Nat.one_mul] at he1
        rw [he1,he2]
      rw [hsum] at hh
      omega

def ordinaryNineCover29 (L : List (List (Fin 29))) : Prop :=
    L.length=13 ∧ (∀ B∈L,B.Nodup∧B.length=9) ∧
      ∀ v w : Fin 29,v≠w → ∃ B∈L,v∈B∧w∈B

def CoveringPremise29 : Prop := ¬∃ L,ordinaryNineCover29 L

theorem all_full_ordinary29 (f : LayerMap 29) (hc : covers f) (hr : ∀ c,rank (f c)≤8)
    (hfull : ∀ c,∃ l : Fin 29,size (f c) l=9) : ∃ L,ordinaryNineCover29 L := by
  classical
  let label (c : Fin 13) := Classical.choose (hfull c)
  have hsize (c : Fin 13) : size (f c) (label c)=9 := Classical.choose_spec (hfull c)
  have hsmall (c : Fin 13) (l : Fin 29) (hl : l≠label c) : size (f c) l≤1 := by
    have hh := other_size_cap (f c) (label c) l hl
    have hc' := hr c
    rw [hsize] at hh
    omega
  let L := cs.map (fun c=>bucket (f c) (label c))
  refine ⟨L,by simp [L,cs],?_,?_⟩
  · intro B hB
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hB
    exact ⟨List.filter_sublist.nodup (List.nodup_finRange _),hsize c⟩
  · intro v w hne
    obtain ⟨l,hv,hw⟩ := ActiveSignature.pair_sig f hc v w hne
    have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
    have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw
    have he : l.2=label l.1 := by
      apply Classical.byContradiction
      intro hn
      have hh := hsmall l.1 l.2 hn
      rw [h1.1] at hh
      omega
    refine ⟨bucket (f l.1) (label l.1),List.mem_map.mpr ⟨l.1,List.mem_finRange _,rfl⟩,?_,?_⟩
    · simp [bucket,h1.1.symm.trans he]
    · simp [bucket,h2.1.symm.trans he]

theorem actual_reduction29 (colour : Colouring 29 13) (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin 29→Fin 29→Prop), GraphTree R → graphColourEdges colour c R≤8) :
    ∃ L,ordinaryNineCover29 L := by
  have hr (c : Fin 13) : rank (components colour c)≤8 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh := hcap c R hR
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  obtain ⟨v,hv⟩ := four_list29 (actualLayers colour) hc hr
  exact all_full_ordinary29 (actualLayers colour) hc hr (forced_full29 (actualLayers colour) hc hr v hv).2

theorem conditional_order29_lower (hpublished : CoveringPremise29) (colour : Colouring 29 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 29→Fin 29→Prop, GraphTree R ∧ 9≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hpublished
  apply actual_reduction29 colour hs
  intro c R hR
  apply Classical.byContradiction
  intro hh
  exact hn ⟨c,R,hR,by omega⟩

theorem conditional_exact29 (hpublished : CoveringPremise29) : SmallExact.Exact 29 9 := by
  exact ⟨conditional_order29_lower hpublished,TreeUpperRestriction.upper_all 29 (by decide)⟩

#print axioms actual_reduction29
#print axioms conditional_exact29
#print axioms forced_full29
end Reduction29
