import Layers19
namespace Reduction19
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Layers19 Order19 GeneralForest GeneralForest.Tree

theorem outside_penalty {n : Nat} (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤5) :
    layerCross X p f + 5*min (blocks f-1) 2≤26 := by
  by_cases h1 : blocks f≤1
  · have h := general_cap19 X hX p f hr; omega
  · by_cases h2 : blocks f=2
    · have h := many_two_cap X hX p f hr (by omega); omega
    · have h := many_three_cap X hX p f hr (by omega); omega

theorem through_secant (a : Nat) (h1 : 3≤a) (h2 : a≤5) : a*(a-1)+4*(5-a)≤3*a+5 := by
  exact (show ∀ a : Fin 6,3≤a.val → a.val*(a.val-1)+4*(5-a.val)≤3*a.val+5 from by decide) ⟨a,by omega⟩ h1

theorem four_list_clique_bound (f : LayerMap 19) (hc : covers f) (hr : ∀ c,rank (f c)≤5)
    (v : Fin 19) (hv : (ActiveSignature.sig f v).length=4) : sn cs (fun c=>blocks (f c))≤14 := by
  classical
  obtain ⟨p,t,htm,hts,henum,hassign,hpart,hcover⟩ := actual_assignment19 f hc hr v hv
  let X := (vs 19).erase v
  let A := ActiveSignature.activeColours f v
  let B := cs.filter (fun c=> !(decide (1<size (f c) (f c v))))
  let a (i : Fin 4) := size (f (t i)) (f (t i) v)-1
  let b (i : Fin 4) := counts (X.map p) i
  let g (c : Fin 13) := layerCross X p (f c)
  let ex (c : Fin 13) := blocks (f c)-1
  let U := sn A ex
  let W := sn B (fun c=>min (ex c) 2)
  have hX : X.Nodup := (List.nodup_finRange 19).erase _
  have Xlen : X.length=18 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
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
  have ha5 (i : Fin 4) : a i≤5 := by
    unfold a
    have hs := size_bound (f (t i)) 6 (hr (t i)) (by decide) (f (t i) v)
    omega
  have hbs : b 0+b 1+b 2+b 3=18 := by
    have hh := countsum (X.map p)
    rw [sum_fin4,List.length_map,Xlen] at hh
    exact hh
  have ha3 (i : Fin 4) : 3≤a i := by
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
    have h4 := ha5 0; have h5 := ha5 1; have h6 := ha5 2; have h7 := ha5 3
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    rcases he with he|he|he|he <;> subst i <;> omega
  have hasum (i : Fin 4) : a i+ex (t i)≤5 := by
    have ha := ha3 i
    have he : 1<size (f (t i)) (f (t i) v) := by unfold a at ha; omega
    have hh := blocks_rank_excluding (f (t i)) (f (t i) v) he
    have hr' := hr (t i)
    have hsize := ha5 i
    change ex (t i)≤rank (f (t i))-a i at hh
    have hle : a i≤rank (f (t i)) := by
      unfold a
      rw [←rank_sum]
      exact member_le_sum _ _ (List.mem_map.mpr ⟨f (t i) v,List.mem_finRange _,rfl⟩)
    omega
  have hsumA (k : Fin 13→Nat) : sn A k=sn (List.finRange 4) (fun i=>k (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have hU : U+sn (List.finRange 4) a≤20 := by
    have hh := sn_le (List.finRange 4) (fun i=>ex (t i)+a i) (fun _=>5) (by intro i hi; have := hasum i; omega)
    rw [sn_add,←hsumA,sn_const] at hh
    exact hh
  have ht (i : Fin 4) : g (t i)+b i*(b i-1)+2*ex (t i)≤3*a i+5 := by
    have hh := (through19 v p i (f (t i)) (hr (t i)) (ha3 i) (by intro w hw; have hh := hassign w; rw [hw] at hh; exact hh.symm)).2
    exact Nat.le_trans hh (through_secant (a i) (ha3 i) (ha5 i))
  have hta := sn_le (List.finRange 4) _ _ (fun i _=>ht i)
  rw [sn_add,sn_add,sn_mul,←hsumA,←hsumA,sn_add,sn_mul,sn_const] at hta
  change sn A g+within (X.map p)+2*U≤3*sn (List.finRange 4) a+20 at hta
  have hob := sn_le B _ _ (fun c _=>outside_penalty X hX p (f c) (hr c))
  rw [sn_add,sn_mul,sn_const,hB] at hob
  change sn B g+5*W≤234 at hob
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen] at hw
  have hUW : U+W≤1 := by omega
  have hBex : sn B ex = W := by
    unfold W
    apply sn_congr
    intro c hm
    have hh : min (ex c) 2≤W := member_le_sum _ _ (List.mem_map.mpr ⟨c,hm,rfl⟩)
    omega
  have hAcount : sn A (fun c=>blocks (f c))≤4+U := by
    have hh := sn_le A (fun c=>blocks (f c)) (fun c=>1+ex c) (by intro c hc; unfold ex; omega)
    rw [sn_add,sn_const,hA] at hh
    omega
  have hBcount : sn B (fun c=>blocks (f c))≤9+W := by
    have hh := sn_le B (fun c=>blocks (f c)) (fun c=>1+ex c) (by intro c hc; unfold ex; omega)
    rw [sn_add,sn_const,hB,hBex] at hh
    omega
  rw [sn_filter_split cs (fun c=>decide (1<size (f c) (f c v)))]
  change sn A (fun c=>blocks (f c))+sn B (fun c=>blocks (f c))≤14
  omega

def ordinaryCover19 (L : List (List (Fin 19))) : Prop :=
    L.length≤14 ∧ (∀ B∈L,B.Nodup ∧ B.length≤6) ∧
      ∀ v w : Fin 19,v≠w → ∃ B∈L,v∈B ∧ w∈B

def CoveringPremise19 : Prop := ¬ ∃ L,ordinaryCover19 L

def bucketList19 (f : LayerMap 19) (c : Fin 13) : List (List (Fin 19)) :=
    ((vs 19).filter (fun l=>decide (1<size (f c) l))).map (bucket (f c))

def allBuckets19 (f : LayerMap 19) : List (List (Fin 19)) := cs.flatMap (bucketList19 f)

theorem bucketList_length (f : LayerMap 19) (c : Fin 13) : (bucketList19 f c).length=blocks (f c) := by
  unfold bucketList19 blocks
  rw [List.length_map,←sn_indicator]
  simp

theorem allBuckets_length (f : LayerMap 19) : (allBuckets19 f).length=sn cs (fun c=>blocks (f c)) := by
  have h : ∀ xs : List (Fin 13),(xs.flatMap (bucketList19 f)).length=sn xs (fun c=>blocks (f c)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      simp only [List.flatMap_cons,List.length_append,bucketList_length,ih]
      rfl
  exact h cs

theorem reduce_to_ordinary (f : LayerMap 19) (hc : covers f) (hr : ∀ c,rank (f c)≤5) :
    ordinaryCover19 (allBuckets19 f) := by
  obtain ⟨v,hv⟩ := four_list19 f hc hr
  constructor
  · rw [allBuckets_length]
    exact four_list_clique_bound f hc hr v hv
  constructor
  · intro B hB
    obtain ⟨c,hc',hm⟩ := List.mem_flatMap.mp hB
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    refine ⟨List.filter_sublist.nodup (List.nodup_finRange _),?_⟩
    exact size_bound (f c) 6 (hr c) (by decide) l
  · intro v w hne
    obtain ⟨l,hv,hw⟩ := ActiveSignature.pair_sig f hc v w hne
    have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
    have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw
    let B := bucket (f l.1) l.2
    refine ⟨B,?_,?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨l.1,List.mem_finRange _,List.mem_map.mpr ⟨l.2,?_,rfl⟩⟩
      have hs : 1<size (f l.1) l.2 := by rw [h1.1]; exact h1.2
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hs⟩
    · simp [B,bucket,h1.1]
    · simp [B,bucket,h2.1]

theorem actual_reduction19 (colour : Colouring 19 13) (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin 19→Fin 19→Prop), GraphTree R → graphColourEdges colour c R≤5) :
    ∃ L,ordinaryCover19 L := by
  have hr (c : Fin 13) : rank (components colour c)≤5 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh := hcap c R hR
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  exact ⟨allBuckets19 (actualLayers colour),reduce_to_ordinary (actualLayers colour) hc hr⟩

theorem conditional_order19_lower (hpublished : CoveringPremise19) (colour : Colouring 19 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 19→Fin 19→Prop, GraphTree R ∧ 6≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hpublished
  apply actual_reduction19 colour hs
  intro c R hR
  apply Classical.byContradiction
  intro hh
  exact hn ⟨c,R,hR,by omega⟩

theorem conditional_exact19 (hpublished : CoveringPremise19) : SmallExact.Exact 19 6 := by
  exact ⟨conditional_order19_lower hpublished,TreeUpperRestriction.upper_all 19 (by decide)⟩

theorem pad_block19 (B : List (Fin 19)) (hn : B.Nodup) (hl : B.length≤6) :
    ∃ D : List (Fin 19), D.Nodup ∧ D.length=6 ∧ B⊆D := by
  classical
  have h : ∀ k (B : List (Fin 19)), B.Nodup → B.length+k=6 → ∃ D : List (Fin 19),D.Nodup ∧ D.length=6 ∧ B⊆D := by
    intro k
    induction k with
    | zero => intro B hn he; exact ⟨B,hn,by omega,fun v hv=>hv⟩
    | succ k ih =>
      intro B hn he
      have hex : ∃ v : Fin 19,v∉B := by
        apply Classical.byContradiction
        intro hnex
        have hs : (vs 19) ⊆ B := by
          intro v hv
          apply Classical.byContradiction
          intro hnmem
          exact hnex ⟨v,hnmem⟩
        have hlen := (List.nodup_finRange 19).length_le_of_subset hs
        simp at hlen
        omega
      obtain ⟨v,hv⟩ := hex
      obtain ⟨D,hD,h6,hsub⟩ := ih (v::B) (List.nodup_cons.mpr ⟨hv,hn⟩) (by simp; omega)
      exact ⟨D,hD,h6,fun w hw=>hsub (List.mem_cons_of_mem _ hw)⟩
  exact h (6-B.length) B hn (by omega)

theorem pad_family19 (L : List (List (Fin 19))) (h : ∀ B∈L,B.Nodup ∧ B.length≤6) :
    ∃ M : List (List (Fin 19)), M.length=L.length ∧ (∀ D∈M,D.Nodup∧D.length=6) ∧
      ∀ B∈L,∃ D∈M,B⊆D := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons B L ih =>
    obtain ⟨D,hD,h6,hsub⟩ := pad_block19 B (h B (by simp)).1 (h B (by simp)).2
    obtain ⟨M,hM,hM' ,hcover⟩ := ih (fun C hc=>h C (by simp [hc]))
    refine ⟨D::M,by simp [hM],?_,?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with he|he
      · subst E; exact ⟨hD,h6⟩
      · exact hM' E he
    · intro E hE
      rcases List.mem_cons.mp hE with he|he
      · subst E; exact ⟨D,by simp,hsub⟩
      · obtain ⟨F,hF,hEF⟩ := hcover E he
        exact ⟨F,by simp [hF],hEF⟩

def exactSixCoveringPremise19 : Prop := ¬ ∃ M : List (List (Fin 19)),
    M.length≤14 ∧ (∀ D∈M,D.Nodup∧D.length=6) ∧ ∀ v w : Fin 19,v≠w → ∃ D∈M,v∈D∧w∈D

theorem exactSix_implies_premise (h : exactSixCoveringPremise19) : CoveringPremise19 := by
  intro hcover
  obtain ⟨L,hL,hB,hp⟩ := hcover
  obtain ⟨M,hM,hM',hs⟩ := pad_family19 L hB
  apply h
  refine ⟨M,by omega,hM',?_⟩
  intro v w hne
  obtain ⟨B,hB,hv,hw⟩ := hp v w hne
  obtain ⟨D,hD,hBD⟩ := hs B hB
  exact ⟨D,hD,hBD hv,hBD hw⟩

theorem conditional_exact19_six (hpublished : exactSixCoveringPremise19) : SmallExact.Exact 19 6 :=
  conditional_exact19 (exactSix_implies_premise hpublished)

#print axioms pad_block19
#print axioms conditional_exact19_six
#print axioms actual_reduction19
#print axioms conditional_exact19
#print axioms four_list_clique_bound
end Reduction19
