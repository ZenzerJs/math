import SmallLower
import Order16FourList
namespace CrossCounts
open SmallLower ComponentEnvelope

def counts (l : List (Fin 4)) (c : Fin 4) : Nat := sameCount c l

def cross (l : List (Fin 4)) : Nat := sn (List.finRange 4) (fun c=>counts l c*(l.length-counts l c))

theorem count_le_length (l : List (Fin 4)) (c : Fin 4) : counts l c≤l.length := by
  exact List.length_filter_le _ _

theorem countsum (l : List (Fin 4)) : sn (List.finRange 4) (counts l) = l.length := by
  exact count_sum _ l (List.nodup_finRange 4) (fun c _=>List.mem_finRange c)

theorem sum_fin4 (f : Fin 4 → Nat) : sn (List.finRange 4) f=f 0+f 1+f 2+f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3+0))) = _
  omega

/-- Demand in ordered pairs for a partition of fifteen neighbours into four parts of capacity four. -/
theorem demand (l : List (Fin 4)) (hl : l.length=15) (hc : ∀ c,counts l c≤4) : 168≤cross l := by
  have h : ∀ a b c d : Fin 5, a.val+b.val+c.val+d.val=15 →
      168≤a.val*(15-a.val)+b.val*(15-b.val)+c.val*(15-c.val)+d.val*(15-d.val) := by decide
  have hs := countsum l
  rw [sum_fin4,hl] at hs
  unfold cross
  rw [sum_fin4,hl]
  exact h ⟨counts l 0,by have :=hc 0; omega⟩ ⟨counts l 1,by have:=hc 1; omega⟩
    ⟨counts l 2,by have:=hc 2; omega⟩ ⟨counts l 3,by have:=hc 3; omega⟩ hs

/-- The ordered crossing capacity of any bucket of size at most five. Equality in the
9*(q−1) bound on twice ordered crossing capacity requires a bucket of size five or trivial. -/
theorem bucket_capacity (l : List (Fin 4)) (hl : l.length≤5) :
    2*cross l≤9*(l.length-1) ∧ (1<l.length → 2*cross l=9*(l.length-1) → l.length=5) := by
  have h : ∀ a b c d q : Fin 6, a.val+b.val+c.val+d.val=q.val →
      2*(a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val))≤9*(q.val-1) ∧
      (1<q.val → 2*(a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val))=9*(q.val-1) → q.val=5) := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  exact h ⟨counts l 0,by have :=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩
    ⟨l.length,by omega⟩ hs

/-- For a through-clique of at most four neighbours, with b of them assigned to
its own part, each unassigned occurrence causes at most six ordered crossing pairs. -/
theorem through_capacity (l : List (Fin 4)) (hl : l.length≤4) (d : Fin 4) : cross l≤6*(l.length-counts l d) := by
  have h : ∀ a b c e q : Fin 5, a.val+b.val+c.val+e.val=q.val →
      let p:=a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+e.val*(q.val-e.val)
      p≤6*(q.val-a.val) ∧ p≤6*(q.val-b.val) ∧ p≤6*(q.val-c.val) ∧ p≤6*(q.val-e.val) := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  have hp := h ⟨counts l 0,by have :=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩
    ⟨l.length,by omega⟩ hs
  have hd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by decide +revert
  rcases hd with hd|hd|hd|hd <;> subst d
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

theorem sn_filter {A : Type} (xs : List A) (p : A→Bool) (g : A→Nat) :
    sn (xs.filter p) g=sn xs (fun a=>if p a then g a else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases he:p a <;> simp [sn,he] at ih ⊢ <;> omega

theorem sn_weight {A : Type} (xs : List A) (p : A→Bool) (g : Nat) :
    sn xs (fun a=>if p a then g else 0)= (xs.filter p).length*g := by
  rw [←sn_filter,sn_const]

theorem count_eq_filter {A : Type} (X : List A) (p : A→Fin 4) (c : Fin 4) :
    counts (X.map p) c=(X.filter (fun v=>decide (p v=c))).length := by
  unfold counts sameCount
  rw [List.filter_map,List.length_map]
  rfl

def orderedCross {A : Type} (X : List A) (p : A→Fin 4) : Nat :=
  sn X (fun v=>sn X (fun w=>if p v≠p w then 1 else 0))

theorem ordered_eq_cross {A : Type} (X : List A) (p : A→Fin 4) : orderedCross X p=cross (X.map p) := by
  have hp (v : A) : sn X (fun w=>if p v≠p w then 1 else 0) = X.length-counts (X.map p) (p v) := by
    rw [count_eq_filter]
    have he : sn X (fun w=>if p v≠p w then 1 else 0)+sn X (fun w=>if decide (p w=p v) then 1 else 0)=X.length := by
      rw [←sn_add,sn_congr _ _ (fun _=>1) (by
        intro w hw
        by_cases h : p w=p v
        · simp [h]
        · simp [h,Ne.symm h]),sn_const]
      simp
    rw [sn_indicator] at he
    omega
  unfold orderedCross cross
  rw [sn_congr _ _ _ (fun v _=>hp v)]
  have hq (v : A) : sn (List.finRange 4) (fun c=>if p v=c then X.length-counts (X.map p) c else 0)=X.length-counts (X.map p) (p v) := by
    rw [sn_congr _ _ (fun c=>if decide (p v=c) then X.length-counts (X.map p) (p v) else 0) (by intro c hc; by_cases h : p v=c <;> simp [h]),sn_weight]
    have hc : ((List.finRange 4).filter (fun c=>decide (p v=c))).length=1 := by
      have hsub : ((List.finRange 4).filter (fun c=>decide (p v=c))) ⊆ [p v] := by intro c hc; simpa [eq_comm] using (List.mem_filter.mp hc).2
      have hsub' : [p v] ⊆ ((List.finRange 4).filter (fun c=>decide (p v=c))) := by intro c hc; simp_all
      have h1 := (List.filter_sublist.nodup (List.nodup_finRange 4)).length_le_of_subset hsub
      have h2 := (List.nodup_cons.mpr (by simp : p v ∉ ([] : List (Fin 4)) ∧ ([] : List (Fin 4)).Nodup)).length_le_of_subset hsub'
      simp at h1 h2; omega
    rw [hc]; simp
  rw [sn_congr _ _ _ (fun v _=>(hq v).symm),sn_swap]
  apply sn_congr
  intro c hc
  have hh := sn_weight X (fun v=>decide (p v=c)) (X.length-counts (X.map p) c)
  rw [←count_eq_filter] at hh
  simpa only [decide_eq_true_eq,List.length_map] using hh

variable {n : Nat}
def bucketsOn (X : List (Fin n)) (f : Fin n→Fin n) (l : Fin n) := X.filter (fun v=>decide (f v=l))

theorem layer_cross_eq (X : List (Fin n)) (p : Fin n→Fin 4) (f : Fin n→Fin n) :
  sn (vs n) (fun l=>orderedCross (bucketsOn X f l) p) =
  sn X (fun v=>sn X (fun w=>if f v=f w ∧ p v≠p w then 1 else 0)) := by
  have hi (l : Fin n) : orderedCross (bucketsOn X f l) p=
      sn X (fun v=>sn X (fun w=>if f v=l ∧ f w=l ∧ p v≠p w then 1 else 0)) := by
    unfold orderedCross bucketsOn
    rw [sn_filter]
    apply sn_congr
    intro v hv
    by_cases h : f v=l
    · simp [h]
      rw [sn_filter]
      apply sn_congr
      intro w hw
      by_cases hw' : f w=l <;> simp [hw']
    · simp [h]
      rw [sn_const]; simp
  rw [sn_congr _ _ _ (fun l _=>hi l),sn_swap]
  apply sn_congr
  intro v hv
  rw [sn_swap]
  apply sn_congr
  intro w hw
  by_cases h : f v=f w ∧ p v≠p w
  · obtain ⟨he,hn⟩ := h
    simp [he,hn]
    rw [sn_congr _ _ (fun a=>if a=f w then 1 else 0) (by intro a ha; by_cases h : a=f w <;> simp [h,eq_comm]),sn_count]
    unfold vs
    rw [List.Nodup.count (List.nodup_finRange _)]
    simp
  · have hz : sn (vs n) (fun l=>if f v=l ∧ f w=l ∧ p v≠p w then 1 else 0)=0 := by
      rw [sn_congr _ _ (fun _=>0) (by
        intro l hl
        by_cases hh : f v=l ∧ f w=l ∧ p v≠p w
        · exact False.elim (h ⟨hh.1.trans hh.2.1.symm,hh.2.2⟩)
        · simp [hh]),sn_const]
      simp
    simp [h,hz]

theorem demand_covered (X : List (Fin n)) (p : Fin n→Fin 4) (f : LayerMap n) (hc : covers f) :
    orderedCross X p ≤ sn cs (fun c=>sn (vs n) (fun l=>orderedCross (bucketsOn X (f c) l) p)) := by
  rw [sn_congr _ _ _ (fun c _=>layer_cross_eq X p (f c)),sn_swap]
  unfold orderedCross
  apply sn_le
  intro v hv
  rw [sn_swap]
  apply sn_le
  intro w hw
  by_cases h : p v=p w
  · simp [h]
  · obtain ⟨c,he⟩ := hc v w
    have hm : 1∈cs.map (fun c=>if f c v=f c w ∧ p v≠p w then (1:Nat) else 0) := List.mem_map.mpr ⟨c,List.mem_finRange _,by simp [he,h]⟩
    have h1 := member_le_sum _ _ hm
    simpa [h,sn] using h1

/-- Actual choice of four assigned parts at a four-list vertex, together with
ordered crossing demand and coverage by the actual component layers. -/
theorem actual_assignment (f : LayerMap 16) (hc : covers f) (hr : ∀ c,16-GeneralForest.componentCount (f c)≤4)
    (v : Fin 16) (hfour : (ActiveSignature.sig f v).length=4) :
    ∃ (p : Fin 16→Fin 4) (t : Fin 4→Fin 13),
      let X := (vs 16).erase v
      (∀ i, t i ∈ ActiveSignature.activeColours f v) ∧
      (∀ c∈ActiveSignature.activeColours f v, ∃ i, t i=c) ∧
      (List.finRange 4).map t=ActiveSignature.activeColours f v ∧
      (∀ w, f (t (p w)) v=f (t (p w)) w) ∧
      (∀ i, counts (X.map p) i≤4) ∧
      168≤orderedCross X p ∧
      168≤sn cs (fun c=>sn (vs 16) (fun l=>orderedCross (bucketsOn X (f c) l) p)) := by
  classical
  let A := ActiveSignature.activeColours f v
  have hA : A.length=4 := by
    simpa [ActiveSignature.sig,A] using hfour
  let t (i : Fin 4) := A.get ⟨i.val,by omega⟩
  have htm (i : Fin 4) : t i∈A := List.get_mem _ _
  have hts (c : Fin 13) (hm : c∈A) : ∃ i, t i=c := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨⟨i.val,by omega⟩,hi⟩
  have henum : (List.finRange 4).map t=A := by
    apply List.ext_getElem
    · simp [hA]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_finRange]
      rfl
  have hp (w : Fin 16) : ∃ i, f (t i) v=f (t i) w := by
    by_cases hw : w=v
    · subst w; exact ⟨0,rfl⟩
    · obtain ⟨l,hv,hw'⟩ := ActiveSignature.pair_sig f hc v w (Ne.symm hw)
      have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
      have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw'
      have hm : l.1∈A := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h1.2⟩
      obtain ⟨i,hi⟩ := hts l.1 hm
      exact ⟨i,by rw [hi,←h1.1,←h2.1]⟩
  let p := fun w=>Classical.choose (hp w)
  have hps (w : Fin 16) := Classical.choose_spec (hp w)
  let X := (vs 16).erase v
  have hX : X.length=15 := by
    unfold X vs
    rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hnX : X.Nodup := (List.nodup_finRange 16).erase _
  have hvX : v∉X := by
    unfold X vs
    rw [List.Nodup.erase_eq_filter (List.nodup_finRange _)]
    simp
  have hpart (i : Fin 4) : counts (X.map p) i≤4 := by
    rw [count_eq_filter]
    let Y := X.filter (fun w=>decide (p w=i))
    let B := GeneralForest.bucket (f (t i)) (f (t i) v)
    have hnd : (v::Y).Nodup := List.nodup_cons.mpr ⟨fun hm=>hvX (List.mem_filter.mp hm).1,List.filter_sublist.nodup hnX⟩
    have hsub : v::Y ⊆ B := by
      intro w hw
      rcases List.mem_cons.mp hw with hw|hw
      · subst w; simp [B,GeneralForest.bucket]
      · have he : p w=i := of_decide_eq_true (List.mem_filter.mp hw).2
        have hh : f (t (p w)) v=f (t (p w)) w := hps w
        rw [he] at hh
        simp [B,GeneralForest.bucket,hh]
    have hsize := hnd.length_le_of_subset hsub
    have hc' := size_bound (f (t i)) 5 (hr (t i)) (by decide) (f (t i) v)
    change Y.length+1≤size (f (t i)) (f (t i) v) at hsize
    exact Nat.le_trans (show Y.length≤4 by omega) (Nat.le_refl _)
  have hdem : 168≤orderedCross X p := by
    rw [ordered_eq_cross]
    exact demand _ (by simp [hX]) hpart
  exact ⟨p,t,htm,hts,henum,hps,hpart,hdem,Nat.le_trans hdem (demand_covered X p f hc)⟩

#print axioms actual_assignment
#print axioms ordered_eq_cross
#print axioms demand_covered
#print axioms demand
#print axioms bucket_capacity
#print axioms through_capacity
end CrossCounts
