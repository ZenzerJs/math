import Capacity19
namespace Layers19
open ComponentEnvelope CrossSupply CrossCounts Capacity19 GeneralForest
variable {n : Nat}

theorem no_big_of_many (f : Fin n→Fin n) (hr : rank f≤5) (m : Nat) (hm : m≤blocks f) (l : Fin n) (hpos : 1<size f l) : size f l+m≤7 := by
  have hh := blocks_rank_excluding f l hpos
  have hpos' := blocks_ge_if_size f l hpos
  have hh' : size f l-1≤rank f := by
    rw [←rank_sum]
    exact member_le_sum _ _ (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
  omega

theorem many_two_cap (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤5)
    (hb : 2≤blocks f) : layerCross X p f≤20 := by
  have hsize (l : Fin n) : size f l≤5 := by
    by_cases hp : 1<size f l
    · have hh := no_big_of_many f hr 2 hb l hp; omega
    · omega
  by_cases h5 : ∃ l,size f l=5
  · obtain ⟨l,hl⟩ := h5
    have hroot : orderedCross (bucketsOn X f l) p≤18 := by
      have hs := bucketOn_le X hX f l
      rw [ordered_eq_cross]
      have hh := (bucket_capacity ((bucketsOn X f l).map p) (by simp; omega)).1
      simp only [List.length_map] at hh; omega
    have hrest := sn_le (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)
      (fun k=>2*(if k=l then 0 else size f k-1)) (by
      intro k hk
      by_cases he:k=l
      · simp [he]
      · have hi := other_size_cap f l k he
        have hs : size f k≤2 := by omega
        simpa [he] using small_bucket X hX p f k hs)
    rw [sn_mul,rank_other] at hrest
    unfold layerCross
    rw [sn_split _ l]
    omega
  · have h (l : Fin n) : orderedCross (bucketsOn X f l) p≤4*(size f l-1) := by
      have hs := hsize l
      have hn : size f l≠5 := fun he=>h5 ⟨l,he⟩
      have hlen := bucketOn_le X hX f l
      rw [ordered_eq_cross]
      have hh := four_bucket_cap ((bucketsOn X f l).map p) (by simp; omega)
      simp only [List.length_map] at hh
      omega
    have hh := sn_le (vs n) _ _ (fun l _=>h l)
    rw [sn_mul,rank_sum] at hh
    change layerCross X p f≤4*rank f at hh
    omega

theorem many_three_cap (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤5)
    (hb : 3≤blocks f) : layerCross X p f≤16 := by
  have hsize (l : Fin n) : size f l≤4 := by
    by_cases hp : 1<size f l
    · have hh := no_big_of_many f hr 3 hb l hp; omega
    · omega
  have h (l : Fin n) : orderedCross (bucketsOn X f l) p+3*(if 1<size f l then 1 else 0)≤5*(size f l-1) := by
    have hs := hsize l
    have hlen := bucketOn_le X hX f l
    rw [ordered_eq_cross]
    have hh := cross_le_total ((bucketsOn X f l).map p)
    simp only [List.length_map] at hh
    have hfin : ∀ q s : Fin 5,q.val≤s.val → q.val*(q.val-1)+3*(if 1<s.val then 1 else 0)≤5*(s.val-1) := by decide
    have hbound := hfin ⟨(bucketsOn X f l).length,by omega⟩ ⟨size f l,by omega⟩ hlen
    simp only at hbound
    omega
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  rw [sn_add,sn_mul,sn_mul,rank_sum] at hh
  change layerCross X p f+3*blocks f≤5*rank f at hh
  omega

theorem any_residual (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n) (q : Nat)
    (hq : q≤2) (hs : size f l-1≤q) :
    orderedCross (bucketsOn X f l) p≤(q+1)*(size f l-1) ∧
    orderedCross (bucketsOn X f l) p+2*(if 1<size f l then 1 else 0)≤4*(size f l-1) := by
  have hlen := bucketOn_le X hX f l
  rw [ordered_eq_cross]
  have hh := cross_le_total ((bucketsOn X f l).map p)
  simp only [List.length_map] at hh
  have hfin : ∀ a s q : Fin 4,a.val≤s.val → s.val-1≤q.val → q.val≤2 →
    a.val*(a.val-1)≤(q.val+1)*(s.val-1) ∧ a.val*(a.val-1)+2*(if 1<s.val then 1 else 0)≤4*(s.val-1) := by decide
  have he := hfin ⟨(bucketsOn X f l).length,by omega⟩ ⟨size f l,by omega⟩ ⟨q,by omega⟩ hlen hs hq
  simp only at he
  omega

theorem through19 (v : Fin n) (p : Fin n→Fin 4) (d : Fin 4) (f : Fin n→Fin n)
    (hr : rank f≤5) (ha : 3≤size f (f v)-1)
    (hassign : ∀ w,p w=d → f w=f v) :
    let X := (vs n).erase v
    let a := size f (f v)-1
    let b := counts (X.map p) d
    layerCross X p f+b*(b-1)≤a*(a-1)+(5-a)*(6-a) ∧
    layerCross X p f+b*(b-1)+2*(blocks f-1)≤a*(a-1)+4*(5-a) := by
  dsimp only
  let X := (vs n).erase v
  let a := size f (f v)-1
  let b := counts (X.map p) d
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have ha5 : a≤5 := by have :=size_bound f 6 hr (by decide) (f v); omega
  have hq : 5-a≤2 := by omega
  have hroot : orderedCross (bucketsOn X f (f v)) p+b*(b-1)≤a*(a-1) := by
    rw [ordered_eq_cross]
    let Y := bucketsOn X f (f v)
    have hY : Y.length=a := root_size v f
    have hcount : counts (Y.map p) d=b := by
      unfold b Y bucketsOn
      rw [count_eq_filter,count_eq_filter,List.filter_filter]
      congr 1
      apply List.filter_congr
      intro w hw
      by_cases h : p w=d <;> simp [h,hassign]
    have hh := through_cancel (Y.map p) d
    rw [List.length_map,hY,hcount] at hh
    exact hh
  have hcap (l : Fin n) (hl : l≠f v) := any_residual X hX p f l (5-a) hq (by
    have hh := other_size_cap f (f v) l hl
    omega)
  have hrest := sn_le (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)
    (fun l=>(5-a+1)*(if l=f v then 0 else size f l-1)) (by
      intro l hl; by_cases he:l=f v
      · simp [he]
      · simpa [he] using (hcap l he).1)
  rw [sn_mul,rank_other] at hrest
  have hrest2 := sn_le (vs n)
    (fun l=>(if l=f v then 0 else orderedCross (bucketsOn X f l) p)+2*(if l=f v then 0 else if 1<size f l then 1 else 0))
    (fun l=>4*(if l=f v then 0 else size f l-1)) (by
      intro l hl; by_cases he:l=f v
      · simp [he]
      · simpa [he] using (hcap l he).2)
  rw [sn_add,sn_mul,sn_mul,rank_other,blocks_other f (f v) (by omega)] at hrest2
  have he : layerCross X p f=orderedCross (bucketsOn X f (f v)) p+sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
  change layerCross X p f+b*(b-1)≤a*(a-1)+(5-a)*(6-a) ∧ layerCross X p f+b*(b-1)+2*(blocks f-1)≤a*(a-1)+4*(5-a)
  constructor
  · have hmul := Nat.mul_le_mul_left (5-a+1) (show rank f-a≤5-a by omega)
    have heq : 5-a+1=6-a := by omega
    rw [heq] at hmul hrest
    change sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)≤(6-a)*(rank f-a) at hrest
    have hh := Nat.le_trans hrest hmul
    rw [Nat.mul_comm (6-a)] at hh
    omega
  · omega

#print axioms many_two_cap
#print axioms many_three_cap
#print axioms through19
end Layers19
