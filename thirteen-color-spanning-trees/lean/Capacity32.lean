import Order32
namespace Capacity32
open ComponentEnvelope CrossCounts CrossSupply Capacity19 GeneralForest

def cap (s : Nat) := 2*(3*s*s/8)

theorem ten_cross (l : List (Fin 4)) (hl : l.length≤10) : cross l≤cap l.length := by
  have h : ∀ a b c d : Fin 11,
      let q:=a.val+b.val+c.val+d.val
      q≤10→ a.val*(q-a.val)+b.val*(q-b.val)+c.val*(q-c.val)+d.val*(q-d.val)≤cap q := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  have hh := h ⟨counts l 0,by have:=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩ (by simpa [hs] using hl)
  simpa only [hs] using hh

theorem cap_mono_small (a b : Nat) (h : a≤b) (hb : b≤10) : cap a≤cap b := by
  exact (show ∀ a b : Fin 11,a.val≤b.val→cap a.val≤cap b.val from by decide) ⟨a,by omega⟩ ⟨b,by omega⟩ h

theorem cap_superadd (a b : Nat) (h : a+b≤9) : cap (a+1)+cap (b+1)≤cap (a+b+1) := by
  exact (show ∀ a b : Fin 10,a.val+b.val≤9→cap (a.val+1)+cap (b.val+1)≤cap (a.val+b.val+1) from by decide) ⟨a,by omega⟩ ⟨b,by omega⟩ h

theorem cap_sum {A : Type} (l : List A) (r : A→Nat) (hr : sn l r≤9) :
    sn l (fun a=>cap (r a+1))≤cap (sn l r+1) := by
  induction l with
  | nil => simp [sn,cap]
  | cons a l ih =>
    change r a+sn l r≤9 at hr
    have hh := ih (by omega)
    have hc := cap_superadd (r a) (sn l r) hr
    change cap (r a+1)+sn l (fun a=>cap (r a+1))≤cap (r a+sn l r+1)
    omega

variable {n : Nat}

theorem bucket_cap32 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n) (hs : size f l≤10) :
    orderedCross (bucketsOn X f l) p≤cap (size f l-1+1) := by
  have hl := bucketOn_le X hX f l
  rw [ordered_eq_cross]
  have hh := ten_cross ((bucketsOn X f l).map p) (by simp; omega)
  simp only [List.length_map] at hh
  exact Nat.le_trans hh (cap_mono_small _ _ (by omega) (by omega))

theorem general_cap32 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤9) : layerCross X p f≤74 := by
  have h (l : Fin n) : orderedCross (bucketsOn X f l) p≤cap (size f l-1+1) := bucket_cap32 X hX p f l (size_bound f 10 hr (by decide) l)
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  have hc := cap_sum (vs n) (fun l=>size f l-1) (by rw [rank_sum]; exact hr)
  rw [rank_sum] at hc
  have he := cap_mono_small (rank f+1) 10 (by omega) (by decide)
  exact Nat.le_trans hh (Nat.le_trans hc he)

theorem remainder_cap (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n)
    (hr : rank f≤9) : sn (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)≤cap (rank f-(size f l-1)+1) := by
  have hh := sn_le (vs n)
    (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)
    (fun k=>cap ((if k=l then 0 else size f k-1)+1)) (by
      intro k hk
      by_cases he:k=l
      · simp [he,cap]
      · simpa [he] using bucket_cap32 X hX p f k (size_bound f 10 hr (by decide) k))
  have hc := cap_sum (vs n) (fun k=>if k=l then 0 else size f k-1) (by rw [rank_other]; omega)
  rw [rank_other] at hc
  exact Nat.le_trans hh hc

theorem unfull_cap32 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤9)
    (hn : ∀ l,size f l≤9) : layerCross X p f≤62 := by
  classical
  by_cases hex : ∃ l,1<size f l
  · obtain ⟨l,hl⟩ := hex
    have hroot := bucket_cap32 X hX p f l (by have :=hn l; omega)
    have hrest := remainder_cap X hX p f l hr
    have he : layerCross X p f=orderedCross (bucketsOn X f l) p+sn (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p) := sn_split _ _
    have hb := hn l
    have hmono := cap_mono_small (rank f-(size f l-1)+1) (10-(size f l-1)) (by omega) (by omega)
    have hfin : ∀ r : Fin 10,1≤r.val → r.val≤8 → cap (r.val+1)+cap (10-r.val)≤62 := by decide
    have hlo : 1≤size f l-1 := by omega
    have hhi : size f l-1≤8 := by omega
    have hf := hfin ⟨size f l-1,by omega⟩ hlo hhi
    simp only at hf
    omega
  · have h : ∀ l,orderedCross (bucketsOn X f l) p=0 := by
      intro l
      have hs : size f l≤1 := by have :=not_exists.mp hex l; omega
      have hh := bucket_cap32 X hX p f l (by omega)
      have hc : size f l-1+1=1 := by omega
      rw [hc] at hh
      simp [cap] at hh
      omega
    unfold layerCross
    rw [sn_congr _ _ (fun _=>0) (fun l _=>h l),sn_const]
    simp

theorem through32 (v : Fin n) (p : Fin n→Fin 4) (d : Fin 4) (f : Fin n→Fin n)
    (hr : rank f≤9) (hassign : ∀ w,p w=d → f w=f v) :
    let X := (vs n).erase v
    let a := size f (f v)-1
    let b := counts (X.map p) d
    layerCross X p f+b*(b-1)≤a*(a-1)+cap (10-a) := by
  dsimp only
  let X := (vs n).erase v
  let a := size f (f v)-1
  let b := counts (X.map p) d
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have ha9 : a≤9 := by have :=size_bound f 10 hr (by decide) (f v); omega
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
  have hrest := remainder_cap X hX p f (f v) hr
  have he : layerCross X p f=orderedCross (bucketsOn X f (f v)) p+sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
  change layerCross X p f+b*(b-1)≤a*(a-1)+cap (10-a)
  have hmono := cap_mono_small (rank f-a+1) (10-a) (by omega) (by omega)
  change sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)≤cap (rank f-a+1) at hrest
  omega

#print axioms general_cap32
#print axioms unfull_cap32
#print axioms through32
end Capacity32
