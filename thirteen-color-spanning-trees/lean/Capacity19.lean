import Order19
namespace Capacity19
open ComponentEnvelope CrossCounts CrossSupply Order19 GeneralForest

theorem sn_mul_right19 {A : Type} (l : List A) (g : A→Nat) (k : Nat) :
    sn l (fun a=>g a*k)=sn l g*k := FullBlocks.sn_mul_right l g k

def within (l : List (Fin 4)) := sn (List.finRange 4) (fun i=>counts l i*(counts l i-1))

theorem cross_within (l : List (Fin 4)) : cross l+within l=l.length*(l.length-1) := by
  unfold cross within
  rw [←sn_add]
  have he (i : Fin 4) : counts l i*(l.length-counts l i)+counts l i*(counts l i-1)=counts l i*(l.length-1) := by
    rw [←Nat.mul_add]
    by_cases h : counts l i=0
    · simp [h]
    · have hh := count_le_length l i
      congr 1
      omega
  rw [sn_congr _ _ _ (fun i _=>he i),sn_mul_right19,countsum]

theorem cross_le_total (l : List (Fin 4)) : cross l≤l.length*(l.length-1) := by
  have h := cross_within l
  omega

theorem through_cancel (l : List (Fin 4)) (i : Fin 4) : cross l + counts l i*(counts l i-1)≤l.length*(l.length-1) := by
  have h := cross_within l
  have hh : counts l i*(counts l i-1)≤within l := member_le_sum _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  omega

theorem six_cross (l : List (Fin 4)) (hl : l.length≤6) : cross l≤26 := by
  have h : ∀ a b c d q : Fin 7, a.val+b.val+c.val+d.val=q.val →
      a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val)≤26 := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  exact h ⟨counts l 0,by have:=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩ ⟨l.length,by omega⟩ hs

theorem six_rank_cross (l : List (Fin 4)) (hl : l.length≤6) :
    5*cross l≤26*(l.length-1) := by
  have h : ∀ a b c d q : Fin 7, a.val+b.val+c.val+d.val=q.val →
      5*(a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val))≤26*(q.val-1) := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  exact h ⟨counts l 0,by have:=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩ ⟨l.length,by omega⟩ hs

variable {n : Nat}
def blocks (f : Fin n→Fin n) := sn (vs n) (fun l=>if 1<size f l then 1 else 0)
def rank (f : Fin n→Fin n) := n-componentCount f

theorem rank_sum (f : Fin n→Fin n) : sn (vs n) (fun l=>size f l-1)=rank f := by
  have h := rankIdentity f
  unfold rank
  omega

theorem blocks_le_rank (f : Fin n→Fin n) : blocks f≤rank f := by
  unfold blocks
  rw [←rank_sum]
  apply sn_le; intro l hl; split <;> omega

theorem general_cap19 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤5) : layerCross X p f≤26 := by
  have h (l : Fin n) : 5*orderedCross (bucketsOn X f l) p≤26*(size f l-1) := by
    have hs := size_bound f 6 hr (by decide) l
    have hlen := bucketOn_le X hX f l
    rw [ordered_eq_cross]
    have hh := six_rank_cross ((bucketsOn X f l).map p) (by simp; omega)
    simp only [List.length_map] at hh; omega
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  rw [sn_mul,sn_mul,rank_sum] at hh
  change 5*layerCross X p f≤26*rank f at hh
  omega

theorem rank_other (f : Fin n→Fin n) (l : Fin n) :
    sn (vs n) (fun k=>if k=l then 0 else size f k-1)=rank f-(size f l-1) := by
  have h := rank_sum f
  rw [sn_split (fun l=>size f l-1) l] at h
  omega

theorem blocks_other (f : Fin n→Fin n) (l : Fin n) (hl : 1<size f l) :
    sn (vs n) (fun k=>if k=l then 0 else if 1<size f k then 1 else 0)=blocks f-1 := by
  have hh := sn_split (fun k=>if 1<size f k then 1 else 0) l
  change blocks f=(if 1<size f l then 1 else 0)+_ at hh
  simp [hl] at hh
  omega

theorem blocks_ge_if_size (f : Fin n→Fin n) (l : Fin n) (hl : 1<size f l) : 1≤blocks f := by
  have h := sn_split (fun k=>if 1<size f k then 1 else 0) l
  unfold blocks
  simp [hl] at h
  omega

theorem other_size_cap (f : Fin n→Fin n) (l k : Fin n) (hk : k≠l) :
    size f k-1≤rank f-(size f l-1) := by
  have hh := member_le_sum ((vs n).map (fun j=>if j=l then 0 else size f j-1)) (if k=l then 0 else size f k-1)
    (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)
  change (if k=l then 0 else size f k-1)≤sn (vs n) (fun j=>if j=l then 0 else size f j-1) at hh
  rw [rank_other] at hh
  simpa [hk] using hh

theorem blocks_rank_excluding (f : Fin n→Fin n) (l : Fin n) (hl : 1<size f l) :
    blocks f-1≤rank f-(size f l-1) := by
  rw [←blocks_other f l hl,←rank_other]
  apply sn_le
  intro k hk
  by_cases h:k=l
  · simp [h]
  · simp [h]; split <;> omega

#print axioms cross_within
#print axioms through_cancel
#print axioms general_cap19
end Capacity19
