import Std
import AggregateEnvelope
import GeneralForest
open ListNormalize LocalEnvelope AggregateEnvelope GeneralForest
namespace ComponentEnvelope

def sn {A : Type} (xs : List A) (f : A→Nat) : Nat := (xs.map f).sum
def sr {A : Type} (xs : List A) (f : A→Rat) : Rat := (xs.map f).sum
def si {A : Type} (xs : List A) (f : A→Int) : Int := (xs.map f).sum

theorem sn_add {A : Type} (xs : List A) (f g : A→Nat) :
    sn xs (fun a=>f a+g a)=sn xs f+sn xs g := by
  induction xs with
  | nil => simp [sn]
  | cons a as ih => simp [sn,List.sum_cons] at ih ⊢; omega
theorem sr_add {A : Type} (xs : List A) (f g : A→Rat) :
    sr xs (fun a=>f a+g a)=sr xs f+sr xs g := by
  induction xs with
  | nil => simp [sr] <;> grind
  | cons a as ih => simp [sr,List.sum_cons] at ih ⊢; grind
theorem sn_congr {A : Type} (xs : List A) (f g : A→Nat)
    (h : ∀ a∈xs, f a=g a) : sn xs f=sn xs g := by
  unfold sn
  congr 1
  exact List.map_congr_left h
theorem sr_congr {A : Type} (xs : List A) (f g : A→Rat)
    (h : ∀ a∈xs, f a=g a) : sr xs f=sr xs g := by
  unfold sr
  congr 1
  exact List.map_congr_left h
theorem sn_swap {A B : Type} (xs : List A) (ys : List B) (f : A→B→Nat) :
    sn xs (fun a=>sn ys (f a))=sn ys (fun b=>sn xs (fun a=>f a b)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons b bs ih => simp [sn] at ih ⊢; exact ih
  | cons a as ih =>
    change sn ys (f a)+sn as (fun x=>sn ys (f x)) =
      sn ys (fun b=>f a b+sn as (fun x=>f x b))
    rw [ih,sn_add]
theorem sr_swap {A B : Type} (xs : List A) (ys : List B) (f : A→B→Rat) :
    sr xs (fun a=>sr ys (f a))=sr ys (fun b=>sr xs (fun a=>f a b)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons b bs ih => simp [sr] at ih ⊢; grind
  | cons a as ih =>
    change sr ys (f a)+sr as (fun x=>sr ys (f x)) =
      sr ys (fun b=>f a b+sr as (fun x=>f x b))
    rw [ih,sr_add]
theorem sn_le {A : Type} (xs : List A) (f g : A→Nat)
    (h : ∀ a∈xs, f a≤g a) : sn xs f≤sn xs g := by
  induction xs with
  | nil => simp [sn]
  | cons a as ih =>
    have ha:=h a (by simp)
    have ht:=ih (by intro b hb; exact h b (by simp [hb]))
    simp [sn] at ht ⊢
    omega

theorem sn_const {A : Type} (xs : List A) (k : Nat) :
    sn xs (fun _=>k)=xs.length*k := by
  induction xs with
  | nil => simp [sn]
  | cons a as ih => simp [sn] at ih ⊢; rw [ih,Nat.add_mul]; omega
theorem sr_const {A : Type} (xs : List A) (k : Rat) :
    sr xs (fun _=>k)=(xs.length:Rat)*k := by
  induction xs with
  | nil => simp [sr] <;> grind
  | cons a as ih => simp [sr] at ih ⊢; rw [ih]; grind
theorem sn_indicator {A : Type} (xs : List A) (p : A→Bool) :
    sn xs (fun a=>if p a then 1 else 0)=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases he:p a <;> simp [sn,he] at ih ⊢ <;> omega

def vs (n : Nat) := List.finRange n
def cs := List.finRange 13
def size {n : Nat} (f : Fin n→Fin n) (l : Fin n) : Nat := (bucket f l).length

theorem size_eq_sn {n : Nat} (f : Fin n→Fin n) (l : Fin n) :
    size f l=sn (vs n) (fun v=>if f v=l then 1 else 0) := by
  unfold size bucket vs
  rw [←sn_indicator]
  congr 1
  apply funext
  intro v
  simp

theorem sn_count {A : Type} [DecidableEq A] (xs : List A) (a : A) :
    sn xs (fun b=>if b=a then 1 else 0)=xs.count a := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    by_cases he : b=a
    · simp [sn,he] at ih ⊢
      omega
    · simp [sn,he] at ih ⊢
      omega

theorem member_le_sum (xs : List Nat) (a : Nat) (hm : a∈xs) : a≤xs.sum := by
  induction xs with
  | nil => contradiction
  | cons b rest ih =>
    rcases List.mem_cons.mp hm with h|h
    · subst a; simp
    · have h2:=ih h; simp; omega

theorem totalSizes {n : Nat} (f : Fin n→Fin n) :
    sn (vs n) (size f)=n := by
  have he : sn (vs n) (size f) =
      sn (vs n) (fun l=>sn (vs n) (fun v=>if f v=l then 1 else 0)) :=
    sn_congr _ _ _ (fun l _=>size_eq_sn f l)
  rw [he,sn_swap]
  have hi (v : Fin n) : sn (vs n) (fun l=>if f v=l then 1 else 0)=1 := by
    have h1 : sn (vs n) (fun l=>if f v=l then 1 else 0)= (vs n).count (f v) := by
      have heq := sn_count (vs n) (f v)
      simpa only [eq_comm] using heq
    rw [h1]
    unfold vs
    rw [List.Nodup.count (List.nodup_finRange _)]
    simp
  rw [sn_congr _ _ _ (fun v _=>hi v),sn_const]
  simp [vs]

theorem rankIdentity {n : Nat} (f : Fin n→Fin n) :
    sn (vs n) (fun l=>size f l-1) + componentCount f=n := by
  have htot:=totalSizes f
  have hpos : componentCount f=sn (vs n) (fun l=>if 0<size f l then 1 else 0) := by
    unfold componentCount
    rw [List.filter_map,List.length_map,←sn_indicator]
    congr 1
    apply funext; intro l; simp [size] <;> rfl
  rw [hpos,←sn_add]
  have hi (l : Fin n) : size f l-1+(if 0<size f l then 1 else 0)=size f l := by
    by_cases he : 0<size f l <;> simp [he] <;> omega
  rw [sn_congr _ _ _ (fun l _=>hi l),htot]

theorem size_pos {n : Nat} (f : Fin n→Fin n) (v : Fin n) : 0<size f (f v) := by
  have hm : v∈bucket f (f v) := by simp [bucket,List.mem_finRange]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hm)

theorem size_bound {n : Nat} (f : Fin n→Fin n) (k : Nat)
    (hr : n-componentCount f≤k-1) (hk : 1≤k) (l : Fin n) : size f l≤k := by
  have hid:=rankIdentity f
  have ht : size f l-1≤sn (vs n) (fun l=>size f l-1) := by
    unfold sn
    exact member_le_sum _ _ (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
  omega

variable {n : Nat}
abbrev LayerMap (n : Nat) := Fin 13 → Fin n → Fin n
def covers (f : LayerMap n) := ∀ v w, ∃ c, f c v=f c w
def fullSizes (f : LayerMap n) (v : Fin n) : List Nat :=
  cs.map (fun c=>size (f c) (f c v))
def nontriv (xs : List Nat) : List Int :=
  (xs.filter (fun s=>decide (1<s))).map Int.ofNat
def vertexSizes (f : LayerMap n) (v : Fin n) : List Int := nontriv (fullSizes f v)

theorem sumSizes_ge (f : LayerMap n) (hc : covers f) (v : Fin n) :
    (fullSizes f v).sum ≥ n+12 := by
  have he : (fullSizes f v).sum = sn cs (fun c=>sn (vs n) (fun w=>if f c v=f c w then 1 else 0)) := by
    unfold fullSizes sn
    congr 1
    apply List.map_congr_left
    intro c hm
    rw [size_eq_sn]
    unfold sn
    congr 1
    apply List.map_congr_left
    intro w hw
    simp [eq_comm]
  rw [he,sn_swap]
  have hp (w : Fin n) : (1+(if w=v then 12 else 0)) ≤ sn cs (fun c=>if f c v=f c w then 1 else 0) := by
    by_cases hv : w=v
    · subst w
      rw [sn_congr _ _ (fun _=>1) (by intro c _; simp),sn_const]
      simp [cs]
    · obtain ⟨c,hc'⟩ := hc v w
      have hm : 1∈cs.map (fun c=>if f c v=f c w then (1:Nat) else 0) :=
        List.mem_map.mpr ⟨c,List.mem_finRange _,by simp [hc']⟩
      have ht:=member_le_sum _ _ hm
      simp [hv,sn]; exact ht
  have hs := sn_le (vs n) _ _ (fun w _=>hp w)
  rw [sn_add,sn_const] at hs
  have h12 : sn (vs n) (fun w=>if w=v then 12 else 0)=12 := by
    have he : sn (vs n) (fun w=>if w=v then 12 else 0) = 12*(vs n).count v := by
      induction (vs n) with
      | nil => rfl
      | cons a as ih =>
        by_cases ha : a=v
        · simp [sn,ha] at ih ⊢; rw [ih,Nat.mul_add]; omega
        · simp [sn,ha] at ih ⊢; omega
    rw [he]; unfold vs; rw [List.Nodup.count (List.nodup_finRange _)]; simp
  rw [h12] at hs
  simpa [vs] using hs

theorem nontriv_rank (xs : List Nat) (hp : ∀ s∈xs, 0<s) :
    (nontriv xs).sum-(nontriv xs).length = (xs.sum:Int)-(xs.length:Int) := by
  induction xs with
  | nil => simp [nontriv]
  | cons a as ih =>
    have h1:=hp a (by simp)
    have h2:=ih (by intro b hm; exact hp b (by simp [hm]))
    by_cases ha : 1<a
    · simp [nontriv,ha] at h2 ⊢
      omega
    · have ha' : a=1 := by omega
      subst a
      simp [nontriv] at h2 ⊢
      omega

theorem vertex_admissible (h : Int) (hh : 2≤h)
    (hn : (n:Int)=13*h+2) (f : LayerMap n) (hc : covers f)
    (hr : ∀ c, n-componentCount (f c)≤(4*h).toNat-1) (v : Fin n) :
    admissible h (vertexSizes f v) := by
  have hk : ((4*h).toNat:Int)=4*h := Int.toNat_of_nonneg (by omega)
  have hpos (s : Nat) (hm : s∈fullSizes f v) : 0<s := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
    exact size_pos (f c) v
  have hbound : bounded (4*h) (vertexSizes f v) := by
    intro a ha
    unfold vertexSizes nontriv at ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs',h2⟩ := List.mem_filter.mp hs
    have ha2 : 1<s := of_decide_eq_true h2
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hs'
    have h3 := size_bound (f c) (4*h).toNat (hr c) (by omega) (f c v)
    change 2≤(size (f c) (f c v):Int) ∧ (size (f c) (f c v):Int)≤4*h
    omega
  have hlen : (fullSizes f v).length=13 := by simp [fullSizes,cs]
  have maxd : (vertexSizes f v).length≤13 := by
    unfold vertexSizes nontriv
    rw [List.length_map,←hlen]
    exact List.length_filter_le _ _
  have hsum:=sumSizes_ge f hc v
  have hnr:=nontriv_rank (fullSizes f v) hpos
  change (vertexSizes f v).sum-(vertexSizes f v).length =
      ((fullSizes f v).sum:Int)-((fullSizes f v).length:Int) at hnr
  have hRank : 13*h+1+((vertexSizes f v).length:Int)≤(vertexSizes f v).sum := by omega
  have hMin : 4≤(vertexSizes f v).length := by
    by_cases h4 : 4≤(vertexSizes f v).length
    · exact h4
    · exfalso
      have hle:=LowerSum.sum_le_uniform (4*h) (vertexSizes f v) (fun a hm=>(hbound a hm).2)
      have hm : ((vertexSizes f v).length:Int)*(4*h-1) ≤ 3*(4*h-1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have he : ((vertexSizes f v).length:Int)*(4*h-1) = (4*h)*((vertexSizes f v).length:Int)-((vertexSizes f v).length:Int) := by grind
      rw [he] at hm
      omega
  exact ⟨hMin,maxd,hbound,hRank⟩

theorem sr_filter_const {A : Type} (xs : List A) (p : A→Bool) (k : Rat) :
    sr xs (fun a=>if p a then k else 0)=((xs.filter p).length:Rat)*k := by
  induction xs with
  | nil => simp [sr] <;> grind
  | cons a as ih =>
    cases he : p a <;> simp [sr,he] at ih ⊢ <;> grind

theorem sr_of_sn {A : Type} (xs : List A) (f : A→Nat) :
    sr xs (fun a=>(f a:Rat))=(sn xs f:Rat) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [sr,sn,Rat.natCast_add] at ih ⊢
    rw [ih]

theorem componentCount_eq_sn {n : Nat} (f : Fin n→Fin n) :
    componentCount f=sn (vs n) (fun l=>if 0<size f l then 1 else 0) := by
  unfold componentCount
  rw [List.filter_map,List.length_map,←sn_indicator]
  congr 1
  apply funext; intro l; simp [size] <;> rfl

theorem one_label {n : Nat} (l : Fin n) :
    ((vs n).filter (fun u=>decide (l=u))).length=1 := by
  rw [←sn_indicator]
  have he := sn_count (vs n) l
  simp only [decide_eq_true_eq] at *
  have ht : sn (vs n) (fun a=>if l=a then 1 else 0)=(vs n).count l := by
    simpa only [eq_comm] using he
  rw [ht]; unfold vs
  rw [List.Nodup.count (List.nodup_finRange _)]; simp

theorem bucket_reciprocal_sum {n : Nat} (f : Fin n→Fin n) :
    sr (vs n) (fun v=>recip (size f (f v):Int))=(componentCount f:Rat) := by
  have hp (v : Fin n) : sr (vs n) (fun l=>if f v=l then recip (size f l:Int) else 0)=recip (size f (f v):Int) := by
    have he : sr (vs n) (fun l=>if f v=l then recip (size f l:Int) else 0)=
        sr (vs n) (fun l=>if decide (f v=l) then recip (size f (f v):Int) else 0) := by
      apply sr_congr; intro l hl
      by_cases h : f v=l <;> simp [h]
    rw [he,sr_filter_const,one_label]
    simp <;> grind
  have he : sr (vs n) (fun v=>recip (size f (f v):Int)) =
      sr (vs n) (fun v=>sr (vs n) (fun l=>if f v=l then recip (size f l:Int) else 0)) :=
    sr_congr _ _ _ (fun v _=>(hp v).symm)
  rw [he,sr_swap,componentCount_eq_sn,←sr_of_sn]
  apply sr_congr; intro l hl
  have heq : sr (vs n) (fun v=>if f v=l then recip (size f l:Int) else 0) =
      ((size f l):Rat)*recip (size f l:Int) := by
    have hh := sr_filter_const (vs n) (fun v=>decide (f v=l)) (recip (size f l:Int))
    have hl' : ((vs n).filter (fun v=>decide (f v=l))).length=size f l := by
      unfold size bucket vs
      congr 1
    rw [hl'] at hh
    simpa only [decide_eq_true_eq] using hh
  rw [heq]
  by_cases hs : 0<size f l
  · have hz : ((size f l):Rat)≠0 := by exact_mod_cast (show size f l≠0 by omega)
    have hc := Rat.mul_inv_cancel ((size f l):Rat) hz
    unfold recip
    simp [hs,Rat.intCast_natCast,hc]
  · have hz : size f l=0 := by omega
    simp [hz,recip] <;> grind

theorem filtered_deficiency (xs : List Nat) (hp : ∀ a∈xs, 0<a) :
    deficiency (nontriv xs)=4-(xs.length:Rat)+sr xs (fun s=>recip (s:Int)) := by
  induction xs with
  | nil => simp [deficiency,nontriv,recipSum,sr] <;> grind
  | cons a as ih =>
    have h1:=hp a (by simp)
    have h2:=ih (by intro b hm; exact hp b (by simp [hm]))
    by_cases ha : 1<a
    · simp [deficiency,nontriv,recipSum,sr,ha] at h2 ⊢
      grind
    · have ha' : a=1 := by omega
      subst a
      have hc:=Rat.mul_inv_cancel (1:Rat) (by decide)
      have hrec : recip 1=1 := by unfold recip; simp at *; grind
      simp [deficiency,nontriv,recipSum,sr,hrec] at h2 ⊢
      grind

def rows (f : LayerMap n) : List (List Int) := (vs n).map (vertexSizes f)
def layerRank (f : LayerMap n) (c : Fin 13) : Nat := n-componentCount (f c)

theorem vertex_deficiency_eq (f : LayerMap n) (v : Fin n) :
    deficiency (vertexSizes f v) = -9 + sr cs (fun c=>recip (size (f c) (f c v):Int)) := by
  have hp : ∀ s∈fullSizes f v, 0<s := by
    intro s hm
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
    exact size_pos (f c) v
  have he := filtered_deficiency (fullSizes f v) hp
  change deficiency (vertexSizes f v)=4-((fullSizes f v).length:Rat)+
    sr (fullSizes f v) (fun s=>recip (s:Int)) at he
  have hlen : (fullSizes f v).length=13 := by simp [fullSizes,cs]
  rw [hlen] at he
  have he' : deficiency (vertexSizes f v)=4-(13:Rat)+sr cs (fun c=>recip (size (f c) (f c v):Int)) := by
    simpa only [fullSizes,sr,List.map_map,Function.comp_def,Rat.natCast_ofNat] using he
  grind

theorem totalDeficiency_eq (f : LayerMap n) :
    total (rows f) = 4*(n:Rat) - (sn cs (layerRank f):Rat) := by
  unfold total rows
  rw [List.map_map]
  change sr (vs n) (fun v=>deficiency (vertexSizes f v)) = _
  rw [sr_congr _ _ _ (fun v _=>vertex_deficiency_eq f v),sr_add,sr_const,sr_swap]
  rw [sr_congr _ _ _ (fun c _=>bucket_reciprocal_sum (f c))]
  have hcnt : ∀ c, componentCount (f c)≤n := by
    intro c
    have h:=rankIdentity (f c)
    omega
  have hsum : sr cs (fun c=>(layerRank f c:Rat))+sr cs (fun c=>(componentCount (f c):Rat))=(13:Rat)*(n:Rat) := by
    rw [←sr_add]
    have hh (c : Fin 13) : (layerRank f c:Rat)+(componentCount (f c):Rat)=(n:Rat) := by
      have hc0:=hcnt c
      have hn : layerRank f c+componentCount (f c)=n := by unfold layerRank; omega
      exact_mod_cast hn
    rw [sr_congr _ _ _ (fun c _=>hh c),sr_const]
    simp [cs]
  rw [sr_of_sn] at hsum
  simp [vs]
  grind

theorem totalDeficiency_ge (h : Int) (hh : 2≤h) (hn : (n:Int)=13*h+2)
    (f : LayerMap n) (hr : ∀ c, n-componentCount (f c)≤(4*h).toNat-1) :
    21≤total (rows f) := by
  have hk : ((4*h).toNat:Int)=4*h := Int.toNat_of_nonneg (by omega)
  have hcap:=sn_le cs (layerRank f) (fun _=>(4*h).toNat-1) (by intro c _; exact hr c)
  rw [sn_const] at hcap
  have hc : (sn cs (layerRank f):Int)≤13*(4*h-1) := by
    have hlen : cs.length=13 := by simp [cs]
    rw [hlen] at hcap
    omega
  have hcr : ((sn cs (layerRank f)):Rat)≤((13*(4*h-1):Int):Rat) := by exact_mod_cast hc
  have hnr : (n:Rat)=((13*h+2:Int):Rat) := by exact_mod_cast hn
  rw [totalDeficiency_eq,hnr]
  simp [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at hcr ⊢
  grind

-- All graph/layer/counting and reciprocal estimates are now formal.
-- Only the four-signature plane result giving this low-count cap remains
-- as an explicit assumption.
theorem component_rank_contradiction (h : Int) (hh : 2≤h) (hn : (n:Int)=13*h+2)
    (f : LayerMap n) (hc : covers f)
    (hr : ∀ c, n-componentCount (f c)≤(4*h).toNat-1)
    (ht : (lowCount (rows f):Int)≤12*h) : False := by
  have ha : ∀ xs∈rows f, admissible h xs := by
    intro xs hm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact vertex_admissible h hh hn f hc hr v
  have hlen : ((rows f).length:Int)=13*h+2 := by simpa [rows,vs] using hn
  exact listContradiction h hh (rows f) ha hlen ht (totalDeficiency_ge h hh hn f hr)

noncomputable def actualLayers (colour : Fin n→Fin n→Fin 13) : LayerMap n := components colour

theorem actual_rank_contradiction (h : Int) (hh : 2≤h) (hn : (n:Int)=13*h+2)
    (colour : Fin n→Fin n→Fin 13) (hs : ∀ v w, colour v w=colour w v)
    (hr : ∀ c, n-componentCount (components colour c)≤(4*h).toNat-1)
    (ht : (lowCount (rows (actualLayers colour)):Int)≤12*h) : False := by
  apply component_rank_contradiction h hh hn (actualLayers colour) _ hr ht
  intro v w
  exact ⟨colour v w,components_consistent colour hs v w⟩

#print axioms totalDeficiency_eq
#print axioms totalDeficiency_ge
#print axioms component_rank_contradiction
#print axioms actual_rank_contradiction
#print axioms bucket_reciprocal_sum
#print axioms filtered_deficiency
#print axioms rankIdentity
#print axioms size_bound
#print axioms sumSizes_ge
#print axioms vertex_admissible
end ComponentEnvelope
