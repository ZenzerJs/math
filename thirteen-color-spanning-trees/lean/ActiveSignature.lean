import Std
import ComponentEnvelope
open ComponentEnvelope AggregateEnvelope
namespace ActiveSignature
abbrev Label (n : Nat) := Fin 13 × Fin n
variable {n : Nat}
def activeColours (f : LayerMap n) (v : Fin n) :=
  cs.filter (fun c=>decide (1<size (f c) (f c v)))
def sig (f : LayerMap n) (v : Fin n) : List (Label n) :=
  (activeColours f v).map (fun c=>(c,f c v))

theorem sig_length (f : LayerMap n) (v : Fin n) :
    (sig f v).length=(vertexSizes f v).length := by
  unfold sig activeColours vertexSizes nontriv fullSizes
  rw [List.length_map,List.length_map,List.filter_map,List.length_map]
  rfl

theorem sig_mem (f : LayerMap n) (v : Fin n) (c : Fin 13) (l : Fin n) :
    (c,l)∈sig f v ↔ l=f c v ∧ 1<size (f c) (f c v) := by
  unfold sig activeColours
  constructor
  · intro hm
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
    have hc := congrArg Prod.fst he
    change d=c at hc; subst d
    exact ⟨(congrArg Prod.snd he).symm,of_decide_eq_true (List.mem_filter.mp hd).2⟩
  · rintro ⟨he,hsize⟩
    subst l
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hsize⟩,rfl⟩

theorem sig_nodup (f : LayerMap n) (v : Fin n) : (sig f v).Nodup := by
  unfold sig
  rw [List.Nodup,List.pairwise_map]
  have hd : (activeColours f v).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange _)
  exact hd.imp (fun h he=>h (congrArg Prod.fst he))

theorem pair_sig (f : LayerMap n) (hc : covers f) (v w : Fin n)
    (hne : v≠w) : ∃ l, l∈sig f v ∧ l∈sig f w := by
  obtain ⟨c,he⟩ := hc v w
  have hv : v∈GeneralForest.bucket (f c) (f c v) := by simp [GeneralForest.bucket]
  have hw : w∈GeneralForest.bucket (f c) (f c v) := by simp [GeneralForest.bucket,he]
  have hd : ([v,w] : List (Fin n)).Nodup := by simp [hne]
  have hsub : ([v,w] : List (Fin n)) ⊆ GeneralForest.bucket (f c) (f c v) := by
    intro a hm
    simp at hm; rcases hm with h|h <;> subst a <;> assumption
  have hsize := hd.length_le_of_subset hsub
  have h1 : 1<size (f c) (f c v) := by
    change 2≤(GeneralForest.bucket (f c) (f c v)).length at hsize
    unfold size; omega
  refine ⟨(c,f c v),(sig_mem f v c _).mpr ⟨rfl,h1⟩, (sig_mem f w c _).mpr ⟨he,?_⟩⟩
  rwa [←he]

def lowVertices (f : LayerMap n) := (vs n).filter (fun v=>decide ((sig f v).length=4))
def lowSigs (f : LayerMap n) := (lowVertices f).map (sig f)

theorem low_count (f : LayerMap n) : (lowSigs f).length=lowCount (rows f) := by
  unfold lowSigs lowVertices lowCount rows
  rw [List.length_map,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp [sig_length]

theorem low_length (f : LayerMap n) (s : List (Label n)) (hm : s∈lowSigs f) :
    s.length=4 ∧ s.Nodup := by
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have hl:=of_decide_eq_true (List.mem_filter.mp hv).2
  subst s
  exact ⟨hl,sig_nodup f v⟩

theorem low_intersect (f : LayerMap n) (hc : covers f) (s t : List (Label n))
    (hs : s∈lowSigs f) (ht : t∈lowSigs f) :
    ∃ l, l∈s ∧ l∈t := by
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hs
  obtain ⟨w,hw,he'⟩ := List.mem_map.mp ht
  subst s; subst t
  by_cases he : v=w
  · subst w
    have hlen: (sig f v).length=4:=of_decide_eq_true (List.mem_filter.mp hv).2
    have hne : sig f v ≠ [] := by intro z; rw [z] at hlen; simp at hlen
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨l,hl,hl⟩
  · exact pair_sig f hc v w he

theorem low_incidence_bound (f : LayerMap n) (l : Label n) :
    ((lowSigs f).filter (fun s=>decide (l∈s))).length≤size (f l.1) l.2 := by
  unfold lowSigs
  rw [List.filter_map,List.length_map]
  have hnd : ((lowVertices f).filter (fun v=>decide (l∈sig f v))).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange _))
  have hsub : ((lowVertices f).filter (fun v=>decide (l∈sig f v))) ⊆ GeneralForest.bucket (f l.1) l.2 := by
    intro v hv
    have hl:=of_decide_eq_true (List.mem_filter.mp hv).2
    have he := ((sig_mem f v l.1 l.2).mp (by cases l; exact hl)).1
    simp [GeneralForest.bucket,he]
  exact hnd.length_le_of_subset hsub

def unique {A:Type} [DecidableEq A] : List A → List A
| [] => []
| a::as => let u:=unique as; if a∈u then u else a::u

theorem unique_mem {A:Type} [DecidableEq A] (xs : List A) (a:A) :
    a∈unique xs ↔ a∈xs := by
  induction xs with
  | nil => simp [unique]
  | cons b bs ih =>
    change a∈(if b∈unique bs then unique bs else b::unique bs) ↔ a∈b::bs
    by_cases hb : b∈unique bs
    · have hx : b∈bs := by
        -- Membership of the head in the tail follows from a separate
        -- subset induction, rather than recursive use of this theorem.
        clear ih a
        induction bs with
        | nil => simp [unique] at hb
        | cons c cs ih2 =>
          change b∈(if c∈unique cs then unique cs else c::unique cs) at hb
          split at hb
          · exact List.mem_cons_of_mem _ (ih2 hb)
          · rcases List.mem_cons.mp hb with h|h
            · subst b; simp
            · exact List.mem_cons_of_mem _ (ih2 h)
      simp [hb,ih]
      grind
    · simp [hb,ih]

theorem unique_nodup {A:Type} [DecidableEq A] (xs : List A) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons a as ih =>
    change (if a∈unique as then unique as else a::unique as).Nodup
    by_cases h : a∈unique as <;> simp [h,ih,List.nodup_cons]

def support (f : LayerMap n) := unique (lowSigs f)
def weight (f : LayerMap n) (s : List (Label n)) : Nat := sn (lowSigs f) (fun a=>if a=s then 1 else 0)

theorem support_positive (f : LayerMap n) (s : List (Label n)) (hm : s∈support f) :
    0<weight f s := by
  have hl : s∈lowSigs f := (unique_mem _ _).mp hm
  have h1 : 1∈(lowSigs f).map (fun a=>if a=s then (1:Nat) else 0) := List.mem_map.mpr ⟨s,hl,by simp⟩
  have hh := member_le_sum _ _ h1
  exact hh

theorem support_weighted_count {A:Type} [DecidableEq A] (xs : List A)
    (P : A→Bool) :
    sn (unique xs) (fun a=>if P a then sn xs (fun b=>if b=a then 1 else 0) else 0)=(xs.filter P).length := by
  have he : sn (unique xs) (fun a=>if P a then sn xs (fun b=>if b=a then 1 else 0) else 0)=
      sn (unique xs) (fun a=>sn xs (fun b=>if b=a ∧ P a=true then 1 else 0)) := by
    apply sn_congr
    intro a ha
    by_cases hp : P a=true
    · simp [hp]
    · simp [hp]
      rw [sn_const]; simp
  rw [he,sn_swap]
  have hi (b:A) (hb:b∈xs) :
      sn (unique xs) (fun a=>if b=a ∧ P a=true then 1 else 0)=(if P b then 1 else 0) := by
    by_cases hp : P b=true
    · have heq : sn (unique xs) (fun a=>if b=a ∧ P a=true then 1 else 0)=
          sn (unique xs) (fun a=>if a=b then 1 else 0) := by
        apply sn_congr
        intro a ha
        by_cases hv : a=b
        · subst a; simp [hp]
        · simp [Ne.symm hv]; exact hv
      rw [heq,sn_count,List.Nodup.count (unique_nodup _)]
      simp [hp,(unique_mem xs b).mpr hb]
    · have heq : sn (unique xs) (fun a=>if b=a ∧ P a=true then 1 else 0)=
          sn (unique xs) (fun _=>0) := by
        apply sn_congr
        intro a ha
        by_cases hv : a=b
        · subst a; simp [hp]
        · simp [Ne.symm hv]
      rw [heq,sn_const]
      simp [hp]
  rw [sn_congr _ _ _ hi,sn_indicator]

theorem support_weight_sum (f : LayerMap n) :
    sn (support f) (weight f)=lowCount (rows f) := by
  have he := support_weighted_count (lowSigs f) (fun _=>true)
  have hf : (lowSigs f).filter (fun _=>true)=lowSigs f := by
    induction lowSigs f with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hf] at he
  unfold support weight
  rw [low_count f] at he
  simpa only [ite_true] using he

theorem support_capacity (f : LayerMap n) (l : Label n) (k:Nat)
    (hk:1≤k) (hr : ∀ c, layerRank f c≤k-1) :
    sn (support f) (fun s=>if l∈s then weight f s else 0)≤k := by
  change sn (unique (lowSigs f)) (fun s=>if l∈s then weight f s else 0)≤k
  calc
    _ = sn (unique (lowSigs f)) (fun s=>if decide (l∈s) then weight f s else 0) := by
      apply sn_congr; intro s hm
      by_cases h : l∈s <;> simp [h]
    _ = ((lowSigs f).filter (fun s=>decide (l∈s))).length :=
      support_weighted_count (lowSigs f) (fun s=>decide (l∈s))
    _ ≤ k := Nat.le_trans (low_incidence_bound f l) (size_bound (f l.1) k (hr l.1) hk l.2)

#print axioms sig_length
#print axioms sig_nodup
#print axioms pair_sig
#print axioms low_count
#print axioms support_weight_sum
#print axioms support_capacity
end ActiveSignature
