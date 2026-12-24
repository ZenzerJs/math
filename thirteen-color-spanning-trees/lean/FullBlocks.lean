import CrossSupply
import SmallExact
namespace FullBlocks
open ComponentEnvelope CrossSupply CrossCounts GeneralForest GeneralForest.Tree
local notation "V" => Fin 16
local notation "C" => Fin 13
local notation "xs" => vs 16
local notation "ys" => cs

abbrev Incidence := V→C→Bool
def e (I : Incidence) (v : V) (c : C) : Nat := if I v c then 1 else 0
def degree (I : Incidence) (v : V) := sn ys (e I v)
def blocksize (I : Incidence) (c : C) := sn xs (fun v=>e I v c)
def common (I : Incidence) (v w : V) := sn ys (fun c=>e I v c*e I w c)
def inter (I : Incidence) (c d : C) := sn xs (fun v=>e I v c*e I v d)

theorem sn_mul_right {A : Type} (l : List A) (g : A→Nat) (k : Nat) :
    sn l (fun a=>g a*k)=sn l g*k := by
  rw [sn_congr _ _ (fun a=>k*g a) (by intro a ha; exact Nat.mul_comm _ _),sn_mul,Nat.mul_comm]

theorem sn_product {A B : Type} (l : List A) (m : List B) (f : A→Nat) (g : B→Nat) :
    sn l f*sn m g=sn l (fun a=>sn m (fun b=>f a*g b)) := by
  rw [sn_congr _ _ (fun a=>f a*sn m g) (fun a _=>sn_mul m (f a) g),sn_mul_right]

theorem sn_transpose {A B : Type} (l : List A) (m : List B) (k : A→A→B→B→Nat) :
    sn l (fun v=>sn l (fun w=>sn m (fun c=>sn m (fun d=>k v w c d)))) =
    sn m (fun c=>sn m (fun d=>sn l (fun v=>sn l (fun w=>k v w c d)))) := by
  rw [sn_congr _ _ _ (fun v _=>sn_swap l m (fun w c=>sn m (fun d=>k v w c d))),sn_swap]
  apply sn_congr
  intro c hc
  rw [sn_congr _ _ _ (fun v _=>sn_swap l m (fun w d=>k v w c d)),sn_swap]

theorem sq_count (I : Incidence) :
    sn xs (fun v=>sn xs (fun w=>common I v w*common I v w)) =
    sn ys (fun c=>sn ys (fun d=>inter I c d*inter I c d)) := by
  unfold common inter
  have h1 : sn xs (fun v=>sn xs (fun w=>sn ys (fun c=>e I v c*e I w c)*sn ys (fun c=>e I v c*e I w c))) =
    sn xs (fun v=>sn xs (fun w=>sn ys (fun c=>sn ys (fun d=>e I v c*e I w c*(e I v d*e I w d))))) := by
    apply sn_congr; intro v hv; apply sn_congr; intro w hw; exact sn_product _ _ _ _
  rw [h1,sn_transpose]
  apply sn_congr; intro c hc; apply sn_congr; intro d hd
  rw [sn_product]
  apply sn_congr; intro v hv; apply sn_congr; intro w hw
  simp [Nat.mul_left_comm,Nat.mul_comm]

theorem common_diag (I : Incidence) (v : V) : common I v v=degree I v := by
  unfold common degree
  apply sn_congr; intro c hc; unfold e; cases I v c <;> simp

theorem inter_diag (I : Incidence) (c : C) : inter I c c=blocksize I c := by
  unfold inter blocksize
  apply sn_congr; intro v hv; unfold e; cases I v c <;> simp

theorem common_symm (I : Incidence) (v w : V) : common I v w=common I w v := by
  unfold common; apply sn_congr; intro c hc; exact Nat.mul_comm _ _

theorem common_row (I : Incidence) (hb : ∀ c,blocksize I c=5) (v : V) :
    sn xs (fun w=>common I v w)=5*degree I v := by
  unfold common
  rw [sn_swap]
  have he : sn ys (fun c=>sn xs (fun w=>e I v c*e I w c))=sn ys (fun c=>5*e I v c) := by
    apply sn_congr; intro c hc
    rw [sn_mul]
    change e I v c*blocksize I c=5*e I v c
    rw [hb]; exact Nat.mul_comm _ _
  rw [he,sn_mul]
  rfl

theorem inter_row (I : Incidence) (c : C) :
    sn ys (fun d=>inter I c d)=sn xs (fun v=>e I v c*degree I v) := by
  unfold inter degree
  rw [sn_swap]
  apply sn_congr; intro v hv
  exact sn_mul ys (e I v c) _

theorem degree_sum (I : Incidence) (hb : ∀ c,blocksize I c=5) : sn xs (degree I)=65 := by
  unfold degree
  rw [sn_swap]
  change sn ys (blocksize I)=65
  rw [sn_congr _ _ (fun _=>5) (fun c _=>hb c),sn_const]
  rfl

theorem common_positive (I : Incidence) (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) (v w : V) (hne : v≠w) : 1≤common I v w := by
  obtain ⟨c,hv,hw⟩ := hp v w hne
  exact member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,by simp [e,hv,hw]⟩)

theorem degree_ge (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) (v : V) : 4≤degree I v := by
  have hh := sn_le xs (fun w=>if w=v then degree I v else 1) (fun w=>common I v w)
    (by
      intro w hw
      by_cases he:w=v
      · subst w; simp [common_diag]
      · simpa [he] using common_positive I hp v w (Ne.symm he))
  have h1 : sn xs (fun w=>if w=v then degree I v else 1)=degree I v+15 := by
    rw [sn_split _ v]
    simp only [ite_true]
    have h : sn xs (fun l=>if l=v then 0 else if l=v then degree I v else 1)=15 := by
      rw [sn_congr _ _ (fun l=>if l=v then 0 else 1) (by intro l hl; by_cases he:l=v <;> simp [he])]
      have hh' : sn xs (fun l=>if l=v then 0 else 1)+sn xs (fun l=>if l=v then 1 else 0)=16 := by
        rw [←sn_add,sn_congr _ _ (fun _=>1) (by intro l hl; by_cases he:l=v <;> simp [he]),sn_const]; rfl
      rw [sn_count] at hh'
      unfold vs at hh'
      rw [List.Nodup.count (List.nodup_finRange _)] at hh'
      simp at hh'; unfold vs; omega
    rw [h]
  rw [h1,common_row I hb v] at hh
  omega

theorem degree_le (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) (v : V) : degree I v≤5 := by
  have hs := degree_sum I hb
  rw [sn_split _ v] at hs
  have hl := sn_le xs (fun w=>if w=v then 0 else 4) (fun w=>if w=v then 0 else degree I w)
    (by intro w hw; by_cases he:w=v <;> simp [he,degree_ge I hb hp])
  have he : sn xs (fun w=>if w=v then 0 else 4)=60 := by
    have hh : sn xs (fun w=>if w=v then 0 else 4)+sn xs (fun w=>if w=v then 4 else 0)=64 := by
      rw [←sn_add,sn_congr _ _ (fun _=>4) (by intro w hw; by_cases he:w=v <;> simp [he]),sn_const]; rfl
    have h4 : sn xs (fun w=>if w=v then 4 else 0)=4 := by
      have hh' := sn_weight xs (fun w=>decide (v=w)) 4
      rw [one_label] at hh'
      rw [sn_congr _ _ (fun w=>if v=w then 4 else 0) (by
        intro w hw
        by_cases he:w=v
        · subst w; rfl
        · simp [he,Ne.symm he])]
      simpa only [decide_eq_true_eq,Nat.one_mul] using hh'
    omega
  omega

theorem sn_single {n : Nat} (v : Fin n) (k : Nat) : sn (vs n) (fun w=>if w=v then k else 0)=k := by
  have hh := sn_weight (vs n) (fun w=>decide (v=w)) k
  rw [one_label] at hh
  rw [sn_congr _ _ (fun w=>if v=w then k else 0) (by
    intro w hw
    by_cases he:w=v
    · subst w; rfl
    · simp [he,Ne.symm he])]
  simpa only [decide_eq_true_eq,Nat.one_mul] using hh

theorem one_high (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) (v w : V) (hne : v≠w) :
    degree I v=4 ∨ degree I w=4 := by
  have hv := degree_ge I hb hp v; have hw := degree_ge I hb hp w
  by_cases h4 : degree I v=4
  · exact Or.inl h4
  · right
    apply Classical.byContradiction
    intro hn
    have h := sn_le xs (fun u=>4+(if u=v then 1 else 0)+(if u=w then 1 else 0)) (degree I) (by
      intro u hu
      have hge := degree_ge I hb hp u
      by_cases h1 : u=v
      · subst u; simp [hne]; omega
      · by_cases h2 : u=w
        · subst u; simp [h1]; omega
        · simp [h1,h2,hge])
    rw [sn_add,sn_add,sn_const,sn_single,sn_single,degree_sum I hb] at h
    have hh : (vs 16).length=16 := rfl
    omega

theorem common_le_two (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) (v w : V) (hne : v≠w) : common I v w≤2 := by
  have haux (v w : V) (hne : v≠w) (h4 : degree I v=4) : common I v w≤2 := by
    have hpos := common_positive I hp v w hne
    have h := sn_le xs (fun u=>1+(if u=v then degree I v-1 else 0)+(if u=w then common I v w-1 else 0))
      (fun u=>common I v u) (by
      intro u hu
      by_cases h1 : u=v
      · subst u; simp [hne,common_diag,h4]
      · by_cases h2 : u=w
        · subst u; simp [h1]; omega
        · have hpos' := common_positive I hp v u (Ne.symm h1)
          simpa [h1,h2] using hpos')
    rw [sn_add,sn_add,sn_const,sn_single,sn_single,common_row I hb v,h4] at h
    have hh : (vs 16).length=16 := rfl
    omega
  rcases one_high I hb hp v w hne with h|h
  · exact haux v w hne h
  · rw [common_symm]
    exact haux w v (Ne.symm hne) h

def ds {A : Type} (l : List A) (f : A→A→Nat) := sn l (fun a=>sn l (f a))

theorem ds_add {A : Type} (l : List A) (f g : A→A→Nat) : ds l (fun a b=>f a b+g a b)=ds l f+ds l g := by
  unfold ds
  rw [sn_congr _ _ _ (fun a _=>sn_add l (f a) (g a)),sn_add]
theorem ds_mul {A : Type} (l : List A) (k : Nat) (f : A→A→Nat) : ds l (fun a b=>k*f a b)=k*ds l f := by
  unfold ds
  rw [sn_congr _ _ _ (fun a _=>sn_mul l k (f a)),sn_mul]
theorem ds_const {A : Type} (l : List A) (k : Nat) : ds l (fun _ _=>k)=l.length*(l.length*k) := by
  unfold ds
  rw [sn_congr _ _ _ (fun _ _=>sn_const l k),sn_const]
theorem ds_single {n : Nat} (f : Fin n→Nat) : ds (vs n) (fun a b=>if b=a then f a else 0)=sn (vs n) f := by
  unfold ds
  exact sn_congr _ _ _ (fun a _=>sn_single a (f a))
theorem ds_le {A : Type} (l : List A) (f g : A→A→Nat) (h : ∀ a∈l,∀ b∈l,f a b≤g a b) : ds l f≤ds l g := by
  unfold ds
  apply sn_le
  intro a ha
  exact sn_le _ _ _ (h a ha)

theorem common_sum (I : Incidence) (hb : ∀ c,blocksize I c=5) : ds xs (common I)=325 := by
  unfold ds
  rw [sn_congr _ _ _ (fun v _=>common_row I hb v),sn_mul,degree_sum I hb]

theorem degree_sq_sum (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) : sn xs (fun v=>degree I v*degree I v)=265 := by
  have he : sn xs (fun v=>degree I v*degree I v+20)=sn xs (fun v=>9*degree I v) := by
    apply sn_congr; intro v hv
    have hl := degree_ge I hb hp v; have hh := degree_le I hb hp v
    have h : degree I v=4 ∨ degree I v=5 := by omega
    rcases h with h|h <;> rw [h]
  rw [sn_add,sn_const,sn_mul,degree_sum I hb] at he
  have hlen : (vs 16).length=16 := rfl
  omega

theorem inter_sum (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) : ds ys (inter I)=265 := by
  unfold ds
  rw [sn_congr _ _ _ (fun c _=>inter_row I c),sn_swap]
  rw [sn_congr _ _ (fun v=>degree I v*degree I v) (by intro v hv; rw [sn_mul_right]; rfl)]
  exact degree_sq_sum I hb hp

theorem correction_sum (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) : sn xs (fun v=>6*(degree I v-3))=102 := by
  have he : sn xs (fun v=>6*(degree I v-3)+18)=sn xs (fun v=>6*degree I v) := by
    apply sn_congr; intro v hv
    have hh := degree_ge I hb hp v
    omega
  rw [sn_add,sn_const,sn_mul,sn_mul,degree_sum I hb] at he
  have hlen : (vs 16).length=16 := rfl
  rw [sn_mul]
  omega

theorem full_blocks_contradiction (I : Incidence) (hb : ∀ c,blocksize I c=5)
    (hp : ∀ v w, v≠w → ∃ c,I v c=true ∧ I w c=true) : False := by
  have huv : ∀ v w, common I v w*common I v w+2≤3*common I v w+(if w=v then 6*(degree I v-3) else 0) := by
    intro v w
    by_cases hw : w=v
    · subst w; rw [common_diag]
      have hh := degree_ge I hb hp v; have hl := degree_le I hb hp v
      have h : degree I v=4 ∨ degree I v=5 := by omega
      rcases h with h|h <;> rw [h] <;> simp
    · have h1 := common_positive I hp v w (Ne.symm hw)
      have h2 := common_le_two I hb hp v w (Ne.symm hw)
      have h : common I v w=1 ∨ common I v w=2 := by omega
      rcases h with h|h <;> simp [hw,h]
  have huc : ∀ c d, 3*inter I c d+(if d=c then 12 else 0)≤inter I c d*inter I c d+2 := by
    intro c d
    by_cases hd : d=c
    · subst d; rw [inter_diag,hb]; simp
    · simp [hd]
      by_cases h : inter I c d≤2
      · have he : inter I c d=0 ∨ inter I c d=1 ∨ inter I c d=2 := by omega
        rcases he with he|he|he <;> rw [he] <;> decide
      · have he := Nat.mul_le_mul_right (inter I c d) (show 3≤inter I c d by omega)
        omega
  have hupper := ds_le xs _ _ (fun v _ w _=>huv v w)
  rw [ds_add,ds_const,ds_add,ds_mul,ds_single,common_sum I hb,correction_sum I hb hp] at hupper
  have hlower := ds_le ys _ _ (fun c _ d _=>huc c d)
  rw [ds_add,ds_mul,inter_sum I hb hp] at hlower
  have hd : ds ys (fun c d=>if d=c then 12 else 0)=156 := by
    change ds (vs 13) (fun c d=>if d=c then 12 else 0)=156
    rw [ds_single,sn_const]; rfl
  rw [hd,ds_add,ds_const] at hlower
  have hsq := sq_count I
  change ds xs (fun v w=>common I v w*common I v w)=ds ys (fun c d=>inter I c d*inter I c d) at hsq
  have hx : (vs 16).length=16 := rfl; have hy : (cs).length=13 := rfl
  rw [hx] at hupper
  rw [hy] at hlower
  omega

theorem all_full_contradiction (f : LayerMap 16) (hc : covers f) (hr : ∀ c,16-componentCount (f c)≤4)
    (hfull : ∀ c, ∃ l : V,size (f c) l=5) : False := by
  classical
  let label (c : C) := Classical.choose (hfull c)
  have hsize (c : C) : size (f c) (label c)=5 := Classical.choose_spec (hfull c)
  let I : Incidence := fun v c=>decide (f c v=label c)
  have hb (c : C) : blocksize I c=5 := by
    unfold blocksize e I
    simp only [decide_eq_true_eq]
    rw [←size_eq_sn,hsize]
  have hsmall (c : C) (l : V) (hl : l≠label c) : size (f c) l≤1 := by
    have hi := rankIdentity (f c)
    rw [sn_split (fun l=>size (f c) l-1) (label c),hsize c] at hi
    have hm : (if l=label c then 0 else size (f c) l-1)≤sn xs (fun l=>if l=label c then 0 else size (f c) l-1) :=
      member_le_sum _ _ (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
    simp [hl] at hm
    have hh := hr c
    omega
  have hp (v w : V) (hne : v≠w) : ∃ c,I v c=true ∧ I w c=true := by
    obtain ⟨l,hv,hw⟩ := ActiveSignature.pair_sig f hc v w hne
    have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
    have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw
    have he : l.2=label l.1 := by
      apply Classical.byContradiction
      intro hn
      have hs := hsmall l.1 l.2 hn
      rw [h1.1] at hs
      omega
    exact ⟨l.1,decide_eq_true (h1.1.symm.trans he),decide_eq_true (h2.1.symm.trans he)⟩
  exact full_blocks_contradiction I hb hp

theorem component_rank_contradiction (f : LayerMap 16) (hc : covers f) (hr : ∀ c,16-componentCount (f c)≤4) : False := by
  obtain ⟨v,hv⟩ := Order16FourList.four_list f hc hr
  exact all_full_contradiction f hc hr (forced_full_layers f hc hr v hv)

theorem actual_order16_lower (colour : Colouring 16 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 16→Fin 16→Prop, GraphTree R ∧ 5≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcap (c : C) : 16-componentCount (components colour c)≤4 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh : graphColourEdges colour c R≤4 := by
      apply Classical.byContradiction
      intro h
      exact hn ⟨c,R,hR,by omega⟩
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hcover : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  exact component_rank_contradiction (actualLayers colour) hcover hcap

theorem exact16 : SmallExact.Exact 16 5 := by
  constructor
  · exact actual_order16_lower
  · exact TreeUpperRestriction.upper_all 16 (by decide)

#print exact16
#print axioms exact16
#print axioms actual_order16_lower
#print axioms full_blocks_contradiction
#print axioms sq_count
#print axioms degree_ge
#print axioms degree_le
end FullBlocks
