import ThirdJumpBudget
import ThirdCollisionBase
namespace ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree ActiveSignature ThirdCollisionBase

variable {N : Nat}

def mainI (f : LayerMap N) (m : Fin 13→Fin N) : Incidence N := fun v c=>decide (f c v=m c)
theorem main_bs (f : LayerMap N) (m : Fin 13→Fin N) (c : Fin 13) : bs (mainI f m) c=size (f c) (m c) := by
  unfold bs E mainI
  simp only [decide_eq_true_eq]
  rw [←size_eq_sn]
theorem main_deg_eq (f : LayerMap N) (m : Fin 13→Fin N) (v : Fin N) : deg (mainI f m) v=mainDeg f m v := by
  unfold deg E mainI mainDeg
  simp only [decide_eq_true_eq]
  rfl
theorem main_co_positive (f : LayerMap N) (m : Fin 13→Fin N) (v w : Fin N) (c : Fin 13)
    (hv : f c v=m c) (hw : f c w=m c) : positive (co (mainI f m) v w)=1 := by
  have hx : 1≤co (mainI f m) v w := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,by simp [E,mainI,hv,hw]⟩)
  unfold positive
  split <;> omega

def eps (f : LayerMap N) (m : Fin 13→Fin N) (v : Fin N) :=
  sn cs (fun c=>if f c v=m c then 0 else size (f c) (f c v)-1)

theorem main_cover_rows (f : LayerMap N) (hc : covers f) (m : Fin 13→Fin N) :
    ∀ v : Fin N,N-1≤rowOff (vs N) (fun w=>positive (co (mainI f m) v w)) v+eps f m v := by
  intro v
  let I := mainI f m
  let R (w : Fin N) (c : Fin 13) : Nat :=
    if f c v=m c then 0 else if w=v then 0 else if f c w=f c v then 1 else 0
  have hpoint (w : Fin N) : (if w=v then 0 else 1)≤
      (if w=v then 0 else positive (co I v w))+sn cs (R w) := by
    by_cases hw:w=v
    · simp [hw]
    · by_cases hp : 0<co I v w
      · simp [hw,positive,hp]
      · obtain ⟨c,hc'⟩ := hc v w
        have he : f c v≠m c := by
          intro he
          have hx := main_co_positive f m v w c he (hc'.symm.trans he)
          have hz : co I v w=0 := by omega
          change positive (co I v w)=1 at hx
          rw [hz] at hx
          simp [positive] at hx
        have hr : R w c=1 := by simp [R,hw,he,hc'.symm]
        have hR : 1≤sn cs (R w) := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,hr⟩)
        simp [hw,positive,hp]
        omega
  have hsum := sn_le (vs N) _ _ (fun w _=>hpoint w)
  rw [sn_add,sn_swap] at hsum
  have hNsum : sn (vs N) (fun w=>if w=v then 0 else 1)=N-1 := by
    have hx := sn_split (fun _ : Fin N=>1) v
    rw [sn_const,show (vs N).length=N from List.length_finRange] at hx
    omega
  rw [hNsum] at hsum
  have hres : sn cs (fun c=>sn (vs N) (fun w=>R w c))=eps f m v := by
    unfold eps
    apply sn_congr
    intro c hc'
    by_cases he : f c v=m c
    · simp [R,he,sn_const]
    · simp only [R,he,ite_false]
      have hx := sn_split (fun w=>if f c w=f c v then 1 else 0) v
      rw [←size_eq_sn] at hx
      simp at hx
      omega
  rw [hres] at hsum
  exact hsum

/-- Generalize the existing bucket_cost by allowing an arbitrary label weight. -/
theorem bucket_weight_sum (f : Fin N→Fin N) (g : Fin N→Nat) :
    sn (vs N) (fun v=>g (f v))=sn (vs N) (fun l=>size f l*g l) := by
  have hone (v : Fin N) : sn (vs N) (fun l=>if f v=l then g l else 0)=g (f v) := by
    rw [sn_congr _ _ (fun l=>if l=f v then g (f v) else 0) (by intro l hl; by_cases h:l=f v <;> simp [h,eq_comm])]
    exact FullBlocks.sn_single (f v) (g (f v))
  rw [sn_congr _ _ _ (fun v _=>(hone v).symm),sn_swap]
  apply sn_congr
  intro l hl
  rw [sn_congr _ _ (fun v=>g l*(if f v=l then 1 else 0)) (by intro v hv; by_cases h:f v=l <;> simp [h]),sn_mul,←size_eq_sn,Nat.mul_comm]

theorem eps_budget (K : Nat) (hk : 1≤K) (f : LayerMap N) (hr : ∀ c,rank (f c)≤K-1)
    (m : Fin 13→Fin N) (hpos : ∀ c,1≤size (f c) (m c)) :
    let D := sn cs (fun c=>K-size (f c) (m c))
    sn (vs N) (eps f m)≤D*(D+1) := by
  dsimp only
  let q (c : Fin 13) := K-size (f c) (m c)
  let D := sn cs q
  change sn (vs N) (eps f m)≤D*(D+1)
  have hq (c : Fin 13) : q c≤D := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)
  have hrem (c : Fin 13) : rank (f c)-(size (f c) (m c)-1)≤q c := by
    unfold q
    have hx := hr c
    have hp := hpos c
    omega
  have hcolor (c : Fin 13) : sn (vs N) (fun v=>if f c v=m c then 0 else size (f c) (f c v)-1)≤(q c+1)*q c := by
    rw [bucket_weight_sum (f c) (fun l=>if l=m c then 0 else size (f c) l-1)]
    have hp (l : Fin N) : size (f c) l*(if l=m c then 0 else size (f c) l-1)≤(q c+1)*(if l=m c then 0 else size (f c) l-1) := by
      by_cases he:l=m c
      · simp [he]
      · have h1 := other_size_cap (f c) (m c) l he
        have h2 := hrem c
        exact Nat.mul_le_mul_right _ (show size (f c) l≤q c+1 by omega)
    have hs := sn_le (vs N) _ _ (fun l _=>hp l)
    rw [sn_mul,rank_other] at hs
    have hx := Nat.mul_le_mul_left (q c+1) (hrem c)
    omega
  unfold eps
  rw [sn_swap]
  have ht := sn_le cs _ (fun c=>(D+1)*q c) (by
    intro c hc'
    exact Nat.le_trans (hcolor c) (Nat.mul_le_mul_right _ (by have :=hq c; omega)))
  rw [sn_mul] at ht
  change _≤(D+1)*D at ht
  simpa [Nat.mul_comm] using ht

theorem main_moments (K : Nat) (hk : 1 ≤ K) (f : LayerMap N) (hr : ∀ c, rank (f c) ≤ K-1) (m : Fin 13 → Fin N) :
    let D := sn cs (fun c => K-size (f c) (m c))
    sn (vs N) (deg (mainI f m)) + D = 13*K ∧
    sn cs (fun c => sq (bs (mainI f m) c)) + (2*K-D)*D ≤ 13*K*K := by
  dsimp only
  let I := mainI f m
  let q := fun c => K-size (f c) (m c)
  let D := sn cs q
  change sn (vs N) (deg I)+D=13*K ∧ sn cs (fun c => sq (bs I c))+(2*K-D)*D≤13*K*K
  have hb (c : Fin 13) : bs I c ≤ K := by
    rw [show bs I c = size (f c) (m c) from main_bs f m c]
    exact size_bound (f c) K (hr c) hk (m c)
  have he (c : Fin 13) : bs I c+q c=K := by
    have hc := hb c
    have hs : bs I c = size (f c) (m c) := main_bs f m c
    dsimp [q]
    omega
  have hqle (c : Fin 13) : q c≤D := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)
  constructor
  · rw [incidence_sum]
    change sn cs (bs I)+sn cs q=13*K
    rw [←sn_add]
    calc
      _ = sn cs (fun _=>K) := sn_congr _ _ _ (fun c _=>he c)
      _ = _ := by simp [sn_const,cs]
  · have hpoint (c : Fin 13) : sq (bs I c)+(2*K-D)*q c≤K*K := by
      have hc := he c
      have hq := hqle c
      have hcoef : 2*K-D ≤ K+bs I c := by omega
      have hmul := Nat.mul_le_mul_right (q c) hcoef
      have hsq : bs I c*bs I c+(K+bs I c)*q c=K*K := by
        rw [←hc]
        simp only [Nat.add_mul,Nat.mul_add]
        have hcomm := Nat.mul_comm (bs I c) (q c)
        omega
      unfold sq
      omega
    have hs := sn_le cs _ (fun _=>K*K) (fun c _=>hpoint c)
    rw [sn_add,sn_mul] at hs
    simpa [sn_const,cs,Nat.mul_assoc,D] using hs

def FullCover (N K : Nat) : Prop := ∃ L : List (List (Fin N)), L.length=13 ∧ (∀ B∈L,B.Nodup∧B.length≤K) ∧ ∀ v w,v≠w→∃ B∈L,v∈B∧w∈B

def PublishedCover (h : Nat) := ¬FullCover (n h) (k h)

theorem zero_deficit_cover (K : Nat) (hk : 1≤K) (f : LayerMap N) (hc : covers f) (hr : ∀ c,rank (f c)≤K-1) (m : Fin 13→Fin N) (hQ : sn cs (fun c=>K-size (f c) (m c))=0) : FullCover N K := by
  classical
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hk _
  have hfull (c : Fin 13) : size (f c) (m c)=K := by
    have hh : K-size (f c) (m c) ≤ sn cs (fun c=>K-size (f c) (m c)) := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)
    have := hsize c
    omega
  let L := cs.map (fun c=>bucket (f c) (m c))
  refine ⟨L,by simp [L,cs],?_,?_⟩
  · intro B hB
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨List.filter_sublist.nodup (List.nodup_finRange _),hsize c⟩
  · intro v w hne
    obtain ⟨lab,hv',hw'⟩ := ActiveSignature.pair_sig f hc v w hne
    have h1 := (ActiveSignature.sig_mem f v lab.1 lab.2).mp hv'
    have h2 := (ActiveSignature.sig_mem f w lab.1 lab.2).mp hw'
    have hmain : lab.2=m lab.1 := by
      apply Classical.byContradiction
      intro hn
      have hsize' : 1<size (f lab.1) lab.2 := by simpa [h1.1] using h1.2
      have hother := other_size_cap (f lab.1) (m lab.1) lab.2 hn
      have hcap := hr lab.1
      have hF := hfull lab.1
      omega
    exact ⟨bucket (f lab.1) (m lab.1),List.mem_map.mpr ⟨lab.1,List.mem_finRange _,rfl⟩,by simp [bucket,h1.1.symm.trans hmain],by simp [bucket,h2.1.symm.trans hmain]⟩

theorem actual_reduction (h : Fin 14) (hh : 1≤h.val) (colour : Colouring (n h.val) 13)
    (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin (n h.val)→Fin (n h.val)→Prop), GraphTree R → graphColourEdges colour c R≤k h.val-1) : FullCover (n h.val) (k h.val) := by
  letI : NeZero (n h.val) := ⟨by unfold n; omega⟩
  have hr (c : Fin 13) : rank (components colour c)≤k h.val-1 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh := hcap c R hR
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  let f := actualLayers colour
  have he (c : Fin 13) := SecondJump.exists_max_size (f c)
  let m (c : Fin 13) := Classical.choose (he c)
  have hm (c : Fin 13) := Classical.choose_spec (he c)
  obtain ⟨hdeg,hDle⟩ := main_degree h hh f hc hr m hm (main_deficit_budget h hh f hc hr m hm)
  let D := sn cs (fun c=>k h.val-size (f c) (m c))
  have hk : 1≤k h.val := by unfold k; omega
  by_cases hD:D=0
  · exact zero_deficit_cover (k h.val) hk f hc hr m hD
  · exfalso
    let I:=mainI f m
    have hpos (c : Fin 13) : 1≤size (f c) (m c) := SecondJump.main_positive (f c) (m c) (hm c)
    have hb (c : Fin 13) : bs I c≤4*h.val+2 := by
      change bs I c≤k h.val
      rw [show bs I c = size (f c) (m c) from main_bs f m c]
      exact size_bound (f c) (k h.val) (hr c) hk _
    have hdg (v : Fin (n h.val)) : 4≤deg I v := by
      change 4≤deg (mainI f m) v
      rw [main_deg_eq]
      exact hdeg v
    have heps := eps_budget (k h.val) hk f hr m hpos
    obtain ⟨hT,hB⟩ := main_moments (k h.val) hk f hr m
    change sn (vs (n h.val)) (deg I)+D=13*k h.val at hT
    change D≤2 at hDle
    have hTeq : sn (vs (n h.val)) (deg I)=4*n h.val+2-D := by
      have he : 13*k h.val=4*n h.val+2 := by unfold n k; omega
      rw [he] at hT
      omega
    have hcov := main_cover_rows f hc m
    have hN : n h.val-1=13*h.val+5 := by unfold n; omega
    simp only [hN] at hcov
    exact ThirdCollisionBase.collision_obstruction h hh I D ⟨by omega,hDle⟩ hb hdg (eps f m) hcov heps hTeq hB

theorem conditional_lower (h : Fin 14) (hh : 1≤h.val) (published : PublishedCover h.val)
    (colour : Colouring (n h.val) 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13,∃ R : Fin (n h.val)→Fin (n h.val)→Prop,GraphTree R ∧ k h.val≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  apply published
  apply actual_reduction h hh colour hs
  intro c R hR
  apply Classical.byContradiction
  intro hbad
  exact hn ⟨c,R,hR,by omega⟩

theorem conditional_exact (h : Fin 14) (hh : 1≤h.val) (published : PublishedCover h.val) : SmallExact.Exact (n h.val) (k h.val) := by
  have hf : TreeUpperRestriction.F (n h.val)=k h.val := by
    exact (show ∀ h : Fin 14, TreeUpperRestriction.F (n h.val)=k h.val from by decide) h
  constructor
  · exact conditional_lower h hh published
  · rw [←hf]
    exact TreeUpperRestriction.upper_all (n h.val) (by unfold n; omega)

#print axioms main_cover_rows
#print axioms eps_budget
#print axioms main_moments
#print axioms actual_reduction
#print axioms conditional_exact
end ThirdJump
