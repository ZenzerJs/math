import ThirdZeroIncidence
import ThirdD0Final
import ThirdD0Pair
namespace ThirdJumpGeneral
open ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree ActiveSignature ThirdCollisionBase
theorem actual_contra_all (h : Nat) (hh : 1≤h) (colour : Colouring (n h) 13)
    (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin (n h)→Fin (n h)→Prop), GraphTree R → graphColourEdges colour c R≤k h-1) : False := by
  letI : NeZero (n h) := ⟨by unfold n; omega⟩
  have hr (c : Fin 13) : rank (components colour c)≤k h-1 := by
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
  have hadv : (∀v:Fin (n h),4≤mainDeg f m v) ∧ sn cs (fun c=>k h-size (f c) (m c))≤2 := by
    by_cases hl:14≤h
    · exact ThirdJumpGeneral.main_degree h hl f hc hr m hm (ThirdJumpGeneral.main_deficit_budget h hl f hc hr m hm)
    · let hF : Fin 14 := ⟨h,by omega⟩
      exact ThirdJump.main_degree hF hh f hc hr m hm (ThirdJump.main_deficit_budget hF hh f hc hr m hm)
  obtain ⟨hdeg,hDle⟩:=hadv
  let D := sn cs (fun c=>k h-size (f c) (m c))
  have hk : 1≤k h := by unfold k; omega
  by_cases hD:D=0
  · let I:=mainI f m
    obtain ⟨hb,hcov⟩ := zero_deficit_incidence hk f hc hr m hD
    have hdg (v : Fin (n h)) : 4≤deg I v := by
      change 4≤deg (mainI f m) v
      rw [main_deg_eq]
      exact hdeg v
    obtain ⟨hT,_⟩ := main_moments (k h) hk f hr m
    change sn (vs (n h)) (deg I)+D=13*k h at hT
    have ht : sn (vs (n h)) (deg I)=4*n h+2 := by
      have he : 13*k h=4*n h+2 := by unfold n k; omega
      omega
    exact ThirdD0Final.final_obstruction h hh I hb hdg hcov ht (ThirdD0Pair.pair_rigid_all h hh I hb hdg hcov ht)
  · let I:=mainI f m
    have hpos (c : Fin 13) : 1≤size (f c) (m c) := SecondJump.main_positive (f c) (m c) (hm c)
    have hb (c : Fin 13) : bs I c≤4*h+2 := by
      change bs I c≤k h
      rw [show bs I c = size (f c) (m c) from main_bs f m c]
      exact size_bound (f c) (k h) (hr c) hk _
    have hdg (v : Fin (n h)) : 4≤deg I v := by
      change 4≤deg (mainI f m) v
      rw [main_deg_eq]
      exact hdeg v
    have heps := eps_budget (k h) hk f hr m hpos
    obtain ⟨hT,hB⟩ := main_moments (k h) hk f hr m
    change sn (vs (n h)) (deg I)+D=13*k h at hT
    change D≤2 at hDle
    have hTeq : sn (vs (n h)) (deg I)=4*n h+2-D := by
      have he : 13*k h=4*n h+2 := by unfold n k; omega
      rw [he] at hT
      omega
    have hcov := main_cover_rows f hc m
    have hN : n h-1=13*h+5 := by unfold n; omega
    simp only [hN] at hcov
    exact ThirdCollisionBase.collision_obstruction_all h (by omega) I D ⟨by omega,hDle⟩ hb hdg (eps f m) hcov heps hTeq hB



theorem third_exact_unconditional (h : Nat) (hh : 1≤h) : SmallExact.Exact (n h) (k h) := by
  constructor
  · intro colour hs
    classical
    apply Classical.byContradiction
    intro hn
    apply actual_contra_all h hh colour hs
    intro c R hR
    apply Classical.byContradiction
    intro hbad
    exact hn ⟨c,R,hR,by omega⟩
  · rw [←F_third h]
    exact TreeUpperRestriction.upper_all _ (by unfold n; omega)
#print axioms actual_contra_all
#print axioms third_exact_unconditional
end ThirdJumpGeneral
