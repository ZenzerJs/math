import ThirdJumpGeneralBudget
import ThirdCollisionGeneral
namespace ThirdJumpGeneral
open ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree ActiveSignature ThirdCollisionBase
theorem actual_reduction_all (h : Nat) (hh : 14≤h) (colour : Colouring (n h) 13)
    (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin (n h)→Fin (n h)→Prop), GraphTree R → graphColourEdges colour c R≤k h-1) : FullCover (n h) (k h) := by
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
  obtain ⟨hdeg,hDle⟩ := ThirdJumpGeneral.main_degree h hh f hc hr m hm (ThirdJumpGeneral.main_deficit_budget h hh f hc hr m hm)
  let D := sn cs (fun c=>k h-size (f c) (m c))
  have hk : 1≤k h := by unfold k; omega
  by_cases hD:D=0
  · exact zero_deficit_cover (k h) hk f hc hr m hD
  · exfalso
    let I:=mainI f m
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


theorem F_third (h : Nat) : TreeUpperRestriction.F (n h)=k h := by
  unfold n k
  have hd : (13*h+6)/13=h := by omega
  have hm : (13*h+6)%13=6 := by omega
  simp [TreeUpperRestriction.F,hd,hm]

theorem third_exact_all (h : Nat) (hh : 1≤h) (published : PublishedCover h) : SmallExact.Exact (n h) (k h) := by
  by_cases hl : 14≤h
  · constructor
    · intro colour hs
      classical
      apply Classical.byContradiction
      intro hn
      apply published
      apply actual_reduction_all h hl colour hs
      intro c R hR
      apply Classical.byContradiction
      intro hbad
      exact hn ⟨c,R,hR,by omega⟩
    · rw [←F_third h]
      exact TreeUpperRestriction.upper_all _ (by unfold n; omega)
  · exact ThirdJump.conditional_exact ⟨h,by omega⟩ hh published
#print axioms actual_reduction_all
#print axioms third_exact_all
end ThirdJumpGeneral
