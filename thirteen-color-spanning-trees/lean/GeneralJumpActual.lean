import GeneralJumpBudget
namespace GeneralJumpScalar
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

theorem component_contradiction (h N K : Nat) [NeZero N]
    (hh : 5≤h) (hk : 4*h≤K) (hcase : 8≤h ∨ 4*h+3≤K)
    (hN : h+2+3*(K-1)≤N-1) (hku : K-1-(N-1-3*(K-1))≤3*h-1)
    (hcost : 13*((2*K)*(K-1))<N*((N-1)+5*(K-1)))
    (hslack : 4*(4*((K-1)*(K-2))+9*cap K)≤4*((N-1)*(N-2))+4*slack h)
    (hinc : 13*K<4*N)
    (f : LayerMap N) (hc : covers f) (hr : ∀ c,rank (f c)≤K-1) : False := by
  classical
  have he (c : Fin 13) := SecondJump.exists_max_size (f c)
  let m (c : Fin 13) := Classical.choose (he c)
  have hm (c : Fin 13) := Classical.choose_spec (he c)
  have hQ := main_budget h N K hh hk hcase hN hku hcost hslack f hc hr m hm
  have hi := all_main_degree h N K hh hk hN f hc hr m hm hQ
  omega

theorem first_cost (h : Nat) (hh : 1≤h) :
    13*((2*(4*h))*(4*h-1))<(13*h+1)*((13*h+1-1)+5*(4*h-1)) := by
  let t := h-1
  have he : h=t+1 := by unfold t; omega
  rw [he,show 4*(t+1)-1=4*t+3 by omega,show 13*(t+1)+1-1=13*t+13 by omega]
  grind

theorem fourth_cost (h : Nat) :
    13*((2*(4*h+3))*(4*h+3-1))<(13*h+10)*((13*h+10-1)+5*(4*h+3-1)) := by
  rw [show 4*h+3-1=4*h+2 by omega,show 13*h+10-1=13*h+9 by omega]
  grind

theorem first_slack (h : Nat) (hh : 1≤h) :
    4*(4*((4*h-1)*(4*h-2))+9*cap (4*h))≤
       4*((13*h+1-1)*(13*h+1-2))+4*slack h := by
  have hp := cap_upper (4*h)
  have hpoly : 9*(3*(4*h)*(4*h))=27*(4*h)*(4*h) := by grind
  have h9 := Nat.mul_le_mul_left 9 hp
  rw [hpoly] at h9
  have he : 4*(4*((4*h-1)*(4*h-2))+9*cap (4*h))≤16*((4*h-1)*(4*h-2))+27*(4*h)*(4*h) := by omega
  apply Nat.le_trans he
  let t := h-1
  have heh : h=t+1 := by unfold t; omega
  rw [heh,show 4*(t+1)-1=4*t+3 by omega,show 4*(t+1)-2=4*t+2 by omega,
      show 13*(t+1)+1-1=13*t+13 by omega,show 13*(t+1)+1-2=13*t+12 by omega]
  unfold slack
  grind

theorem fourth_slack (h : Nat) :
    4*(4*((4*h+3-1)*(4*h+3-2))+9*cap (4*h+3))≤
      4*((13*h+10-1)*(13*h+10-2))+4*slack h := by
  have hp := cap_upper (4*h+3)
  have hpoly : 9*(3*(4*h+3)*(4*h+3))=27*(4*h+3)*(4*h+3) := by grind
  have h9 := Nat.mul_le_mul_left 9 hp
  rw [hpoly] at h9
  have he : 4*(4*((4*h+3-1)*(4*h+3-2))+9*cap (4*h+3))≤16*((4*h+3-1)*(4*h+3-2))+27*(4*h+3)*(4*h+3) := by omega
  apply Nat.le_trans he
  rw [show 4*h+3-1=4*h+2 by omega,show 4*h+3-2=4*h+1 by omega,
      show 13*h+10-1=13*h+9 by omega,show 13*h+10-2=13*h+8 by omega]
  unfold slack
  grind

theorem first_component (h : Nat) (hh : 8≤h) (f : LayerMap (13*h+1))
    (hc : covers f) (hr : ∀ c,rank (f c)≤4*h-1) : False := by
  letI : NeZero (13*h+1) := ⟨by omega⟩
  exact component_contradiction h _ _ (by omega) (by omega) (Or.inl hh)
    (by omega) (by omega) (first_cost h (by omega)) (first_slack h (by omega)) (by omega) f hc hr

theorem fourth_component (h : Nat) (hh : 5≤h) (f : LayerMap (13*h+10))
    (hc : covers f) (hr : ∀ c,rank (f c)≤4*h+3-1) : False := by
  letI : NeZero (13*h+10) := ⟨by omega⟩
  exact component_contradiction h _ _ hh (by omega) (Or.inr (by omega))
    (by omega) (by omega) (fourth_cost h) (fourth_slack h) (by omega) f hc hr

theorem actual_lower_from_component {N K : Nat} [NeZero N]
    (hcontra : ∀ f : LayerMap N,covers f→(∀ c,rank (f c)≤K-1)→False)
    (colour : Colouring N 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13,∃ R : Fin N→Fin N→Prop,GraphTree R ∧ K≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  have hr (c : Fin 13) : rank (components colour c)≤K-1 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh : graphColourEdges colour c R≤K-1 := by
      apply Classical.byContradiction; intro h; exact hn ⟨c,R,hR,by omega⟩
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  exact hcontra (actualLayers colour) hc hr

theorem F_first (h : Nat) : TreeUpperRestriction.F (13*h+1)=4*h := by
  have hd : (13*h+1)/13=h := by omega
  have hm : (13*h+1)%13=1 := by omega
  simp [TreeUpperRestriction.F,hd,hm]
theorem F_fourth (h : Nat) : TreeUpperRestriction.F (13*h+10)=4*h+3 := by
  have hd : (13*h+10)/13=h := by omega
  have hm : (13*h+10)%13=10 := by omega
  simp [TreeUpperRestriction.F,hd,hm]

theorem first_exact (h : Nat) (hh : 1≤h) : SmallExact.Exact (13*h+1) (4*h) := by
  by_cases hl : 8≤h
  · letI : NeZero (13*h+1) := ⟨by omega⟩
    refine ⟨actual_lower_from_component (first_component h hl),?_⟩
    rw [←F_first h]
    exact TreeUpperRestriction.upper_all _ (by omega)
  · have htest := (show ∀ x : Fin 8,1≤x.val→UniversalExact.crossingTest (13*x.val+1) (4*x.val) from by unfold UniversalExact.crossingTest; decide) ⟨h,by omega⟩ hh
    exact UniversalExact.universal_exact _ _ (by omega) htest (F_first h)

theorem fourth_exact (h : Nat) : SmallExact.Exact (13*h+10) (4*h+3) := by
  by_cases hl : 5≤h
  · letI : NeZero (13*h+10) := ⟨by omega⟩
    refine ⟨actual_lower_from_component (fourth_component h hl),?_⟩
    rw [←F_fourth h]
    exact TreeUpperRestriction.upper_all _ (by omega)
  · have htest := (show ∀ x : Fin 5,UniversalExact.crossingTest (13*x.val+10) (4*x.val+3) from by unfold UniversalExact.crossingTest; decide) ⟨h,by omega⟩
    exact UniversalExact.universal_exact _ _ (by omega) htest (F_fourth h)

#print axioms first_component
#print axioms fourth_component
#print axioms first_exact
#print axioms fourth_exact
end GeneralJumpScalar
