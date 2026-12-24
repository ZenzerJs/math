import GeneralJumpActual
import SecondJumpGeneral
namespace AllOrderAssembly
open SmallExact TreeUpperRestriction GeneralForest.Tree

theorem lift_exact (m n k : Nat) (hm : 0<m) (hn : 3≤n) (hmn : m≤n)
    (hk : 0<k) (hF : F n=k) (he : Exact m k) : Exact n k := by
  constructor
  · intro colour hsy
    apply Classical.byContradiction
    intro hneg
    have hu : Upper n (k-1) := by
      refine ⟨colour,hsy,?_⟩
      intro c R hR
      apply Classical.byContradiction
      intro hbad
      exact hneg ⟨c,R,hR,by omega⟩
    obtain ⟨co,hs,hcap⟩ := upper_monotone hm hmn (Nat.le_refl _) hu
    obtain ⟨c,R,hR,hk'⟩ := he.1 co hs
    have hh := hcap c R hR
    omega
  · rw [←hF]
    exact upper_all n hn

theorem preceding_jump (n : Nat) (hn : 14≤n) :
    ∃ (h : Nat) (b : Fin 4) (s : Nat), 1≤h ∧ s=([1,3,6,10] : List Nat).get b ∧
      13*h+s≤n ∧ F n=4*h+b.val := by
  let h := n/13
  let r := n%13
  have hhr : n=13*h+r := by dsimp [h,r]; omega
  have hlt : r<13 := by dsimp [r]; omega
  have hh : 1≤h := by omega
  by_cases hz : r=0
  · refine ⟨h-1,3,10,by omega,rfl,by omega,?_⟩
    unfold F
    change 4*h+(if 1≤r then 1 else 0)+(if 3≤r then 1 else 0)+(if 6≤r then 1 else 0)+(if 10≤r then 1 else 0)-1=_
    simp [hz]
    omega
  · by_cases h1 : r<3
    · refine ⟨h,0,1,hh,rfl,by omega,?_⟩
      unfold F
      change 4*h+(if 1≤r then 1 else 0)+(if 3≤r then 1 else 0)+(if 6≤r then 1 else 0)+(if 10≤r then 1 else 0)-1=_
      simp [show 1≤r by omega,show ¬3≤r by omega,show ¬6≤r by omega,show ¬10≤r by omega]
    · by_cases h2 : r<6
      · refine ⟨h,1,3,hh,rfl,by omega,?_⟩
        unfold F
        change 4*h+(if 1≤r then 1 else 0)+(if 3≤r then 1 else 0)+(if 6≤r then 1 else 0)+(if 10≤r then 1 else 0)-1=_
        simp [show 1≤r by omega,show 3≤r by omega,show ¬6≤r by omega,show ¬10≤r by omega]
      · by_cases h3 : r<10
        · refine ⟨h,2,6,hh,rfl,by omega,?_⟩
          unfold F
          change 4*h+(if 1≤r then 1 else 0)+(if 3≤r then 1 else 0)+(if 6≤r then 1 else 0)+(if 10≤r then 1 else 0)-1=_
          simp [show 1≤r by omega,show 3≤r by omega,show 6≤r by omega,show ¬10≤r by omega]
        · refine ⟨h,3,10,hh,rfl,by omega,?_⟩
          unfold F
          change 4*h+(if 1≤r then 1 else 0)+(if 3≤r then 1 else 0)+(if 6≤r then 1 else 0)+(if 10≤r then 1 else 0)-1=_
          simp [show 1≤r by omega,show 3≤r by omega,show 6≤r by omega,show 10≤r by omega] <;> rfl

theorem exact_from_third (n : Nat) (hn : 3≤n)
    (published : ∀ h : Nat,2≤h→SecondJump.PublishedCover h)
    (third : ∀ h : Nat, 1≤h → Exact (13*h+6) (4*h+2)) :
    Exact n (F n) := by
  by_cases hsmall : n<14
  · have hm := (show ∀ m : Fin 14, 3≤m.val→m.val∈SmallExact.supported from by decide) ⟨n,hsmall⟩ hn
    exact SmallExact.exact_supported n hm
  · have hn14 : 14≤n := by omega
    obtain ⟨h,b,s,hh,hs,hm,hF⟩ := preceding_jump n hn14
    have hb : b=0∨b=1∨b=2∨b=3 := by omega
    have he : Exact (13*h+s) (4*h+b.val) := by
      rcases hb with rfl|rfl|rfl|rfl
      · change s=1 at hs
        subst s
        exact GeneralJumpScalar.first_exact h hh
      · change s=3 at hs
        subst s
        by_cases h1 : h=1
        · subst h
          exact FullBlocks.exact16
        · exact GeneralJumpScalar.second_exact_all h (by omega) (published h (by omega))
      · change s=6 at hs
        subst s
        exact third h hh
      · change s=10 at hs
        subst s
        exact GeneralJumpScalar.fourth_exact h
    exact hF ▸ lift_exact (13*h+s) n (4*h+b.val) (by omega) hn hm (by omega) hF he

#print axioms lift_exact
#print axioms preceding_jump
#print axioms exact_from_third
end AllOrderAssembly
