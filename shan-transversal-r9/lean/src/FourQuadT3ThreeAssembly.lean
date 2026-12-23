import Four4444JoinC7L19
import FourTripleStarInput
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
/-- Composition of physical 4444 with the explicitly named earlier profile checks. -/
theorem t3_three_dispatch
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) 
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3)
    (chooseStar : ∃ a∈Q, (∀ e∈H.star a,threeHits (clear H Q) e=0) ∧
      16≤((H.star a).map (twoHits (clear H Q))).sum ∧ (∀ e∈H.star a,3≤twoHits (clear H Q) e))
    (noEighteen : ∀ a∈Q,18≤((H.star a).map (twoHits (clear H Q))).sum → False)
    (no5533 : ∀ a∈Q, (∀ e∈H.star a,threeHits (clear H Q) e=0) → ((H.star a).map (twoHits (clear H Q))).Perm [5,5,3,3] → False)
    (no5443 : ∀ a∈Q, (∀ e∈H.star a,threeHits (clear H Q) e=0) → ((H.star a).map (twoHits (clear H Q))).Perm [5,4,4,3] → False)
    (no5543 : ∀ a∈Q, (∀ e∈H.star a,threeHits (clear H Q) e=0) → ((H.star a).map (twoHits (clear H Q))).Perm [5,5,4,3] → False)
    (no5444 : ∀ a∈Q, (∀ e∈H.star a,threeHits (clear H Q) e=0) → ((H.star a).map (twoHits (clear H Q))).Perm [5,4,4,4] → False)
    : False := by
  obtain ⟨a,ha,hfree,hl,hmin⟩ := chooseStar
  let K := clear H Q
  have hu : ((H.star a).map (twoHits K)).sum<18 := Nat.lt_of_not_ge (fun h=>
    noEighteen a ha h)
  obtain ⟨e,f,g,j,hP,hR⟩ := anchor_profiles hH ht hm hQ hQ4 ha hl hu hmin
  have hp := hP.symm.map (twoHits K)
  change ((H.star a).map (twoHits K)).Perm [twoHits K e,twoHits K f,twoHits K g,twoHits K j] at hp
  change [twoHits K e,twoHits K f,twoHits K g,twoHits K j]∈fiveProfiles at hR
  simp only [fiveProfiles,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with h|h|h|h|h
  · exact no5533 a ha hfree (hp.trans (List.Perm.of_eq h))
  · exact no5443 a ha hfree (hp.trans (List.Perm.of_eq h))
  · have hfour (l : List Nat) (hl : l∈H.star a) : twoHits K l=4 := by
      have hmem : twoHits K l∈((H.star a).map (twoHits K)) := List.mem_map.mpr ⟨l,hl,rfl⟩
      have hh := (hp.trans (List.Perm.of_eq h)).subset hmem
      simpa using hh
    exact Progress.actual_4444_excluded hH ht hm hQ hQ4 ha hfree hfour h3
  · exact no5543 a ha hfree (hp.trans (List.Perm.of_eq h))
  · exact no5444 a ha hfree (hp.trans (List.Perm.of_eq h))
#print axioms t3_three_dispatch
end ShanRankNineArithmetic.B51Geometry.Four4444
