import Four4444ExactHoleDeficit
import B51ThreeActualModel
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49
local notation "SL" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "QR" => b51Priv% ShanLoFaroSevenChecker.quadruple_of_length_four
local notation "OUT" => b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer

def fiveProfiles : List (List Nat) :=
  [[5,5,3,3],[5,4,4,3],[4,4,4,4],[5,5,4,3],[5,4,4,4]]

theorem arith_profiles :
    ∀ a b c d : Fin 6, 3≤a.val → 3≤b.val → 3≤c.val → 3≤d.val →
    16≤a.val+b.val+c.val+d.val → a.val+b.val+c.val+d.val<18 →
    ∃ r∈fiveProfiles,[a.val,b.val,c.val,d.val].Perm r := by decide +kernel

theorem anchor_profiles {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hl : 16≤((H.star a).map (twoHits (clear H Q))).sum)
    (hu : ((H.star a).map (twoHits (clear H Q))).sum<18)
    (hmin : ∀ e∈H.star a,3≤twoHits (clear H Q) e) :
    let K := clear H Q
    ∃ e f g j, [e,f,g,j].Perm (H.star a) ∧
      [twoHits K e,twoHits K f,twoHits K g,twoHits K j]∈fiveProfiles := by
  let K := clear H Q
  have hlen := (SL H a).trans (hQ.1 a ha).2
  obtain ⟨e,f,g,j,hL⟩ := QR (H.star a) hlen
  obtain ⟨hk,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hd (l : List Nat) (h : l∈H.star a) : twoHits K l<6 := by
    have hh := (physicalHole_label_count hH hk (clear_edges_sublist H Q).subset (OUT ha h)).trans h10
    change (physicalHoleList K l).length+2*twoHits K l=10 at hh
    omega
  have he : e∈H.star a := by simp [hL]
  have hf : f∈H.star a := by simp [hL]
  have hg : g∈H.star a := by simp [hL]
  have hj : j∈H.star a := by simp [hL]
  let v (l : List Nat) (h : l∈H.star a) : Fin 6 := ⟨twoHits K l,hd l h⟩
  have hb : 16≤twoHits K e+twoHits K f+twoHits K g+twoHits K j ∧
      twoHits K e+twoHits K f+twoHits K g+twoHits K j<18 := by
    simpa [K,hL,Nat.add_assoc] using And.intro hl hu
  obtain ⟨r,hr,hp⟩ := arith_profiles (v _ he) (v _ hf) (v _ hg) (v _ hj)
    (hmin e he) (hmin f hf) (hmin g hg) (hmin j hj) hb.1 hb.2
  have hS : ((H.star a).map (twoHits K)).Perm r := by rw [hL]; exact hp
  obtain ⟨R,hR,hCode⟩ := permute_labels_for_word _ _ _ hS
  obtain ⟨e',f',g',j',hR'⟩ := QR R (hR.length_eq.trans hlen)
  rw [hR'] at hCode hR
  refine ⟨e',f',g',j',hR,?_⟩
  change ([e',f',g',j'].map (twoHits K))∈fiveProfiles
  rwa [hCode]

#print axioms anchor_profiles
end ShanRankNineArithmetic.B51Geometry.Four4444
