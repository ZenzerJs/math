import Loose5443AtRow
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
def RowPhysical (code : List Nat) : Prop :=
  ∀ {H : Hypergraph}, H.Valid → H.Tau 9 → H.m=26 →
    ∀ {Q : List Nat}, QuadPacking H Q → Q.length=4 → ∀ {a : Nat}, a∈Q →
    ∀ {e f g j : List Nat}, e∈H.star a → twoHits (clear H Q) e=5 → f∈H.star a → g∈H.star a → j∈H.star a →
    ([e,j,f,g] : List (List Nat)).Nodup →
    ∀ {U : List (List Nat)}, U.Perm (clear H Q).edges →
    ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose →
    looseAuditHoleCodes (clear H Q) U j f g=code → False
theorem physical_loose_5443_of_all_rows (rows : ∀ code ∈ reps, RowPhysical code)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) : False := by
  let K := clear H Q
  obtain ⟨P,F,G,_,hFG,hV,hmV,hrow,_⟩ := actual_canonical_links
    hH ht hm hQ hQ4 ha hf hg hj (List.nodup_cons.mp hN).2 h4f h4g h3j hFree hU hMaskU
  let V := reordered U P
  have hF : F∈H.star a := by rcases hFG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hG : G∈H.star a := by rcases hFG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hN4 : ([e,j,F,G] : List (List Nat)).Nodup := by
    rcases hFG with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hN
    · simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, false_or, not_or,
        List.nodup_nil, and_true, and_comm, and_left_comm, and_assoc, ne_comm] using hN
  exact rows _ hrow hH ht hm hQ hQ4 ha he h5e hF hG hj hN4 hV hmV rfl

#print axioms physical_loose_5443_of_all_rows
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
