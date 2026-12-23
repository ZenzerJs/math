import PaschGenericDegreeTree
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
def pre : List Mask := paschPartialSeed [193] ++ [3073,4616]
def onlyCaps : WTree → Bool
 | .shortage _ => false
 | .cap .. => true
 | .split _ p n => onlyCaps p && onlyCaps n

theorem check_join {D old ban : List Mask} {target : Nat} {x : Mask} {p n : WTree}
    (fresh : old.contains x = false)
    (hp : check D target p (x::old) ban = true)
    (hn : check D target n old (x::ban) = true) :
    check D target (.split x p n) old ban = true := by
  simp only [check, fresh, hp, hn, Bool.not_false, Bool.and_self]

theorem sound_caps {m u w v target : Nat} {H D E : List Mask}
    (h : BBPhysical m u w v H D E) (hv : target ≤ v) (tree : WTree) (oc : onlyCaps tree = true)
    {old ban : List Mask} (hn : old.Nodup) (hs : old ⊆ H)
    (hb : ∀ t ∈ ban, t ∉ H) (ok : check D target tree old ban = true) : False := by
  induction tree generalizing old ban with
  | shortage i => cases oc
  | cap k W =>
    obtain ⟨⟨en,cl⟩,below⟩ := (show (_ ∧ _) ∧ _ from by simpa only [check,Bool.and_eq_true_iff,decide_eq_true_eq] using ok)
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left k hv) (physical_weighted_avoid_cap h hn hs hb en cl))) below
  | split x p n ihP ihN =>
    obtain ⟨ocp,ocn⟩ := Bool.and_eq_true_iff.mp oc
    obtain ⟨⟨fresh,yp⟩,yn⟩ := (show (_ ∧ _) ∧ _ from by simpa only [check,Bool.and_eq_true_iff] using ok)
    by_cases xin : x ∈ H
    · exact ihP ocp (List.nodup_cons.mpr ⟨by simpa using fresh,hn⟩)
        (List.cons_subset.mpr ⟨xin,hs⟩) hb yp
    · exact ihN ocn hn hs (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht <;> first | exact xin | exact hb _ ht) yn

#print axioms sound_caps
end ShanDenseSemantics.Pasch4616Cap15
