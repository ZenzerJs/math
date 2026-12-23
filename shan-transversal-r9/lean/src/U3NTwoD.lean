import U3NTransport
namespace ShanDenseSemantics.PaschU3Norm

def roleN (p : Nat) (i : Label) : Label := ⟨((p >>> (4*i.val)) % 16) % 14, Nat.mod_lt _ (by decide)⟩
def act (d e p q : Nat) : Bool :=
  (List.finRange 14).all (fun i =>
    roleN q (roleN p i) == i && roleN p (roleN q i) == i &&
    (decide ((roleN p i).val ∈ paschA) == decide (i.val ∈ paschA)) &&
    (decide ((roleN p i).val ∈ paschF) == decide (i.val ∈ paschF))) &&
  ((paschPartialSeed [d]).map (renameMask (roleN p))).isPerm (paschPartialSeed [e]) &&
  paschPureADomain.contains e

theorem act_sound {d e p q : Nat} (ok : act d e p q = true) {m w v : Nat} {H E : List Mask}
    (h : BBPhysical m 3 w v H [d] E) :
    BBPhysical m 3 w v (H.map (renameMask (roleN p))) [e] (E.map (renameMask (roleN p))) := by
  simp only [act,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨hall,sp⟩,he⟩ := ok
  have hprop (i : Label) := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at hprop
  have inj : Function.Injective (roleN p) := fun {i j} hij =>
    (hprop i).1.1.1.symm.trans ((congrArg (roleN q) hij).trans (hprop j).1.1.1)
  have sur : Function.Surjective (roleN p) := fun i => ⟨roleN q i,(hprop i).1.1.2⟩
  apply physical_relabel h inj sur _ _ (List.isPerm_iff.mp sp) (List.contains_iff_mem.mp he)
  · intro i
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp (hprop i).1.2
  · intro i
    simpa only [sideF,decide_eq_true_eq] using Bool.eq_iff_iff.mp (hprop i).2

def dMaps : List (Nat × Nat × Nat × Nat) := [(73,73,62129658859368976,62129658859368976),(74,73,62129658859368961,62129658859368961),(76,73,62129658859368481,62129658859368706),(81,73,62129658859307536,62129658859307536),(82,73,62129658859307521,62129658859307521),(84,73,62129658859307041,62129658859307266),(97,73,62129658857341456,62129658858263056),(98,73,62129658857341441,62129658858263041),(100,73,62129658857340961,62129658858262786),(137,73,62129658607710736,62129658607710736),(138,73,62129658607710721,62129658607710721),(140,73,62129658607710241,62129658607710466),(145,73,62129658607649296,62129658607649296),(146,73,62129658607649281,62129658607649281),(148,73,62129658607648801,62129658607649026),(161,73,62129658605683216,62129658606604816),(162,73,62129658605683201,62129658606604801),(164,73,62129658605682721,62129658606604546),(193,193,62129658859368976,62129658859368976),(194,193,62129658859368961,62129658859368961),(196,193,62129658859368481,62129658859368706),(200,193,62129658856015171,62129658856015171),(208,193,62129658855953731,62129658856015156),(224,193,62129658853987651,62129658856014901)]
private theorem dcov : paschPureADomain.all (fun d=>dMaps.any (fun x => x.1 == d && ([73,193] : List Nat).contains x.2.1 && act d x.2.1 x.2.2.1 x.2.2.2)) = true := by decide +kernel

theorem physical_twoD {m w v : Nat} {H D E : List Mask} (h : BBPhysical m 3 w v H D E) :
    ∃ d' ∈ ([73,193] : List Nat), ∃ K E', BBPhysical m 3 w v K [d'] E' := by
  have he := h.pureCount
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (show D.length = 1 by omega)
  have hd : d ∈ paschPureADomain := h.dSub.subset (by simp)
  obtain ⟨x,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp dcov d hd)
  exact ⟨x.2.1,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2,_,_,act_sound (Bool.and_eq_true_iff.mp ok).2 h⟩
#print axioms physical_twoD
end ShanDenseSemantics.PaschU3Norm

