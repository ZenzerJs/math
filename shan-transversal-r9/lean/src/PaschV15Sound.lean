import PaschV15NumericCore
import PaschV16Quota
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch
open V16

theorem liveCount_sound {L : List (List Mask)} {xs old : List Mask}
    (h : SidePick L xs) (ha : ∀ x ∈ xs, admissible 4 old x = true) :
    xs.length ≤ liveCount L old := by
  induction h with
  | nil => simp [liveCount]
  | @skip o L ts h ih =>
    have h0 := ih ha
    rw [liveCount, List.filter_cons]
    cases hh : o.any (admissible 4 old) <;> simp [hh, liveCount] at * <;> omega
  | @take o L t ts ht htail ih =>
    have h0 := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have h1 : o.any (admissible 4 old) = true :=
      List.any_eq_true.mpr ⟨t,ht,ha t List.mem_cons_self⟩
    rw [liveCount,List.filter_cons]
    simpa [h1,liveCount] using Nat.succ_le_succ h0

theorem coherentLiveCount_sound {H : List Mask} (hc : Coherent 4 H)
    {L : List (List Mask)} {xs old : List Mask} (h : SidePick L xs)
    (hm : ∀ e ∈ old ++ xs, e ∈ H) (hn : (old ++ xs).Nodup) :
    xs.length ≤ liveCount L old :=
  liveCount_sound h (fun _ hx => extension_admissible_of_full hc hm hn hx)

theorem v15Possible_sound {H old fs rs cs : List Mask} {rights : List (List Mask)}
    (hc : Coherent 4 H)
    (hF : SidePick numericFSlots fs) (hFl : fs.length = 3)
    (hR : SidePick rights rs) (hRl : rs.length = 4)
    (hC : SidePick OpenMathLab.PaschV17RepAudit.cross cs) (hCl : cs.length = 7)
    (hm : ∀ t ∈ old ++ fs ++ rs ++ cs, t ∈ H)
    (hn : (old ++ fs ++ rs ++ cs).Nodup) : v15Possible rights old = true := by
  unfold v15Possible
  rw [← hFl, ← hRl]
  have sub₁ : (old ++ fs).Sublist (old ++ fs ++ rs ++ cs) := by
    simpa only [List.append_assoc] using List.sublist_append_left (old ++ fs) (rs ++ cs)
  apply quota_sound hc hF old (fun e h => hm e (sub₁.subset h)) (hn.sublist sub₁)
  intro afterF pF
  have pF' := (pF.append_right rs).append_right cs
  have md : ∀ t ∈ afterF ++ rs ++ cs, t ∈ H := fun t ht => hm t (pF'.mem_iff.mp ht)
  have nd := pF'.symm.nodup hn
  have sub₂ : (afterF ++ rs).Sublist (afterF ++ rs ++ cs) := List.sublist_append_left _ _
  apply quota_sound hc hR afterF (fun e h => md e (sub₂.subset h)) (nd.sublist sub₂)
  intro afterR pR
  have pR' := pR.append_right cs
  have hLive := coherentLiveCount_sound hc hC (fun t ht => md t (pR'.mem_iff.mp ht))
    (pR'.symm.nodup nd)
  exact decide_eq_true (hCl ▸ hLive)

#print axioms v15Possible_sound
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
