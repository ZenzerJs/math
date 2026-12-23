import PaschV17Patterns
import PaschV16QuotaCore

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open ShanDenseSearch

private theorem quota_len {L ts} (h : SidePick L ts) : ts.length ≤ L.length := by
  induction h <;> simp_all <;> omega

theorem quota_sound {H : List Mask} (hc : Coherent 4 H)
    {L ts} (h : SidePick L ts) (old : List Mask)
    (hm : ∀ e ∈ old ++ ts, e ∈ H) (hn : (old ++ ts).Nodup)
    (after : List Mask → Bool)
    (hA : ∀ endOld, endOld.Perm (old ++ ts) → after endOld = true) :
    quotaSearch after L ts.length old = true := by
  induction h generalizing old with
  | nil =>
    have ha := hA old (by simp)
    simp [quotaSearch,ha]
  | @skip o L ts ht ih =>
    have hl := quota_len ht
    have hh : ¬ ts.length > L.length + 1 := by omega
    simp [quotaSearch, hh, ih old hm hn hA]
  | @take o L t ts ht htail ih =>
    have hl := quota_len htail
    have ha := extension_admissible_of_full hc hm hn
      (show t ∈ t :: ts from List.mem_cons_self)
    have p := rotate_head old t ts
    have hm' : ∀ e ∈ (t :: old) ++ ts, e ∈ H := fun e he => hm e (p.mem_iff.mpr he)
    have hn' : ((t :: old) ++ ts).Nodup := p.nodup hn
    have hA' : ∀ os, os.Perm ((t :: old) ++ ts) → after os = true :=
      fun os hos => hA os (hos.trans p.symm)
    have hb := ih (t::old) hm' hn' hA'
    have hchoose : o.any (fun q => admissible 4 old q && quotaSearch after L ts.length (q :: old)) = true :=
      List.any_eq_true.mpr ⟨t,ht,by simp [ha,hb]⟩
    simp [quotaSearch,hl,hchoose]

theorem quota_twice_sound {H : List Mask} (hc : Coherent 4 H)
    {R C rs cs} (hr : SidePick R rs) (hC : SidePick C cs) (old : List Mask)
    (hm : ∀ e ∈ (old ++ rs) ++ cs, e ∈ H)
    (hn : ((old ++ rs) ++ cs).Nodup) :
    quotaSearch (quotaSearch (fun _ => true) C cs.length) R rs.length old = true := by
  let hsub : (old ++ rs).Sublist ((old ++ rs) ++ cs) := List.sublist_append_left _ _
  apply quota_sound hc hr old (fun e he => hm e (hsub.subset he)) (hn.sublist hsub)
  intro endOld hEnd
  have hP := hEnd.append_right cs
  exact quota_sound hc hC endOld (fun e he => hm e (hP.mem_iff.mp he))
    (hP.symm.nodup hn) _ (fun _ _ => rfl)

#print axioms quota_sound
#print axioms quota_twice_sound
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
