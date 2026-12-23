import PaschV17Sides
import PaschV17RepAudit

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch
open OpenMathLab.PaschV17RepAudit
open ShanDenseSemantics.Pasch25U2W0Audit

theorem numericCross_eq : cross = crossSlots := by decide +kernel
theorem numericRight_eq : right = RightS0.map Prod.snd := by decide +kernel
theorem numericSeed_eq : seed = paschPartialSeed [] := by decide +kernel

private theorem searchCross_eq (L : List (List Mask)) (old : List Mask) :
    searchCross L old = fillSearch L old := by
  induction L generalizing old with
  | nil => rfl
  | cons o L ih => simp only [searchCross, fillSearch, ih]

private theorem sidePick_length_le {L ts} (hp : SidePick L ts) : ts.length ≤ L.length := by
  induction hp <;> simp_all <;> omega

private theorem searchRight_sound {H : List Mask} (hc : Coherent 4 H)
    {L ts ys} (h : SidePick L ts) (hy : Fill crossSlots ys) (old : List Mask)
    (hm : ∀ e ∈ old ++ ts ++ ys, e ∈ H) (hn : (old ++ ts ++ ys).Nodup) :
    searchRight L ts.length old = true := by
  induction h generalizing old with
  | nil =>
    have ha := fillSearch_sound hc hy old (by simpa using hm) (by simpa using hn)
    simpa [searchRight, searchCross_eq, numericCross_eq] using ha
  | @skip o L ts ht ih =>
    have hl := sidePick_length_le ht
    have hlt : ¬ ts.length > L.length + 1 := by omega
    simp [searchRight, hlt, ih old hm hn]
  | @take o L t ts ht htail ih =>
    have hl := sidePick_length_le htail
    have hm' : ∀ e ∈ old ++ (t :: (ts ++ ys)), e ∈ H := by simpa [List.append_assoc] using hm
    have hn' : (old ++ (t :: (ts ++ ys))).Nodup := by simpa [List.append_assoc] using hn
    have ha := extension_admissible_of_full hc hm' hn'
      (show t ∈ t :: (ts ++ ys) from List.mem_cons_self)
    have p := rotate_head old t (ts ++ ys)
    have hc' : ∀ e ∈ (t :: old) ++ ts ++ ys, e ∈ H := by
      intro e he
      exact hm' e (p.mem_iff.mpr (by simpa [List.append_assoc] using he))
    have hd' : ((t :: old) ++ ts ++ ys).Nodup := by
      simpa [List.append_assoc] using p.nodup hn'
    have hb := ih (t::old) hc' hd'
    have hchoose : o.any (fun q => admissible 4 old q && searchRight L ts.length (q :: old)) = true :=
      List.any_eq_true.mpr ⟨t,ht,by simp [ha,hb]⟩
    simp [searchRight, hl, hchoose]

theorem firstRep_skip01_excluded {H ts ys : List Mask} (hc : Coherent 4 H)
    (h : SidePick ((RightS0.map Prod.snd).drop 2) ts) (ht : ts.length = 4)
    (hy : Fill crossSlots ys)
    (hm : ∀ e ∈ ([321,386,578,4225] ++ paschPartialSeed []) ++ ts ++ ys, e ∈ H)
    (hn : (([321,386,578,4225] ++ paschPartialSeed []) ++ ts ++ ys).Nodup) : False := by
  have hs := searchRight_sound hc h hy _ hm hn
  rw [ht, ← numericRight_eq, ← numericSeed_eq, rejects_first_rep_skip01] at hs
  contradiction

#print axioms firstRep_skip01_excluded
end ShanDenseSemantics.Pasch25U2W0Audit.Next
