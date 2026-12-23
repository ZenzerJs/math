import ShanDensePaschWrapper
namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch

def maxBlock (g : Mask → Bool) : List Slot → List Mask → Nat
  | [], _ => 0
  | (k,o)::L, old =>
    max (maxBlock g L old)
      ((o.map (fun t => if !k && g t && admissible 4 old t then
        1+maxBlock g L (t::old) else 0)).foldr max 0)

private theorem le_fold_max {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h|h
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxBlock_sound {H : List Mask} (hc : Coherent 4 H) (g : Mask → Bool)
    {L Z} (hf : Fits L Z) (old : List Mask)
    (hm : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hn : (old ++ Z.map Prod.snd).Nodup) :
    pCount Z false g ≤ maxBlock g L old := by
  induction hf generalizing old with
  | nil => simp [pCount,maxBlock]
  | skip a hf ih =>
    obtain ⟨k,o⟩ := a
    exact Nat.le_trans (ih old hm hn) (Nat.le_max_left _ _)
  | @take L Z k opts t ht hf ih =>
    have hp := rotate_head old t (Z.map Prod.snd)
    have hN := hp.nodup hn
    have hM : ∀ e ∈ (t::old) ++ Z.map Prod.snd, e ∈ H :=
      fun e he => hm _ (hp.mem_iff.mpr he)
    have sub : (old ++ Z.map Prod.snd).Sublist (old ++ t::Z.map Prod.snd) :=
      (List.Sublist.cons t (List.Sublist.refl _)).append_left old
    have hin : t ∈ (((k,t)::Z).map Prod.snd) := by simp
    have ha := extension_admissible_of_full hc hm hn hin
    by_cases hk : (k == false && g t) = true
    · have hkg : (!k && g t && admissible 4 old t) = true := by
        cases k <;> simp_all
      have hval := ih (t::old) hM hN
      have hmemb : 1 + maxBlock g L (t::old) ∈
          opts.map (fun q => if !k && g q && admissible 4 old q then
            1+maxBlock g L (q::old) else 0) := by
        exact List.mem_map.mpr ⟨t,ht,by simp [hkg]⟩
      have hb := Nat.le_trans (le_fold_max hmemb) (Nat.le_max_right (maxBlock g L old) _)
      simpa only [maxBlock,pCount,List.countP_cons,hk,ite_true, Nat.add_comm 1] using
        (Nat.le_trans (Nat.add_le_add_left hval 1) hb)
    · have hval := ih old (fun e he => hm _ (sub.subset he)) (hn.sublist sub)
      have hh : (k == false && g t) = false := by cases h : (k == false && g t) <;> simp_all
      simpa only [maxBlock,pCount,List.countP_cons, hh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
        (Nat.le_trans hval (Nat.le_max_left _ _))

def inLeft (x : Mask) : Bool := (x &&& 7 != 0) && (x &&& 192 != 0)
def inRight (x : Mask) : Bool := (x &&& 56 != 0) && (x &&& 192 != 0)
def inRest (x : Mask) : Bool := !inLeft x && !inRight x

theorem pCount_three_cover (Z : List (Bool × Mask)) :
    pCount Z false (fun _ => true) ≤ pCount Z false inLeft +
      pCount Z false inRight + pCount Z false inRest := by
  induction Z with
  | nil => simp [pCount]
  | cons a zs ih =>
    obtain ⟨k,t⟩ := a
    cases k <;> cases hL : inLeft t <;> cases hR : inRight t <;>
      simp [pCount,inRest,hL,hR] at * <;> omega
end ShanDenseSemantics.Pasch25U2W0Audit

