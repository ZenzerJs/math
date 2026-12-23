import PaschV17Grouped

namespace ShanDenseSemantics.Pasch25U2W0Audit.Outside
open ShanDenseSearch
open Next

def fSlots : List (List Mask) :=
  [[8449,8450,8452,8456,8464,8480],
   [4609,4610,4612,4616,4624,4640],
   [3073,3074,3076,3080,3088,3104]]

def flipSlot (a : Slot) : Slot := (!a.1, a.2)
def flipEdge (a : Bool × Mask) : Bool × Mask := (!a.1, a.2)

private theorem flip_fits {L Z} (h : Fits L Z) :
    Fits (L.map flipSlot) (Z.map flipEdge) := by
  induction h with
  | nil => exact .nil
  | skip a _ ih => exact .skip (flipSlot a) ih
  | @take L Z k o t ht _ ih => exact .take (!k) o t ht ih

def fFiltered := (paschSlots []).map fun (k,o) =>
  (k,o.filter (admissible 4 (paschPartialSeed [])))

theorem activeF_exact :
    activeSlots (fun _ => true) (fFiltered.map flipSlot) = fSlots := by decide +kernel

private theorem countFlip (Z : List (Bool × Mask)) :
    pCount (Z.map flipEdge) false (fun _ => true) = pCount Z true (fun _ => true) := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    cases k <;> simp [pCount,flipEdge] at * <;> exact ih

private theorem picked_sub (g : Mask → Bool) (Z : List (Bool × Mask)) :
    (picked g Z).Sublist (Z.map Prod.snd) := by
  induction Z with
  | nil => exact .refl _
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    cases ht : (k == false && g t) with
    | true => simpa only [picked,List.map_cons,ht,↓reduceIte] using (List.Sublist.cons_cons t ih)
    | false => simpa only [picked,List.map_cons,ht,Bool.false_eq_true,↓reduceIte] using
        (List.Sublist.cons t ih)

private theorem subF (Z : List (Bool × Mask)) :
    (picked (fun _ => true) (Z.map flipEdge)).Sublist (Z.map Prod.snd) := by
  simpa only [List.map_map, flipEdge, Function.comp_def] using
    picked_sub (fun _ => true) (Z.map flipEdge)

theorem bb_u2_Fchoices {m w v : Nat} {H D E : List Mask} (h : BBPhysical m 2 w v H D E) :
    ∃ fs, SidePick fSlots fs ∧ fs.length = w ∧
      (paschPartialSeed [] ++ fs).Nodup ∧ (∀ e ∈ paschPartialSeed [] ++ fs, e ∈ H) := by
  have hd := h.pureCount
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
  have hp : PaschCompletion H [] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,hFit,hpm,hcnt⟩ := hp.fits
  have perm := (hpm.append_left (paschPartialSeed [])).trans h.perm
  have hn := perm.symm.nodup h.nodup
  have hm : ∀ t ∈ paschPartialSeed [] ++ Z.map Prod.snd, t ∈ H := fun _ ht => perm.mem_iff.mp ht
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hf : Fits fFiltered Z := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full hc hm hn (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hs := sidePick_of_fits (flip_fits hf) (fun _ => true)
  rw [activeF_exact] at hs
  have hw := (picked_length (fun _ => true) (Z.map flipEdge)).trans
    ((countFlip Z).trans ((hcnt true).trans h.countF))
  have sub := (subF Z).append_left (paschPartialSeed [])
  exact ⟨_,hs,hw,hn.sublist sub,fun t ht => hm t (sub.subset ht)⟩

private theorem side_le {L ts} (h : SidePick L ts) : ts.length ≤ L.length := by
  induction h <;> simp_all <;> omega

theorem fill_of_all_picked {L ts} (h : SidePick L ts) (hl : ts.length = L.length) : Fill L ts := by
  induction h with
  | nil => exact .nil
  | skip hh _ =>
    have le := side_le hh
    simp only [List.length_cons] at hl
    omega
  | take ht _ ih => exact .cons ht (ih (Nat.succ.inj hl))

theorem bb_u2_Fthree {m v : Nat} {H D E : List Mask} (h : BBPhysical m 2 3 v H D E) :
    ∃ fs, Fill fSlots fs ∧ (paschPartialSeed [] ++ fs).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ fs, e ∈ H) := by
  obtain ⟨fs,hp,hw,hn,hm⟩ := bb_u2_Fchoices h
  exact ⟨fs,fill_of_all_picked hp hw,hn,hm⟩

private theorem pickMem {L xs} (h : SidePick L xs) : ∀ t ∈ xs, t ∈ L.flatten := by
  induction h with
  | nil => simp
  | skip _ ih =>
    intro t ht
    exact List.mem_append_right _ (ih t ht)
  | take hm _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · subst t; exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (ih t h)

private theorem separated : fSlots.flatten.all (fun t =>
    !((paschPartialSeed [] ++ (LeftS0.map Prod.snd).flatten ++
      (RightS0.map Prod.snd).flatten ++ crossSlots.flatten).contains t)) = true := by decide +kernel

theorem nodup_with_fchoices {fs l r c : List Mask}
    (hF : SidePick fSlots fs) (hFn : (paschPartialSeed [] ++ fs).Nodup)
    (hL : SidePick (LeftS0.map Prod.snd) l)
    (hR : SidePick (RightS0.map Prod.snd) r) (hC : SidePick crossSlots c)
    (hA : (paschPartialSeed [] ++ l ++ r ++ c).Nodup) :
    (fs ++ (paschPartialSeed [] ++ l ++ r ++ c)).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp hFn).2.1,hA,?_⟩
  intro a ha b hb he
  subst b
  have hx := List.all_eq_true.mp separated a (pickMem hF a ha)
  have hnot : a ∉ paschPartialSeed [] ++ (LeftS0.map Prod.snd).flatten ++
      (RightS0.map Prod.snd).flatten ++ crossSlots.flatten := by simpa using hx
  apply hnot
  simp only [List.mem_append] at hb ⊢
  rcases hb with ((hs|hl)|hr)|hc
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr (pickMem hL a hl)))
  · exact .inl (.inr (pickMem hR a hr))
  · exact .inr (pickMem hC a hc)

#print axioms nodup_with_fchoices
#print axioms bb_u2_Fchoices
#print axioms bb_u2_Fthree
end ShanDenseSemantics.Pasch25U2W0Audit.Outside
