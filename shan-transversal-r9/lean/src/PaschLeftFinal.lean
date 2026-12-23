import PaschLeftCert
import PaschConditionalRelabel

namespace OML.PaschLeftTransport
open ShanDenseSemantics ShanDenseSearch
open ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns

theorem norm_eq {x : List Nat} (hx : sortOK x = true) : norm x = normSlot x := by
  have ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hx
  have p := (List.isPerm_iff.mp hp).trans (List.mergeSort_perm x (fun a b : Nat => decide (a ≤ b))).symm
  have hsorted : (normSlot x).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp; omega) x
    simpa [normSlot] using h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (of_decide_eq_true hs) hsorted p

theorem covered_sound {p d} (hc : covered p d = true) :
    ((d.map (List.map (renameMask (role p)))).map normSlot).Perm (d.map normSlot) := by
  let m := d.map (List.map (renameMask (role p)))
  change (m++d).all sortOK && (m.map norm).isPerm (d.map norm) = true at hc
  obtain ⟨hok, hp⟩ := Bool.and_eq_true_iff.mp hc
  have l : m.map norm = m.map normSlot :=
    List.map_congr_left fun o ho => norm_eq (List.all_eq_true.mp hok o (List.mem_append_left _ ho))
  have r : d.map norm = d.map normSlot :=
    List.map_congr_left fun o ho => norm_eq (List.all_eq_true.mp hok o (List.mem_append_right _ ho))
  exact l ▸ r ▸ (List.isPerm_iff.mp hp)

theorem leftEq : left = LeftS0.map Prod.snd := by decide +kernel
theorem rightEq : right = RightS0.map Prod.snd := by decide +kernel
theorem crossEq : cross = crossSlots := by decide +kernel
theorem seedEq : seed = paschPartialSeed [] := by decide +kernel
theorem slots4_eq : chooseSlots 4 left = keptIndices.map fourSlots := by decide +kernel

theorem role_of_row {w : W} (hh : imageOK w = true)
    (ha : actionOK w.2.2.1 w.2.2.2 = true) :
    ∃ f r, r ∈ checkedLeftReps ∧ RolesAct f w.1 r := by
  simp only [imageOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hh
  obtain ⟨hi,hr⟩ := hh
  simp only [actionOK, Bool.and_eq_true_iff] at ha
  obtain ⟨⟨⟨hpair, hseed⟩, hright⟩, hcross⟩ := ha
  refine ⟨role w.2.2.1, reps[w.2.1], List.getElem_mem hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    have h1 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hpair i (List.mem_finRange _))).1
    have h2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hpair j (List.mem_finRange _))).1
    exact (beq_iff_eq.mp h1).symm.trans ((congrArg (role w.2.2.2) he).trans (beq_iff_eq.mp h2))
  · rw [← seedEq]
    exact List.isPerm_iff.mp hseed
  · simpa [List.getElem?_eq_getElem hi] using List.isPerm_iff.mp hr
  · rw [← rightEq]
    exact covered_sound hright
  · rw [← crossEq]
    exact covered_sound hcross

theorem enumLeft_sound {H : List Nat} (hc : Coherent 4 H) {D ts}
    (hf : Fill D ts) (old : List Nat) (hm : ∀ e ∈ old ++ ts, e ∈ H)
    (hn : (old ++ ts).Nodup) : ts ∈ enumLeft D old := by
  induction hf generalizing old with
  | nil => simp [enumLeft]
  | @cons o D t ts ht _ ih =>
    have p := rotate_head old t ts
    have ha := extension_admissible_of_full hc hm hn (show t ∈ t::ts from List.mem_cons_self)
    have hh := ih (t::old) (fun e he => hm e (p.mem_iff.mpr he)) (p.nodup hn)
    exact List.mem_flatMap.mpr ⟨t,ht,by simp only [ha,↓reduceIte]; exact List.mem_map.mpr ⟨_,hh,rfl⟩⟩
theorem registryOK : allPairs.all (fun a => actionOK a.1 a.2) = true := by
  simp only [allPairs, List.all_append, action0, action1, action2, action3, action4, action5, action6, action7, action8, action9, action10, action11, action12, action13, action14, action15, action16, action17, action18, action19, action20, action21, action22, action23, action24, action25, action26, action27, action28, action29, action30, action31, action32, action33, action34, action35, action36, action37, action38, action39, action40, action41, action42, action43, action44, action45, action46, action47, action48, action49, action50, action51, action52, action53, action54, action55, action56, action57, action58, action59, action60, action61, action62, action63, action64, action65, action66, action67, action68, action69, action70, action71, Bool.and_self]

private theorem cert_sound_at {I : List Nat} {xs : List Nat} {ws : List W}
    (hc : enumLeft (fourSlots I) seed = ws.map Prod.fst)
    (hi : ws.all imageOK = true)
    (hl : ws.all (fun w => allPairs.contains (w.2.2.1,w.2.2.2)) = true)
    (hx : xs ∈ enumLeft (fourSlots I) seed) :
    ∃ f r, r ∈ checkedLeftReps ∧ RolesAct f xs r := by
  rw [hc] at hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hl w hw)
  exact role_of_row (List.all_eq_true.mp hi w hw) (List.all_eq_true.mp registryOK _ hmem)

theorem cert_sound {I xs : List Nat} (hI : I ∈ keptIndices)
    (hx : xs ∈ enumLeft (fourSlots I) seed) :
    ∃ f r, r ∈ checkedLeftReps ∧ RolesAct f xs r := by
  simp only [keptIndices, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_sound_at complete0 image0 linked0 hx
  · exact cert_sound_at complete1 image1 linked1 hx
  · exact cert_sound_at complete2 image2 linked2 hx
  · exact cert_sound_at complete3 image3 linked3 hx
  · exact cert_sound_at complete4 image4 linked4 hx
  · exact cert_sound_at complete5 image5 linked5 hx
  · exact cert_sound_at complete6 image6 linked6 hx
  · exact cert_sound_at complete7 image7 linked7 hx
  · exact cert_sound_at complete8 image8 linked8 hx
  · exact cert_sound_at complete9 image9 linked9 hx
  · exact cert_sound_at complete10 image10 linked10 hx
  · exact cert_sound_at complete11 image11 linked11 hx
  · exact cert_sound_at complete12 image12 linked12 hx
  · exact cert_sound_at complete13 image13 linked13 hx
  · exact cert_sound_at complete14 image14 linked14 hx

theorem roles_coverage_verified {H : List Nat} (hc : Coherent 4 H) {xs : List Nat}
    (hs : SidePick (LeftS0.map Prod.snd) xs) (hn : xs.length = 4)
    (hd : (paschPartialSeed [] ++ xs).Nodup)
    (hm : ∀ t ∈ paschPartialSeed [] ++ xs, t ∈ H) :
    ∃ f r, r ∈ checkedLeftReps ∧ RolesAct f xs r := by
  rw [← leftEq] at hs
  obtain ⟨D,hD,hf⟩ := sidePick_coverage hs
  rw [hn,slots4_eq] at hD
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hD
  rw [← seedEq] at hm hd
  exact cert_sound hI (enumLeft_sound hc hf seed hm hd)

theorem bb_u2_v17_excluded {m w : Nat} {H D E : List Nat}
    (h : BBPhysical m 2 w 17 H D E) : False := by
  apply physical_v17_of_roles_coverage h
  intro xs hs hn hd hm
  exact roles_coverage_verified (coherent_of_semantics h.triples h.linear h.noFour h.residue) hs hn hd hm

#print axioms bb_u2_v17_excluded
end OML.PaschLeftTransport
