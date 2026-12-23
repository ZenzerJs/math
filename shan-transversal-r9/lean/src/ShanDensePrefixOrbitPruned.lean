import ShanDensePrefixOrbitBridge

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch

/-- Only concrete compatible prefixes with no four-matching need a representative. -/
def PrefixOrbitCoverNoFour (s u w : Nat) (reps : List (List Mask)) : Prop :=
  ∀ {W : List Mask}, W ∈ prefixGrow (prefixSlotsFor s u) w [] →
    hasFourB (seed s u ++ W) = false →
    ∃ B ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((seed s u).map (renameMask f)).Perm (seed s u) ∧
      (W.map (renameMask f)).Perm B ∧ (∀ p : Label, (f p).val < 7 ↔ p.val < 7)

theorem PrefixOrbitCover.no_four {s u w reps} (h : PrefixOrbitCover s u w reps) :
    PrefixOrbitCoverNoFour s u w reps := fun hW _ => h hW

theorem prefixOrbitEval_of_fits_no_four {H : List Mask} {Z : List (Bool × Mask)} {s m u w : Nat} {reps : List (List Mask)}
    (hOrbit : PrefixOrbitCoverNoFour s u w reps)
    (hFit : Fits (slotFamily (seed s u) ALabels FLabels) Z)
    (hP : (seed s u ++ Z.map Prod.snd).Perm H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hno : ¬HasFour H) (hcap : RemainderBound s H)
    (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed s u)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed s u)
    (hF : pCount Z true (fun _ => true)=w) (hA : pCount Z false (fun _ => true)=m-s-u-w) :
    prefixOrbitEval s m u w reps = true := by
  let FZ := Z.filter Prod.fst
  let AZ := Z.filter (fun a => !a.1)
  let W := FZ.map Prod.snd
  let X := AZ.map Prod.snd
  have hZX : (W++X).Perm (Z.map Prod.snd) := by
    simpa only [W,X,FZ,AZ,List.map_append] using (List.filter_append_perm Prod.fst Z).map Prod.snd
  have hFull : ((seed s u ++ W)++X).Perm H := by
    simpa only [List.append_assoc] using (hZX.append_left (seed s u)).trans hP
  have hFullN := hFull.symm.nodup hn
  obtain ⟨hSWN,_,_⟩ := List.nodup_append.mp hFullN
  have hWN : W.Nodup := (List.nodup_append.mp hSWN).2.1
  have hWF : W ⊆ H := fun t ht => hFull.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _ ht))
  have hFitF : Fits (prefixSlotsFor s u) FZ := fits_filter_kind hFit id
  have hWL : FZ.length=w := by
    simp only [FZ,← List.countP_eq_length_filter]
    simpa [pCount] using hF
  have hXL : X.length=m-s-u-w := by
    simp only [X,AZ,List.length_map,← List.countP_eq_length_filter]
    have hh : Z.countP (fun z => !z.1) = pCount Z false (fun _ => true) := by
      apply List.countP_congr
      intro x _
      cases x.1 <;> simp
    exact hh.trans hA
  have coh := coherent_of_semantics htr hl hno hcap
  have hPrefix := prefixGrow_covered coh hFitF [] hWF hWN
  change W ∈ prefixGrow (prefixSlotsFor s u) FZ.length [] at hPrefix
  rw [hWL] at hPrefix
  have hWsub : seed s u ++ W ⊆ H := fun t ht => hFull.mem_iff.mp (List.mem_append_left _ ht)
  have hWno : hasFourB (seed s u ++ W) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    exact hno (hasFour_mono hWsub ((hasFourB_eq_true _).mp ht))
  obtain ⟨B,hB,g,hgi,hgs,hSeedMap,hWMap,hSide⟩ := hOrbit hPrefix hWno
  let HH := H.map (renameMask g)
  let X' := X.map (renameMask g)
  let old := seed s u ++ B
  have hRename := hFull.map (renameMask g)
  simp only [List.map_append] at hRename
  change (((seed s u).map (renameMask g) ++ W.map (renameMask g)) ++ X').Perm HH at hRename
  have hOld : (old ++ X').Perm HH :=
    (((hSeedMap.append hWMap).append_right X').symm).trans hRename
  have hHHN : HH.Nodup := rename_nodup hgi (fun t ht => (htr t ht).1) hn
  have hOldN := hOld.symm.nodup hHHN
  obtain ⟨_,hXn,hSep⟩ := List.nodup_append.mp hOldN
  have hOldSub : old ⊆ HH := fun t ht => hOld.mem_iff.mp (List.mem_append_left _ ht)
  have hXSub : X' ⊆ HH := fun t ht => hOld.mem_iff.mp (List.mem_append_right _ ht)
  have hHHTr (t : Mask) (ht : t ∈ HH) : triple t := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hgi (htr v hv)
  have hHHLin : Linear HH := rename_linear hgi hl
  have hOldPureA : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ old := by
    intro t ht h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have hPr (x : Label) (hx : bit v x) : x.val ∈ ALabels :=
      ALabels_mem.mpr ((hSide x).mp (ALabels_mem.mp (h (g x) ((bit_rename_at hgi).mpr hx))))
    have hV := hPureA v hv hPr
    exact List.mem_append_left _ (hSeedMap.mem_iff.mp (List.mem_map.mpr ⟨v,hV,rfl⟩))
  have hOldPureF : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ old := by
    intro t ht h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have hPr (x : Label) (hx : bit v x) : x.val ∈ FLabels := by
      have h' := (FLabels_mem.mp (h (g x) ((bit_rename_at hgi).mpr hx))).1
      have hG := (hSide x).mpr
      exact FLabels_mem.mpr ⟨by omega,x.isLt⟩
    have hV := hPureF v hv hPr
    exact List.mem_append_left _ (hSeedMap.mem_iff.mp (List.mem_map.mpr ⟨v,hV,rfl⟩))
  obtain ⟨T,hTFit,hTperm,hTct⟩ := mixedFits hXn hXSub hOldSub
    (fun t ht hx => hSep t hx t ht rfl) hHHTr hHHLin hOldPureA hOldPureF
  have hNoF (t : Mask) (ht : t ∈ X') : hasTwoOn FLabels t = false := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hrZ,hrF⟩ := List.mem_filter.mp hr
    have hrFalse : r.1 = false := Bool.eq_false_iff.mpr (Bool.not_eq.mp hrF)
    have htag := hFit.tag_property (P:=fun k t => k = hasTwoOn FLabels t)
      (slot_tag_hasTwoOn ALabels_sep) r hrZ
    rw [rename_hasTwoOnF hgi hgs hSide,← htag]
    simpa using hrFalse
  have hZero : X'.countP (fun t => hasTwoOn FLabels t == true)=0 := by
    have hCt : X'.countP (fun t => hasTwoOn FLabels t == true) = X'.countP (fun _ => false) := by
      apply List.countP_congr
      intro t ht
      simp [hNoF t ht]
    rw [hCt]
    simp
  have hTF : pCount T true (fun _ => true)=0 := (hTct true).trans hZero
  have hTA : pCount T false (fun _ => true)=m-s-u-w := by
    rw [hTct false]
    have hSum := bool_count_partition X' (hasTwoOn FLabels)
    have hX' : X'.length=X.length := List.length_map _
    omega
  have hTFilt : T.filter (fun p => !p.1) = T := by
    apply List.filter_eq_self.mpr
    intro x hx
    apply Bool.not_eq.mpr
    intro hx'
    have hY : x ∈ T.filter (fun y => y.1 == true && (fun _ : Mask => true) y.2) :=
      List.mem_filter.mpr ⟨hx,by simp [hx']⟩
    have hLen := List.length_pos_of_mem hY
    rw [← List.countP_eq_length_filter] at hLen
    change 0 < pCount T true (fun _ => true) at hLen
    omega
  have hTFit' := fits_filter_kind hTFit (!·)
  rw [hTFilt] at hTFit'
  have hTP := (hTperm.append_left old).trans hOld
  have hTM (t : Mask) (ht : t ∈ old ++ T.map Prod.snd) : t ∈ HH := hTP.mem_iff.mp ht
  have hTN := hTP.symm.nodup hHHN
  have hHHDeg := rename_minDegree hgi hgs hdeg
  have hNo := rename_noFour hgi (fun t ht => (htr t ht).1) hno
  have hCap := rename_remainderBound hgi (fun t ht => (htr t ht).1) hcap
  have hTD : minDegree (old ++ T.map Prod.snd)=true := by
    rw [minDegree_perm hTP]
    exact (search_minDegree_iff HH).mpr hHHDeg
  have hCo := coherent_of_semantics hHHTr hHHLin hNo hCap
  have hEval := turboRun_of_fits hCo hTFit' hTM hTN hTD
  rw [hTF,hTA] at hEval
  exact List.any_eq_true.mpr ⟨B,hB,hEval⟩

#print axioms prefixOrbitEval_of_fits_no_four
end ShanDenseSemantics.FanoMinus
