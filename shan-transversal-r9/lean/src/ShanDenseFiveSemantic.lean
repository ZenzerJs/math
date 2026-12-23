import ShanDensePrefixOrbitPruned
import DenseFiveActualCombined

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch

/-- The common input proven by physical normalization, before choosing an
    arithmetic backend. This does not contain a search-result Boolean. -/
structure MinusRowFit (s m u w : Nat) (H : List Mask) (Z : List (Bool × Mask)) : Prop where
  size_eq : H.length = m
  fit : Fits (slots s u) Z
  perm : (seed s u ++ Z.map Prod.snd).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  no_four : ¬HasFour H
  remainder : RemainderBound s H
  min_deg : MinDegree H
  pure_A : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed s u
  pure_F : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed s u
  nF : pCount Z true (fun _ => true) = w
  nA : pCount Z false (fun _ => true) = m-s-u-w

def MinusRowRealizable (s m u w : Nat) : Prop :=
  ∃ H Z, MinusRowFit s m u w H Z

theorem MinusRowFit.turbo_true {s m u w H Z} (h : MinusRowFit s m u w H Z) :
    turboRow s m u w = true := by
  have coh := coherent_of_semantics h.triples h.linear h.no_four h.remainder
  have hSeedSub : seed s u ⊆ H := fun t ht =>
    h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have hN := h.perm.symm.nodup h.nodup
  have hSeedN := (List.nodup_append.mp hN).1
  have hSeed := seedOK_of_coherent coh hSeedSub hSeedN
  obtain ⟨L,hPart,hFit⟩ := fits_splitF h.fit
  have hM (t : Mask) (ht : t ∈ seed s u ++ Z.map Prod.snd) : t ∈ H := h.perm.mem_iff.mp ht
  have hD : ShanDenseSearch.minDegree (seed s u ++ Z.map Prod.snd) = true := by
    rw [ShanDenseSearch.minDegree_perm h.perm]
    exact (search_minDegree_iff H).mpr h.min_deg
  have hr := turboRun_of_fits coh hFit hM hN hD
  rw [h.nF] at hPart hr
  rw [h.nA] at hr
  exact Bool.and_eq_true_iff.mpr ⟨hSeed,List.any_eq_true.mpr ⟨L,hPart,hr⟩⟩

theorem MinusRowFit.prefix_true {s m u w H Z reps} (h : MinusRowFit s m u w H Z)
    (cover : PrefixOrbitCover s u w reps) :
    prefixOrbitEval s m u w reps = true :=
  prefixOrbitEval_of_fits cover h.fit h.perm h.nodup h.triples h.linear h.no_four
    h.remainder h.min_deg h.pure_A h.pure_F h.nF h.nA

theorem MinusRowFit.prefix_true_no_four {s m u w H Z reps} (h : MinusRowFit s m u w H Z)
    (cover : PrefixOrbitCoverNoFour s u w reps) :
    prefixOrbitEval s m u w reps = true :=
  prefixOrbitEval_of_fits_no_four cover h.fit h.perm h.nodup h.triples h.linear h.no_four
    h.remainder h.min_deg h.pure_A h.pure_F h.nF h.nA

theorem semantic_of_turbo_false {s m u w : Nat} (h : turboRow s m u w = false) :
    ¬MinusRowRealizable s m u w := by
  rintro ⟨H,Z,hfit⟩
  have ht := hfit.turbo_true
  rw [h] at ht
  contradiction

theorem semantic_of_prefix_false {s m u w : Nat} {reps : List (List Mask)}
    (cover : PrefixOrbitCover s u w reps) (h : prefixOrbitEval s m u w reps = false) :
    ¬MinusRowRealizable s m u w := by
  rintro ⟨H,Z,hfit⟩
  have ht := hfit.prefix_true cover
  rw [h] at ht
  contradiction

theorem semantic_of_prefix_false_no_four {s m u w : Nat} {reps : List (List Mask)}
    (cover : PrefixOrbitCoverNoFour s u w reps) (h : prefixOrbitEval s m u w reps = false) :
    ¬MinusRowRealizable s m u w := by
  rintro ⟨H,Z,hfit⟩
  have ht := hfit.prefix_true_no_four cover
  rw [h] at ht
  contradiction

theorem normalized_minus_realizable {H E : List Mask} {s m u : Nat}
    (hs : s = 5 ∨ s = 6) (hm : H.length = m) (hu₁ : 2 ≤ u) (hu₂ : u ≤ 5)
    (hperm : (seed s u ++ E).Perm H)
    (hn : H.Nodup) (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound s H) (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed s u)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed s u) :
    ∃ w, (u,w) ∈ normalizedProfiles s m ∧ MinusRowRealizable s m u w := by
  have hS₁ : 5 ≤ s := by omega
  have hS₂ : s < 7 := by omega
  let k : Fin 2 := ⟨s-5,by omega⟩
  have hek : 5+k.val=s := by change 5+(s-5)=s; omega
  have hU : u < 6 := by omega
  have hShapes := minus_slot_counts k ⟨u,hU⟩ hu₁
  change (seed (5+k.val) u).length = (5+k.val)+u ∧ (seed (5+k.val) u).Nodup ∧
    sCount (slots (5+k.val) u) true (fun _ => true) = 21-3*(5+k.val) ∧
    sCount (slots (5+k.val) u) false (fun _ => true) = 21-3*u at hShapes
  rw [hek] at hShapes
  obtain ⟨hSL,hSN,hSlotF,hSlotA⟩ := hShapes
  have hBaseN := hperm.symm.nodup hn
  obtain ⟨_,heN,hsE⟩ := List.nodup_append.mp hBaseN
  have hsubE : E ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_right _ he)
  have hsubSeed : seed s u ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_left _ he)
  have hsep : ∀ t ∈ E, t ∉ seed s u := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hFit,hPermZ,hcnt⟩ := mixedFits heN hsubE hsubSeed hsep htr hl hPureA hPureF
  let w := E.countP (fun t => hasTwoOn FLabels t == true)
  let v := E.countP (fun t => hasTwoOn FLabels t == false)
  have hFW := fits_count hFit true (fun _ => true)
  have hAV := fits_count hFit false (fun _ => true)
  change pCount Z true (fun _ => true) ≤ sCount (slots s u) true (fun _ => true) at hFW
  change pCount Z false (fun _ => true) ≤ sCount (slots s u) false (fun _ => true) at hAV
  rw [hcnt true,hSlotF] at hFW
  rw [hcnt false,hSlotA] at hAV
  change w ≤ 21-3*s at hFW
  change v ≤ 21-3*u at hAV
  have hSum := bool_count_partition E (hasTwoOn FLabels)
  change w+v=E.length at hSum
  have hLen := hperm.length_eq
  rw [List.length_append,hSL,hm] at hLen
  have hw10 : w < 10 := by omega
  have huw : m+2*u ≤ 21+s+w := by omega
  have hv : v = m-s-u-w := by omega
  refine ⟨w,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hU,List.mem_map.mpr ⟨w,
      List.mem_filter.mpr ⟨List.mem_range.mpr hw10,decide_eq_true ⟨hu₁,hFW,huw⟩⟩,rfl⟩⟩
  · refine ⟨H,Z,?_⟩
    exact ⟨hm,hFit,(hPermZ.append_left (seed s u)).trans hperm,hn,htr,hl,hno,hcap,hdeg,
      hPureA,hPureF,hcnt true,(hcnt false).trans hv⟩

theorem literal_minus_realizable {H : List Mask} {s m : Nat} (hs : s = 5 ∨ s = 6)
    (hm : H.length=m) (hA : (7 : Mask) ∈ H) (hB : (56 : Mask) ∈ H)
    (hBase : (residue H 7 56).Perm (base s)) (hn : H.Nodup) (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hno : ¬HasFour H) (hcap : RemainderBound s H) (hDeg : MinDegree H) :
    ∃ u w, (u,w) ∈ normalizedProfiles s m ∧ MinusRowRealizable s m u w := by
  let EA := H.filter (fun t => isPureA t && t != 7 && t != 56)
  have hEAinfo (t : Mask) : t ∈ EA ↔ t ∈ H ∧
      (∀ i : Label, bit t i → i.val ∈ ALabels) ∧ t ≠ 7 ∧ t ≠ 56 := by
    simp [EA,Bool.and_eq_true,isPureA_iff,and_assoc]
  have hEA_N : EA.Nodup := hn.filter _
  have hEA_sub : EA ⊆ pureALinks := by
    intro t ht
    obtain ⟨htH,htA,ht7,ht56⟩ := (hEAinfo t).mp ht
    exact pureA_extra_classification (htr t htH) htA ht7 ht56
      (hl t htH 7 hA ht7) (hl t htH 56 hB ht56)
  have hEA_bound : ∀ t ∈ EA, t < 2^14 := fun t ht => (htr t ((hEAinfo t).mp ht).1).1
  have hEA_lin : Linear EA := fun x hx y hy hxne =>
    hl x ((hEAinfo x).mp hx).1 y ((hEAinfo y).mp hy).1 hxne
  have hEA_len := pureA_normalize_length hEA_N hEA_sub hEA_bound hEA_lin
  obtain ⟨l,r,hEA_p⟩ := pureA_normalize hEA_N hEA_sub hEA_bound hEA_lin
  let f := aPerm l r
  have hf : Function.Injective f := aPerm_injective l r
  have hf' : Function.Surjective f := aPerm_surjective l r
  let HH := H.map (renameMask f)
  let u := EA.length+2
  have hu₁ : 2 ≤ u := by omega
  have hu₂ : u ≤ 5 := by omega
  have huEq : u-2=EA.length := by unfold u; omega
  have hseedform : seed s u = [7,56] ++ ([73,82,100].take EA.length) ++ base s := by
    simp [seed,ShanDenseSearch.aSeed,huEq]
  have hs' : s < 7 := by omega
  have hAff : 5+ (s-5)=s := by omega
  have hFP := anchor_base_high_fixed l r ⟨s-5,by omega⟩
  change (anchorBase (5+(s-5))).map (renameMask f) = anchorBase (5+(s-5)) ∧
    (base (5+(s-5))).map (renameMask f) = base (5+(s-5)) ∧
    renameMask f 7 = 7 ∧ renameMask f 56 = 56 at hFP
  rw [hAff] at hFP
  obtain ⟨hbaseImg,hfBase,hf7,hf56⟩ := hFP
  have hOrigBase : anchorBase s ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      exact ht.elim (fun ht => ht.symm ▸ hA) (fun ht => ht.symm ▸ hB)
    · exact (mem_residue.mp (hBase.mem_iff.mpr ht)).1
  have hbase_in_seed : anchorBase s ⊆ seed s u := by
    intro t ht
    rw [hseedform]
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  have hmiddle_in_seed : [73,82,100].take EA.length ⊆ seed s u := by
    intro t ht
    rw [hseedform]
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  have hhBase : anchorBase s ⊆ HH := by
    intro t ht
    rw [← hbaseImg] at ht
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨p,hOrigBase hp,he⟩
  have hhMid : [73,82,100].take EA.length ⊆ HH := by
    intro t ht
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (hEA_p.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨p,((hEAinfo p).mp hp).1,he⟩
  have hseedSub : seed s u ⊆ HH := by
    intro t ht
    rw [hseedform,List.mem_append,List.mem_append] at ht
    rcases ht with (h | h) | h
    · exact hhBase (List.mem_append_left _ h)
    · exact hhMid h
    · exact hhBase (List.mem_append_right _ h)
  have hPureA : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed s u := by
    intro t ht hPure
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hAp : ∀ x : Label, bit p x → x.val ∈ ALabels := by
      intro x hx
      have hh := ALabels_mem.mp (hPure (f x) ((bit_rename_at hf).mpr hx))
      exact ALabels_mem.mpr ((aPerm_preserves_A l r x).mp hh)
    by_cases he : p = 7 ∨ p = 56
    · have hpBase : p ∈ anchorBase s := by
        apply List.mem_append_left
        exact List.mem_cons.mpr (he.elim Or.inl (fun h => .inr (List.mem_singleton.mpr h)))
      apply hbase_in_seed
      rw [← hbaseImg]
      exact List.mem_map.mpr ⟨p,hpBase,rfl⟩
    · have hpEA := (hEAinfo p).mpr ⟨hp,hAp,fun h => he (.inl h),fun h => he (.inr h)⟩
      exact hmiddle_in_seed (hEA_p.mem_iff.mp (List.mem_map.mpr ⟨p,hpEA,rfl⟩))
  have hCap := rename_remainderBound hf (fun t ht => (htr t ht).1) hcap
  have hHHRem := rename_residue_exact hf (H:=H) (a:=7) (b:=56) (by decide) (by decide)
  rw [hf7,hf56] at hHHRem
  change residue HH 7 56 = _ at hHHRem
  have hHHBase : (residue HH 7 56).Perm (base s) := by
    rw [hHHRem,← hfBase]
    exact hBase.map (renameMask f)
  have hPureF : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed s u := by
    intro t ht hF
    have d₁ : disjoint 7 t := (disjoint_labels_iff (by decide)).mpr (fun i hi =>
      ALabels_sep i (ALabels_mem.mpr (anchor_bits_low i (.inl hi.1))) (hF i hi.2))
    have d₂ : disjoint 56 t := (disjoint_labels_iff (by decide)).mpr (fun i hi =>
      ALabels_sep i (ALabels_mem.mpr (anchor_bits_low i (.inr hi.1))) (hF i hi.2))
    exact hbase_in_seed (List.mem_append_right _ (hHHBase.mem_iff.mp (mem_residue.mpr ⟨ht,d₁,d₂⟩)))
  have hSeedN : (seed s u).Nodup := by
    have hD := minus_slot_counts (⟨s-5,by omega⟩ : Fin 2) ⟨u,by omega⟩ hu₁
    have hh : (seed (5+(s-5)) u).Nodup := hD.2.1
    rw [hAff] at hh
    exact hh
  have hHHN := rename_nodup hf (fun t ht => (htr t ht).1) hn
  let E := HH.filter (fun t => !(seed s u).contains t)
  have hEinfo (t : Mask) : t ∈ E ↔ t ∈ HH ∧ t ∉ seed s u := by simp [E]
  have hEH : (seed s u ++ E).Perm HH := by
    apply (List.perm_ext_iff_of_nodup _ hHHN).mpr
    · intro t
      constructor
      · intro ht
        rcases List.mem_append.mp ht with h | h
        · exact hseedSub h
        · exact ((hEinfo t).mp h).1
      · intro ht
        by_cases hs : t ∈ seed s u
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ ((hEinfo t).mpr ⟨ht,hs⟩)
    · apply List.nodup_append.mpr
      refine ⟨hSeedN,hHHN.filter _,?_⟩
      intro x hx y hy h
      subst y
      exact ((hEinfo x).mp hy).2 hx
  have hHHtr : ∀ t ∈ HH, triple t := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (htr p hp)
  have hHHm : HH.length = m := by simpa [HH] using hm
  obtain ⟨w,hw,hr⟩ := normalized_minus_realizable hs hHHm hu₁ hu₂ hEH hHHN hHHtr
    (rename_linear hf hl) (rename_noFour hf (fun t ht => (htr t ht).1) hno)
    hCap (rename_minDegree hf hf' hDeg) hPureA hPureF
  exact ⟨u,w,hw,hr⟩


theorem actual_minus_realizable {H : List Mask} {a b : Mask} {s m : Nat}
    (hs : s = 5 ∨ s = 6) (hm : H.length = m) (hLen : (residue H a b).length = s)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hcap : RemainderBound s H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    ∃ u w, (u,w) ∈ normalizedProfiles s m ∧ MinusRowRealizable s m u w := by
  classical
  have hsz : (residue H a b).length = 5 ∨ (residue H a b).length = 6 := hLen ▸ hs
  obtain ⟨f,hfi,hfs,hA,hB,hR⟩ := actual_five_six_fano_minus htr hl hN hno ha hb hab hsz
  let g := fun j => Classical.choose (hfs j)
  have hfg (j : Label) : f (g j) = j := Classical.choose_spec (hfs j)
  have hgf (i : Label) : g (f i) = i := hfi (hfg (f i))
  have hgi : Function.Injective g := fun i j he => (hfg i).symm.trans ((congrArg f he).trans (hfg j))
  have hgs : Function.Surjective g := fun i => ⟨f i,hgf i⟩
  let HH := H.map (renameMask g)
  have hA' : renameMask g a = 7 := by rw [← hA,rename_left_inverse hfi hgi hgf (by decide)]
  have hB' : renameMask g b = 56 := by rw [← hB,rename_left_inverse hfi hgi hgf (by decide)]
  have hHH7 : (7 : Mask) ∈ HH := List.mem_map.mpr ⟨a,ha,hA'⟩
  have hHH56 : (56 : Mask) ∈ HH := List.mem_map.mpr ⟨b,hb,hB'⟩
  have hR' := rename_residue_exact hgi (H:=H) (a:=a) (b:=b) (htr a ha).1 (htr b hb).1
  rw [hA',hB'] at hR'
  change residue HH 7 56 = _ at hR'
  rw [hLen] at hR
  change (residue H a b).Perm ((base s).map (renameMask f)) at hR
  have hP := hR.map (renameMask g)
  rw [← hR',List.map_map] at hP
  have hBound (t : Mask) (ht : t ∈ base s) : t < 2^14 := by
    have hj : 5+(s-5)=s := by omega
    have hfix := base_bounded ⟨s-5,by omega⟩
    change (base (5+(s-5))).all (fun t => decide (t < 2^14)) = true at hfix
    rw [hj] at hfix
    exact of_decide_eq_true (List.all_eq_true.mp hfix t ht)
  have heq : (base s).map (renameMask g ∘ renameMask f) = base s := by
    calc
      _ = (base s).map id := List.map_congr_left (fun t ht =>
        rename_left_inverse hfi hgi hgf (hBound t ht))
      _ = _ := List.map_id _
  rw [heq] at hP
  have hHHtr (t : Mask) (ht : t ∈ HH) : triple t := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hgi (htr v hv)
  have hHHm : HH.length=m := by simpa [HH] using hm
  exact literal_minus_realizable hs hHHm hHH7 hHH56 hP (rename_nodup hgi (fun t ht => (htr t ht).1) hN)
    hHHtr (rename_linear hgi hl) (rename_noFour hgi (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hgi (fun t ht => (htr t ht).1) hcap) (rename_minDegree hgi hgs hdeg)


/-- Rows may be eliminated by any semantic argument at the typed fit level. -/
def SemanticFiveRowsChecked : Prop :=
  ∀ t ∈ fiveRowsToCheck, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2

/-- A convenience interface for mixing the two proven certificate backends. -/
def FiveRowEvidence (t : Nat × Nat × Nat) : Prop :=
  turboRow 5 t.1 t.2.1 t.2.2 = false ∨
    ∃ reps, PrefixOrbitCoverNoFour 5 t.2.1 t.2.2 reps ∧
      prefixOrbitEval 5 t.1 t.2.1 t.2.2 reps = false

theorem semantic_of_five_row_evidence {t} (h : FiveRowEvidence t) :
    ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2 := by
  rcases h with ht | ⟨reps,hC,hO⟩
  · exact semantic_of_turbo_false ht
  · exact semantic_of_prefix_false_no_four hC hO

theorem semantic_five_rows_of_mixed
    (check : ∀ t ∈ fiveRowsToCheck, FiveRowEvidence t) : SemanticFiveRowsChecked :=
  fun t ht => semantic_of_five_row_evidence (check t ht)

theorem no_five_if_semantic_rows {H : List Mask} {a b : Mask} (rows : SemanticFiveRowsChecked)
    (hm : H.length = 24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hcap : RemainderBound 5 H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) : (residue H a b).length ≠ 5 := by
  intro he
  obtain ⟨u,w,hmw,hr⟩ := actual_minus_realizable (Or.inl rfl) rfl he htr hl hN hno hcap hdeg ha hb hab
  have hm24 : H.length ∈ ([24,25] : List Nat) := by simpa using hm
  have hx : (H.length,u,w) ∈ fiveRowsToCheck := by
    rw [← exact_five_rows]
    exact List.mem_flatMap.mpr ⟨H.length,hm24,List.mem_map.mpr ⟨(u,w),hmw,rfl⟩⟩
  exact rows (H.length,u,w) hx hr

theorem residue_length_le_four_of_semantic_five_rows {H : List Mask} {a b : Mask}
    (rows : SemanticFiveRowsChecked) (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬ HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 := by
  have hcap : RemainderBound 5 H := by
    intro c hc d hd hcd
    exact residue_length_le_five hm htr hl hN hno hdeg hc hd hcd
  have hlt := Nat.lt_of_le_of_ne (hcap a ha b hb hab)
    (no_five_if_semantic_rows rows hm htr hl hN hno hcap hdeg ha hb hab)
  omega

#print axioms semantic_of_turbo_false
#print axioms semantic_of_prefix_false
#print axioms semantic_of_prefix_false_no_four
#print axioms actual_minus_realizable
#print axioms semantic_five_rows_of_mixed
#print axioms no_five_if_semantic_rows
#print axioms residue_length_le_four_of_semantic_five_rows
end ShanDenseSemantics.FanoMinus
