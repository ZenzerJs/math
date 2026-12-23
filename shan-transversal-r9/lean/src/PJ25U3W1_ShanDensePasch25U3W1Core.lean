import ShanDensePaschWrapper
import ShanDenseFanoMinusOrbitSemantic
import ShanDenseFanoMinusOrbitWitnessChunks


namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch

def PaschCompletion (H D E : List Mask) : Prop :=
  H.Nodup ∧ (∀ t ∈ H, triple t) ∧ Linear H ∧ ¬HasFour H ∧
  RemainderBound 4 H ∧ MinDegree H ∧ (paschPartialSeed D ++ E).Perm H ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschA) → t ∈ paschPartialSeed D) ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschF) → t ∈ paschPartialSeed D)

theorem paschFHasTwo_distinct {t : Mask} : hasTwoOn paschF t = true ↔
    ∃ p q : Label, 8 ≤ p.val ∧ 8 ≤ q.val ∧ p ≠ q ∧ bit t p ∧ bit t q := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,hij,hiT,hjT⟩ := hasTwoOn_true.mp h
    have hiF := mem_paschF.mp hi
    have hjF := mem_paschF.mp hj
    exact ⟨⟨i,hiF.2⟩,⟨j,hjF.2⟩,hiF.1,hjF.1,
      fun h => Nat.ne_of_lt hij (congrArg Fin.val h),hiT,hjT⟩
  · rintro ⟨p,q,hp,hq,hneq,hpT,hqT⟩
    have hne : p.val≠q.val := fun he => hneq (Fin.ext he)
    apply hasTwoOn_true.mpr
    by_cases h : p.val < q.val
    · exact ⟨p.val,mem_paschF.mpr ⟨hp,p.isLt⟩,q.val,mem_paschF.mpr ⟨hq,q.isLt⟩,h,hpT,hqT⟩
    · exact ⟨q.val,mem_paschF.mpr ⟨hq,q.isLt⟩,p.val,mem_paschF.mpr ⟨hp,p.isLt⟩,by omega,hqT,hpT⟩

theorem paschRename_hasTwo {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hSide : ∀ p : Label, (f p).val<8 ↔ p.val<8) (t : Mask) :
    hasTwoOn paschF (renameMask f t) = hasTwoOn paschF t := by
  apply Bool.eq_iff_iff.mpr
  rw [paschFHasTwo_distinct,paschFHasTwo_distinct]
  constructor
  · rintro ⟨x,y,hx,hy,hne,hxT,hyT⟩
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    have hp : 8 ≤ p.val := by have hh := (hSide p).mpr; omega
    have hq : 8 ≤ q.val := by have hh := (hSide q).mpr; omega
    exact ⟨p,q,hp,hq,fun h => hne (congrArg f h),(bit_rename_at hi).mp hxT,(bit_rename_at hi).mp hyT⟩
  · rintro ⟨p,q,hp,hq,hne,hpT,hqT⟩
    have hp' : 8 ≤ (f p).val := by have hh := (hSide p).mp; omega
    have hq' : 8 ≤ (f q).val := by have hh := (hSide q).mp; omega
    exact ⟨f p,f q,hp',hq',fun h => hne (hi h),(bit_rename_at hi).mpr hpT,(bit_rename_at hi).mpr hqT⟩

private theorem paschPerm_seedBase (D : List Mask) :
    (paschPartialSeed D).Perm (basePasch ++ D) := by
  change ((paschAnchors ++ D) ++ paschFixed).Perm ((paschAnchors ++ paschFixed) ++ D)
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem PaschCompletion.rename {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm R)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    PaschCompletion (H.map (renameMask f)) R (E.map (renameMask f)) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (htr t ht).1
  have hSeed : ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed R) := by
    apply ((paschPerm_seedBase D).map (renameMask f)).trans
    rw [List.map_append]
    exact (hBase.append hDmap).trans (paschPerm_seedBase R).symm
  have hPX := hp.map (renameMask f)
  rw [List.map_append] at hPX
  refine ⟨rename_nodup hi hb hn,?_,rename_linear hi hlin,rename_noFour hi hb hno,
    rename_remainderBound hi hb hcap,rename_minDegree hi hs hdeg,
    (hSeed.append_right _).symm.trans hPX,?_,?_⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (htr q hq)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschA := by
      intro x hx
      exact mem_paschA.mpr ((side x).mp (mem_paschA.mp (hSide (f x) ((bit_rename_at hi).mpr hx))))
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hA q hq sq,rfl⟩)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschF := by
      intro x hx
      have hf' := (mem_paschF.mp (hSide (f x) ((bit_rename_at hi).mpr hx))).1
      have hh := (side x).mpr
      exact mem_paschF.mpr ⟨by omega,x.isLt⟩
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hF q hq sq,rfl⟩)

theorem PaschCompletion.row {H D E : List Mask} (h : PaschCompletion H D E) :
    paschRow D (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hN := hp.symm.nodup hn
  obtain ⟨_,hEN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hEN
    (fun t ht => hp.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hp.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin hA hF
  have hPH := (hPerm.append_left (paschPartialSeed D)).trans hp
  have hMD : minDegree (paschPartialSeed D ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPH]
    exact (search_minDegree_iff H).mpr hdeg
  exact paschRow_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD (hCounts true) (hCounts false)

theorem PaschCompletion.renamedRow {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm R)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    paschRow R (E.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false)) = true := by
  have hr := (h.rename hi hs hBase hDmap side).row
  simpa only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side] using hr

#print axioms PaschCompletion.renamedRow
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)
theorem PaschCompletion.renameSeed {H D E R : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hSeed : ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed R))
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    PaschCompletion (H.map (renameMask f)) R (E.map (renameMask f)) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (htr t ht).1
  have hPX := hp.map (renameMask f)
  rw [List.map_append] at hPX
  refine ⟨rename_nodup hi hb hn,?_,rename_linear hi hlin,rename_noFour hi hb hno,
    rename_remainderBound hi hb hcap,rename_minDegree hi hs hdeg,
    (hSeed.append_right _).symm.trans hPX,?_,?_⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (htr q hq)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschA := by
      intro x hx
      exact mem_paschA.mpr ((side x).mp (mem_paschA.mp (hSide (f x) ((bit_rename_at hi).mpr hx))))
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hA q hq sq,rfl⟩)
  · intro t ht hSide
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have sq : ∀ x : Label, bit q x → x.val ∈ paschF := by
      intro x hx
      have hf' := (mem_paschF.mp (hSide (f x) ((bit_rename_at hi).mpr hx))).1
      have hh := (side x).mpr
      exact mem_paschF.mpr ⟨by omega,x.isLt⟩
    exact hSeed.mem_iff.mp (List.mem_map.mpr ⟨q,hF q hq sq,rfl⟩)



theorem PaschCompletion.fits {H D E : List Mask} (h : PaschCompletion H D E) :
    ∃ Z, Fits (paschSlots D) Z ∧ (Z.map Prod.snd).Perm E ∧
      ∀ b : Bool, pCount Z b (fun _ => true) = E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hn,htr,hlin,_,_,_,hp,hA,hF⟩ := h
  have hN := hp.symm.nodup hn
  obtain ⟨_,hEN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hEN
    (fun t ht => hp.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hp.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin hA hF
  exact ⟨Z,hFit,hPerm,hCounts⟩



def p24U5Old (D Q : List Mask) : List Mask := paschPartialSeed D ++ Q
def p24U5ACap (D Q : List Mask) : Nat :=
  sCount ((slotFamily (p24U5Old D Q) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old D Q))))) false (fun _ => true)
theorem p24U5_prefix_perm {E X : List Mask} (hn : E.Nodup) (hx : X.Nodup)
    (hX : X ⊆ E) :
    (X ++ E.filter (fun t => !X.contains t)).Perm E := by
  have hY (t : Mask) : t ∈ E.filter (fun t => !X.contains t) ↔ t ∈ E ∧ t ∉ X := by simp
  apply (List.perm_ext_iff_of_nodup _ hn).mpr
  · intro t
    constructor
    · intro ht
      exact (List.mem_append.mp ht).elim (fun h => hX h) (fun h => ((hY t).mp h).1)
    · intro ht
      by_cases he : t ∈ X
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ ((hY t).mpr ⟨ht,he⟩)
  · apply no_dup_append_of_neq hx (hn.filter _)
    intro a ha b hb he
    subst b
    exact ((hY a).mp hb).2 ha

theorem PaschCompletion.p24U5_prefix {H D E X : List Mask} (h : PaschCompletion H D E)
    (hx : X.Nodup) (hX : X ⊆ E) :
    quickRun 4 (p24U5Old D X) (slotFamily (p24U5Old D X) paschA paschF)
      (E.countP (fun t => hasTwoOn paschF t == true) - X.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false) - X.countP (fun t => hasTwoOn paschF t == false)) = true ∧
    (E.countP (fun t => hasTwoOn paschF t == false) - X.countP (fun t => hasTwoOn paschF t == false)) ≤ p24U5ACap D X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old D X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed D)).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old D X)).trans hP
  have hMD : minDegree (p24U5Old D X ++ Z.map Prod.snd) = true := by
    rw [minDegree_perm hPH]
    exact (search_minDegree_iff H).mpr hdeg
  have hr := quickRun_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD
  have hYcount (b : Bool) : Y.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) - X.countP (fun t => hasTwoOn paschF t == b) := by
    have hpCount := hPE.countP_eq (fun t => hasTwoOn paschF t == b)
    rw [List.countP_append] at hpCount
    omega
  rw [hCounts true,hCounts false,hYcount true,hYcount false] at hr
  refine ⟨hr,?_⟩
  have hAllowed (z : Bool × Mask) (hz : z ∈ Z) : admissible 4 (p24U5Old D X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hb := fits_count (hFit.filters (admissible 4 (p24U5Old D X)) hAllowed) false (fun _ => true)
  rw [hCounts false,hYcount false] at hb
  exact hb



def p24F2Stock (D : List Mask) : List Slot :=
  ((paschSlots D).map (fun (k,o) => (k,o.filter (admissible 4 (paschPartialSeed D))))).filter Prod.fst

def p24F2Prefixes (D : List Mask) : List (List Mask) := prefixGrow (p24F2Stock D) 2 []

/-- If exactly two F-mixed triples occur, their actual pair is contained
    in the finite stock of ordered prefixes. No fixed choice of slots is assumed. -/
theorem PaschCompletion.p24U5_Fprefix {H D E : List Mask}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2) :
    ∃ Q ∈ p24F2Prefixes D, Q ⊆ E := by
  obtain ⟨Z,hFit,hZp,hC⟩ := h.fits
  have hp := h.2.2.2.2.2.2.1
  have hN := hp.symm.nodup h.1
  have coh := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have inE (z : Bool × Mask) (hz : z ∈ Z) : z.2 ∈ E :=
    hZp.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have adm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (paschPartialSeed D) z.2 = true :=
    extension_admissible_of_full coh (fun _ ht => hp.mem_iff.mp ht) hN (inE z hz)
  have hf := ShanDenseSearch.fits_filter_kind (hFit.filters (admissible 4 (paschPartialSeed D)) adm) id
  let ZF := Z.filter Prod.fst
  let Q := ZF.map Prod.snd
  have hF : Fits (p24F2Stock D) ZF := hf
  have hL : ZF.length = 2 := by
    simpa [ZF,pCount,List.countP_eq_length_filter] using (hC true).trans hw
  have hQS : Q.Sublist (Z.map Prod.snd) := (List.filter_sublist (l := Z)).map _
  have hSub : Q ⊆ E := fun t ht => hZp.mem_iff.mp (hQS.subset ht)
  have hQN : Q.Nodup := hQS.nodup (hZp.symm.nodup (List.nodup_append.mp hN).2.1)
  have hMember := prefixGrow_covered coh hF [] (fun t ht =>
    hp.mem_iff.mp (List.mem_append_right _ (hSub (show t ∈ Q from ht)))) (by simpa using hQN)
  exact ⟨Q,by simpa [p24F2Prefixes,Q,hL] using hMember,hSub⟩

def p24F2SymCheck (D : List Mask) (reps : List (List Mask)) (Q : List Mask)
    (w : Nat × List Label) : Bool :=
  match reps[w.1]? with
  | none => false
  | some R =>
    let f := rowPerm w.2
    decide (w.2.Nodup ∧ w.2.length = 14) &&
     ((paschPartialSeed D).map (renameMask f)).isPerm (paschPartialSeed D) &&
     (Q.map (renameMask f)).isPerm R &&
     (List.finRange 14).all (fun p => decide ((f p).val < 8 ↔ p.val < 8))

theorem p24F2_extractSym {D Q : List Mask} {reps : List (List Mask)}
    {tab : List (Nat × List Label)}
    (hLen : (p24F2Prefixes D).length = tab.length)
    (hCheck : ((p24F2Prefixes D).zipWith (p24F2SymCheck D reps) tab).all id = true)
    (hQ : Q ∈ p24F2Prefixes D) :
    ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ hLen hCheck hQ
  cases he : reps[c.1]? with
  | none => simp [p24F2SymCheck,he] at hc
  | some R =>
    unfold p24F2SymCheck at hc
    rw [he] at hc
    obtain ⟨abc,hSide⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hMap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨hL,hSeed⟩ := Bool.and_eq_true_iff.mp ab
    have hL' : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true hL
    obtain ⟨hi,hs⟩ := rowPerm_bijection hL'.2 hL'.1
    have hR := List.getElem?_eq_some_iff.mp he
    exact ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hs,
      List.isPerm_iff.mp hSeed,fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),
      List.isPerm_iff.mp hMap⟩

theorem PaschCompletion.p24F2_CanonicalActual {H D E : List Mask} {n : Nat}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = n)
    {reps : List (List Mask)} {tab : List (Nat × List Label)}
    (hLen : (p24F2Prefixes D).length = tab.length)
    (hCheck : ((p24F2Prefixes D).zipWith (p24F2SymCheck D reps) tab).all id = true) :
    ∃ R ∈ reps, ∃ H' E' : List Mask,
      PaschCompletion H' D E' ∧ R ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 2 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = n := by
  obtain ⟨Q,hQ,hQS⟩ := h.p24U5_Fprefix hw
  obtain ⟨R,hR,f,hi,hs,hSeed,hSide,hMap⟩ := p24F2_extractSym hLen hCheck hQ
  let E' := E.map (renameMask f)
  have hRsub : R ⊆ E' := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨x,hQS hx,rfl⟩
  have hCt (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  exact ⟨R,hR,_,_,h.renameSeed hi hs hSeed hSide,hRsub,(hCt true).trans hw,(hCt false).trans hv⟩

#print axioms PaschCompletion.p24U5_Fprefix
#print axioms PaschCompletion.p24F2_CanonicalActual
end ShanDenseSemantics.PJ25U3W1




namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (prefixGrow)

def p25U3W1Raw (D : List Mask) : List (List Mask) := prefixGrow (p24F2Stock D) 1 []

theorem p25U3W1InCensus : (3,1,17) ∈ paschDegreeProfiles 25 := by decide +kernel
def p25U3W1Seed73Reps : List (List Mask) := [[3073],[3074]]
def p25U3W1Seed73Tab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[3,4,5,0,2,1,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,2,1,3,4,5,6,7,8,10,9,12,11,13]),
  (0,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (1,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (1,[3,4,5,0,2,1,6,7,8,10,9,12,11,13]),
  (0,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,2,1,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (1,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (1,[3,4,5,0,2,1,6,7,10,8,9,12,13,11])
]
theorem p25U3W1Seed73RawSize : (p25U3W1Raw [73]).length = 18 := by decide +kernel
theorem p25U3W1Seed73Len : (p25U3W1Raw [73]).length = p25U3W1Seed73Tab.length := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U3W1Seed73Checked : ((p25U3W1Raw [73]).zipWith
    (p24F2SymCheck [73] p25U3W1Seed73Reps) p25U3W1Seed73Tab).all id = true := by decide +kernel
theorem p25U3W1Seed73LiveCap : p25U3W1Seed73Reps.map (p24U5ACap [73]) = [18,18] := by decide +kernel
#print axioms p25U3W1Seed73RawSize
#print axioms p25U3W1Seed73Checked
#print axioms p25U3W1Seed73LiveCap

def p25U3W1Seed193Reps : List (List Mask) := [[3073],[3080]]
def p25U3W1Seed193Tab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,4,5,3,6,7,8,10,9,12,11,13]),
  (0,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,4,5,3,6,7,10,8,9,12,13,11])
]
theorem p25U3W1Seed193RawSize : (p25U3W1Raw [193]).length = 12 := by decide +kernel
theorem p25U3W1Seed193Len : (p25U3W1Raw [193]).length = p25U3W1Seed193Tab.length := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U3W1Seed193Checked : ((p25U3W1Raw [193]).zipWith
    (p24F2SymCheck [193] p25U3W1Seed193Reps) p25U3W1Seed193Tab).all id = true := by decide +kernel
theorem p25U3W1Seed193LiveCap : p25U3W1Seed193Reps.map (p24U5ACap [193]) = [19,19] := by decide +kernel
#print axioms p25U3W1Seed193RawSize
#print axioms p25U3W1Seed193Checked
#print axioms p25U3W1Seed193LiveCap

#print axioms p25U3W1InCensus
end ShanDenseSemantics.PJ25U3W1
namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract)

/-- If exactly one F-mixed triple occurs, its actual mask is contained
    in the finite stock of ordered prefixes. No fixed choice of slots is assumed. -/
theorem PaschCompletion.p25U3W1_Fprefix {H D E : List Mask}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1) :
    ∃ Q ∈ p25U3W1Raw D, Q ⊆ E := by
  obtain ⟨Z,hFit,hZp,hC⟩ := h.fits
  have hp := h.2.2.2.2.2.2.1
  have hN := hp.symm.nodup h.1
  have coh := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have inE (z : Bool × Mask) (hz : z ∈ Z) : z.2 ∈ E :=
    hZp.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have adm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (paschPartialSeed D) z.2 = true :=
    extension_admissible_of_full coh (fun _ ht => hp.mem_iff.mp ht) hN (inE z hz)
  have hf := ShanDenseSearch.fits_filter_kind (hFit.filters (admissible 4 (paschPartialSeed D)) adm) id
  let ZF := Z.filter Prod.fst
  let Q := ZF.map Prod.snd
  have hF : Fits (p24F2Stock D) ZF := hf
  have hL : ZF.length = 1 := by
    simpa [ZF,pCount,List.countP_eq_length_filter] using (hC true).trans hw
  have hQS : Q.Sublist (Z.map Prod.snd) := (List.filter_sublist (l := Z)).map _
  have hSub : Q ⊆ E := fun t ht => hZp.mem_iff.mp (hQS.subset ht)
  have hQN : Q.Nodup := hQS.nodup (hZp.symm.nodup (List.nodup_append.mp hN).2.1)
  have hMember := prefixGrow_covered coh hF [] (fun t ht =>
    hp.mem_iff.mp (List.mem_append_right _ (hSub (show t ∈ Q from ht)))) (by simpa using hQN)
  exact ⟨Q,by simpa [p25U3W1Raw,Q,hL] using hMember,hSub⟩


theorem p25U3W1_extractSym {D Q : List Mask} {reps : List (List Mask)}
    {tab : List (Nat × List Label)}
    (hLen : (p25U3W1Raw D).length = tab.length)
    (hCheck : ((p25U3W1Raw D).zipWith (p24F2SymCheck D reps) tab).all id = true)
    (hQ : Q ∈ p25U3W1Raw D) :
    ∃ R ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed D).map (renameMask f)).Perm (paschPartialSeed D) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ hLen hCheck hQ
  cases he : reps[c.1]? with
  | none => simp [p24F2SymCheck,he] at hc
  | some R =>
    unfold p24F2SymCheck at hc
    rw [he] at hc
    obtain ⟨abc,hSide⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hMap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨hL,hSeed⟩ := Bool.and_eq_true_iff.mp ab
    have hL' : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true hL
    obtain ⟨hi,hs⟩ := rowPerm_bijection hL'.2 hL'.1
    have hR := List.getElem?_eq_some_iff.mp he
    exact ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hs,
      List.isPerm_iff.mp hSeed,fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),
      List.isPerm_iff.mp hMap⟩

theorem PaschCompletion.p25U3W1_CanonicalActual {H D E : List Mask} {n : Nat}
    (h : PaschCompletion H D E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = n)
    {reps : List (List Mask)} {tab : List (Nat × List Label)}
    (hLen : (p25U3W1Raw D).length = tab.length)
    (hCheck : ((p25U3W1Raw D).zipWith (p24F2SymCheck D reps) tab).all id = true) :
    ∃ R ∈ reps, ∃ H' E' : List Mask,
      PaschCompletion H' D E' ∧ R ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 1 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = n := by
  obtain ⟨Q,hQ,hQS⟩ := h.p25U3W1_Fprefix hw
  obtain ⟨R,hR,f,hi,hs,hSeed,hSide,hMap⟩ := p25U3W1_extractSym hLen hCheck hQ
  let E' := E.map (renameMask f)
  have hRsub : R ⊆ E' := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨x,hQS hx,rfl⟩
  have hCt (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  exact ⟨R,hR,_,_,h.renameSeed hi hs hSeed hSide,hRsub,(hCt true).trans hw,(hCt false).trans hv⟩


#print axioms PaschCompletion.p25U3W1_CanonicalActual
end ShanDenseSemantics.PJ25U3W1
namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)

def p25U3W1_73Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [73] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [73] X))))


/-- An actual completion needs an option from ban whenever deleting ban makes
    the cleaned suffix A capacity too small. Does not guess the omitted slots. -/
theorem PaschCompletion.p25U3W1_73ForceAfter {H E X B : List Mask} (h : PaschCompletion H [73] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : X ⊆ E) (hx : X.Nodup)
    (hBound : sCount ((p25U3W1_73Stock X).map (fun (k,o) =>
      (k,o.filter fun t => !B.contains t))) false (fun _ => true) <
        17 - X.countP (fun t => hasTwoOn paschF t == false)) :
    ∃ a ∈ E, a ∈ B := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [73] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [73])).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old [73] X)).trans hP
  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [73] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U3W1_73Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [73] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hv] at hCt
  have hNeed : Y.countP (fun t => hasTwoOn paschF t == false) =
      17 - X.countP (fun t => hasTwoOn paschF t == false) := by omega
  by_cases hs : ∃ a ∈ E, a ∈ B
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!B.contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ B := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !B.contains t) hClean)
      false (fun _ => true)
    rw [hCounts false,hNeed] at hCount
    exact (Nat.not_le_of_lt hBound) hCount

theorem p25U3W1_73Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [73]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [73]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩


theorem p25U3W1_73Finish {H E R : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hBad : quickRun 4 (p24U5Old [73] R) (slotFamily (p24U5Old [73] R) paschA paschF)
      0 (17 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)


theorem PaschCompletion.p25U3W1_73MoveChoice {H E X : List Mask}
    (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : X ⊆ E) {a m : Mask} (ha : a ∈ E)
    (hColor : ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m) :
    ∃ H' E' : List Mask, PaschCompletion H' [73] E' ∧ (X++[m]) ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 1 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 17 := by
  obtain ⟨f,hi,hs,hSeed,hMap,side,hFA⟩ := hColor
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [73] E' :=
    h.renameSeed hi hs hSeed side
  have hc (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]
  have hSub : (X ++ [m]) ⊆ E' := by
    intro t ht
    rcases List.mem_append.mp ht with hIn | hLast
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr hIn)
      exact List.mem_map.mpr ⟨z,hX hz,rfl⟩
    · have ht' : t = m := List.mem_singleton.mp hLast
      subst t
      exact List.mem_map.mpr ⟨a,ha,hFA⟩
  exact ⟨_,_,hNew,hSub,(hc true).trans hw,(hc false).trans hv⟩


end ShanDenseSemantics.PJ25U3W1
namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)

def p25U3W1_193Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [193] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [193] X))))


/-- An actual completion needs an option from ban whenever deleting ban makes
    the cleaned suffix A capacity too small. Does not guess the omitted slots. -/
theorem PaschCompletion.p25U3W1_193ForceAfter {H E X B : List Mask} (h : PaschCompletion H [193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : X ⊆ E) (hx : X.Nodup)
    (hBound : sCount ((p25U3W1_193Stock X).map (fun (k,o) =>
      (k,o.filter fun t => !B.contains t))) false (fun _ => true) <
        17 - X.countP (fun t => hasTwoOn paschF t == false)) :
    ∃ a ∈ E, a ∈ B := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [193] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [193])).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old [193] X)).trans hP
  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [193] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U3W1_193Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [193] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hv] at hCt
  have hNeed : Y.countP (fun t => hasTwoOn paschF t == false) =
      17 - X.countP (fun t => hasTwoOn paschF t == false) := by omega
  by_cases hs : ∃ a ∈ E, a ∈ B
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!B.contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ B := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !B.contains t) hClean)
      false (fun _ => true)
    rw [hCounts false,hNeed] at hCount
    exact (Nat.not_le_of_lt hBound) hCount

theorem p25U3W1_193Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [193]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [193]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩


theorem p25U3W1_193Finish {H E R : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hBad : quickRun 4 (p24U5Old [193] R) (slotFamily (p24U5Old [193] R) paschA paschF)
      0 (17 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)


theorem PaschCompletion.p25U3W1_193MoveChoice {H E X : List Mask}
    (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : X ⊆ E) {a m : Mask} (ha : a ∈ E)
    (hColor : ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m) :
    ∃ H' E' : List Mask, PaschCompletion H' [193] E' ∧ (X++[m]) ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 1 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 17 := by
  obtain ⟨f,hi,hs,hSeed,hMap,side,hFA⟩ := hColor
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [193] E' :=
    h.renameSeed hi hs hSeed side
  have hc (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]
  have hSub : (X ++ [m]) ⊆ E' := by
    intro t ht
    rcases List.mem_append.mp ht with hIn | hLast
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr hIn)
      exact List.mem_map.mpr ⟨z,hX hz,rfl⟩
    · have ht' : t = m := List.mem_singleton.mp hLast
      subst t
      exact List.mem_map.mpr ⟨a,ha,hFA⟩
  exact ⟨_,_,hNew,hSub,(hc true).trans hw,(hc false).trans hv⟩


end ShanDenseSemantics.PJ25U3W1
