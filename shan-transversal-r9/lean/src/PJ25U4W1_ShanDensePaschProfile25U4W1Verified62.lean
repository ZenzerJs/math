import ShanDensePaschWrapper
import ShanDenseFanoMinusTurbo
import ShanDenseFanoMinusTables
import ShanDenseFanoMinusOrbitWitnessChunks

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch (quickRun slotFamily)
def p25old (X : List Mask) := paschPartialSeed [100,193] ++ X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1800000 in
theorem p25Small3073 : quickRun 4 (p25old [3073]) (slotFamily (p25old [3073]) paschA paschF) 0 16 = false := by decide +kernel
#print axioms p25Small3073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1800000 in
theorem p25Small3080 : quickRun 4 (p25old [3080]) (slotFamily (p25old [3080]) paschA paschF) 0 16 = false := by decide +kernel
#print axioms p25Small3080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1800000 in
theorem p25Small3088 : quickRun 4 (p25old [3088]) (slotFamily (p25old [3088]) paschA paschF) 0 16 = false := by decide +kernel
#print axioms p25Small3088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1800000 in
theorem p25LargeCanon :
    quickRun 4 (p25old [3104,289]) (slotFamily (p25old [3104,289]) paschA paschF) 0 15 = false :=
  by decide +kernel
#print axioms p25LargeCanon
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem pasch_25_u4_w1_quick_100_137 :
    quickRun 4 (paschPartialSeed [100,137]) (paschSlots [100,137]) 1 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem pasch_25_u4_w1_quick_100_140 :
    quickRun 4 (paschPartialSeed [100,140]) (paschSlots [100,140]) 1 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem pasch_25_u4_w1_quick_73_82 :
    quickRun 4 (paschPartialSeed [73,82]) (paschSlots [73,82]) 1 16 = false := by decide +kernel

end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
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
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)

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


private theorem p25_prefix_perm {E X : List Mask} (hn : E.Nodup) (hx : X.Nodup)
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

theorem PaschCompletion.prefixQuick {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hx : X.Nodup) (hX : X ⊆ E) :
    quickRun 4 (p25old X) (slotFamily (p25old X) paschA paschF)
      (E.countP (fun t => hasTwoOn paschF t == true) - X.countP (fun t => hasTwoOn paschF t == true))
      (E.countP (fun t => hasTwoOn paschF t == false) - X.countP (fun t => hasTwoOn paschF t == false)) = true := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p25_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p25old X ++ Y).Perm H := by
    simpa only [p25old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,193])).trans hp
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
  have hPH := (hPerm.append_left (p25old X)).trans hP
  have hMD : minDegree (p25old X ++ Z.map Prod.snd) = true := by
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
  exact hr

theorem PaschCompletion.renamedCounts {H D E : List Mask} (h : PaschCompletion H D E)
    {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hBase : (basePasch.map (renameMask f)).Perm basePasch)
    (hDmap : (D.map (renameMask f)).Perm D)
    (side : ∀ p : Label, (f p).val < 8 ↔ p.val < 8) :
    ∃ H' E', PaschCompletion H' D E' ∧ E' = E.map (renameMask f) ∧
      ∀ b : Bool, E'.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b) := by
  refine ⟨_,_,h.rename hi hs hBase hDmap side,rfl,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]



def Pasch25Sym (f : Label → Label) : Prop :=
  Function.Injective f ∧ Function.Surjective f ∧
    (basePasch.map (renameMask f)).Perm basePasch ∧
    (([100,193] : List Mask).map (renameMask f)).Perm [100,193] ∧
    (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

private theorem p25SymList (g : List Label) (hN : g.Nodup) (hL : g.length = 14)
    (hB : (basePasch.map (renameMask (rowPerm g))).isPerm basePasch = true)
    (hD : (([100,193] : List Mask).map (renameMask (rowPerm g))).isPerm [100,193] = true)
    (hS : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true) :
    Pasch25Sym (rowPerm g) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hL hN
  exact ⟨hi,hs,List.isPerm_iff.mp hB,List.isPerm_iff.mp hD,
    fun p => of_decide_eq_true (List.all_eq_true.mp hS p (List.mem_finRange p))⟩

def p25AllowedF : List Mask := [8449,8456,8464,8480,4609,4616,4624,4640,3073,3080,3088,3104]
def p25CanonicalF : List Mask := [3073,3080,3088,3104]

theorem p25CanonF {t : Mask} (ht : t ∈ p25AllowedF) :
    ∃ q ∈ p25CanonicalF, ∃ f : Label → Label, Pasch25Sym f ∧ renameMask f t = q := by
  simp only [p25AllowedF,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨3073, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104, by decide +kernel, rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13], ?_, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p25CanonA {t : Mask} (ht : t ∈ ([289,545,4129,8225] : List Mask)) :
    ∃ f : Label → Label, Pasch25Sym f ∧ renameMask f 3104 = 3104 ∧ renameMask f t = 289 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13], ?_, by decide +kernel, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12], ?_, by decide +kernel, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12], ?_, by decide +kernel, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8], ?_, by decide +kernel, by decide +kernel⟩
    exact p25SymList _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms PaschCompletion.prefixQuick
#print axioms p25CanonF
#print axioms p25CanonA
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch

private theorem fits_force_false_slot {L : List Slot} {Z : List (Bool × Mask)} (h : Fits L Z)
    (sat : pCount Z false (fun _ => true) = sCount L false (fun _ => true))
    {O : List Mask} (hS : (false,O) ∈ L) (hO : O ≠ []) :
    ∃ q ∈ O, (false,q) ∈ Z := by
  induction h with
  | nil => simp at hS
  | @skip L Z a hFit ih =>
    have hle := fits_count hFit false (fun _ => true)
    have bfalse : (a.1 == false && a.2.any (fun _ => true)) = false := by
      cases hT : (a.1 == false && a.2.any (fun _ => true)) with
      | false => rfl
      | true =>
        have hc : sCount (a::L) false (fun _ => true) =
            sCount L false (fun _ => true) + 1 := by
          unfold sCount
          rw [List.countP_cons,hT]
          rfl
        rw [hc] at sat
        omega
    have ht : pCount Z false (fun _ => true) = sCount L false (fun _ => true) := by
      have hDrop : sCount (a::L) false (fun _ => true) = sCount L false (fun _ => true) := by
        unfold sCount
        rw [List.countP_cons,bfalse]
        simp
      exact sat.trans hDrop
    rcases List.mem_cons.mp hS with he | hs
    · subst a
      obtain ⟨q,_,rfl⟩ := List.exists_cons_of_ne_nil hO
      simp at bfalse
    · exact ih ht hs
  | @take L Z k opts q hq hFit ih =>
    have ho : opts.any (fun _ => true) = true := List.any_eq_true.mpr ⟨q,hq,rfl⟩
    have ht : pCount Z false (fun _ => true) = sCount L false (fun _ => true) := by
      cases k <;>
        simp [pCount,sCount,ho] at sat ⊢ <;> omega
    rcases List.mem_cons.mp hS with he | hs
    · obtain ⟨hk,hopts⟩ := Prod.mk.inj he
      subst k
      subst opts
      exact ⟨q,hq,List.mem_cons_self⟩
    · obtain ⟨t,h1,h2⟩ := ih ht hs
      exact ⟨t,h1,List.mem_cons_of_mem _ h2⟩

theorem p25Slot33 : (false,[289,545,1057,2081,4129,8225]) ∈
    paschSlots [100,193] := by decide +kernel

theorem p25MaxASlots : sCount (paschSlots [100,193]) false (fun _ => true) = 16 :=
  by decide +kernel

theorem PaschCompletion.colorOn33 {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) (hF : 3104 ∈ E) :
    ∃ t ∈ E, t ∈ ([289,545,4129,8225] : List Mask) := by
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := h.fits
  have hSat := (hCounts false).trans (hv.trans p25MaxASlots.symm)
  obtain ⟨t,ht,hZ⟩ := fits_force_false_slot hFit hSat p25Slot33 (by decide)
  have hEt := hPerm.mem_iff.mp (List.mem_map.mpr ⟨(false,t),hZ,rfl⟩)
  refine ⟨t,hEt,?_⟩
  have hH : E ⊆ H :=
    fun q hq => h.2.2.2.2.2.2.1.mem_iff.mp (List.mem_append_right _ hq)
  have hLin := h.2.2.1
  have exclude (q : Mask) (hq : q ∈ E) (hne : q ≠ 3104) (hbad : linearPairB q 3104 = false) :
      False := by
    have hl := (linearPairB_eq_true (h.2.1 q (hH hq)).1).mpr
      (hLin q (hH hq) 3104 (hH hF) hne)
    rw [hbad] at hl
    contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · exact (exclude 1057 hEt (by decide) (by decide)).elim
  · exact (exclude 2081 hEt (by decide) (by decide)).elim
  · decide
  · decide

#print axioms PaschCompletion.colorOn33
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch

private def p25CatalogF : List Mask :=
  (paschSlots [100,193]).flatMap fun s =>
    if s.1 then s.2.filter (admissible 4 (paschPartialSeed [100,193])) else []

private theorem p25Catalog_exact : p25CatalogF = p25AllowedF := by decide +kernel

theorem PaschCompletion.firstF25 {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1) :
    ∃ t ∈ E, t ∈ p25AllowedF := by
  obtain ⟨Z,hFit,hP,hC⟩ := h.fits
  have hL : (Z.filter Prod.fst).length = 1 := by
    simpa [pCount,List.countP_eq_length_filter] using (hC true).trans hw
  obtain ⟨z,hz,hzT⟩ : ∃ z ∈ Z, z.1 = true := by
    cases he : Z.filter Prod.fst with
    | nil => simp [he] at hL
    | cons a A =>
      have hm : a ∈ Z.filter Prod.fst := by rw [he]; exact List.mem_cons_self
      exact ⟨a,(List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2⟩
  have hzE : z.2 ∈ E := hP.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hzLoc := hFit.tag_property
    (P := fun side t => ∃ s ∈ paschSlots [100,193], s.1 = side ∧ t ∈ s.2)
    (fun s hs t ht => ⟨s,hs,rfl,ht⟩) z hz
  obtain ⟨slot,hs,hsSide,hsMem⟩ := hzLoc
  have hFull := h.2.2.2.2.2.2.1
  have hN := hFull.symm.nodup h.1
  have hCo := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have hadm := extension_admissible_of_full hCo (fun _ ht => hFull.mem_iff.mp ht) hN hzE
  refine ⟨z.2,hzE,?_⟩
  rw [← p25Catalog_exact]
  apply List.mem_flatMap.mpr
  refine ⟨slot,hs,?_⟩
  simpa only [hsSide.trans hzT,ite_true] using List.mem_filter.mpr ⟨hsMem,hadm⟩

#print axioms PaschCompletion.firstF25
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch

private theorem p25Conflict (Q : Bool) (hy : Q = true) (hn : Q = false) : False :=
  Bool.noConfusion (hy.symm.trans hn)

private theorem p25SmallKill {H E : List Mask} {q : Mask}
    (h : PaschCompletion H [100,193] E) (hq : q ∈ E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16)
    (hc : hasTwoOn paschF q = true)
    (bad : quickRun 4 (p25old [q]) (slotFamily (p25old [q]) paschA paschF) 0 16 = false) :
    False := by
  have hsub : ([q] : List Mask) ⊆ E := fun r hq' => by
    have he : r = q := List.mem_singleton.mp hq'
    exact he.symm ▸ hq
  have hr := h.prefixQuick (show ([q] : List Mask).Nodup from by simp) hsub
  have hW : ([q] : List Mask).countP (fun t => hasTwoOn paschF t == true) = 1 := by simp [hc]
  have hV : ([q] : List Mask).countP (fun t => hasTwoOn paschF t == false) = 0 := by simp [hc]
  rw [hw,hv,hW,hV] at hr
  exact p25Conflict _ hr bad

private theorem p25HeavyKill {H E : List Mask}
    (h : PaschCompletion H [100,193] E) (hq : (3104 : Mask) ∈ E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) : False := by
  obtain ⟨a,ha,hc⟩ := h.colorOn33 hv hq
  obtain ⟨f,⟨hi,hs,hB,hD,hSide⟩,hf,hfa⟩ := p25CanonA hc
  obtain ⟨HH,EE,hEE,he,hhC⟩ := h.renamedCounts hi hs hB hD hSide
  have hEEq : (3104 : Mask) ∈ EE := by
    rw [he,← hf]
    exact List.mem_map.mpr ⟨3104,hq,rfl⟩
  have hEEa : (289 : Mask) ∈ EE := by
    rw [he,← hfa]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have hsub : ([3104,289] : List Mask) ⊆ EE := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact hEEq
    · exact hEEa
  have hr := hEE.prefixQuick (show ([3104,289] : List Mask).Nodup from by decide) hsub
  have hW : ([3104,289] : List Mask).countP (fun t => hasTwoOn paschF t == true) = 1 :=
    by decide +kernel
  have hV : ([3104,289] : List Mask).countP (fun t => hasTwoOn paschF t == false) = 1 :=
    by decide +kernel
  rw [(hhC true).trans hw,(hhC false).trans hv,hW,hV] at hr
  exact p25Conflict _ hr p25LargeCanon

/-- Actual-completion exclusion for the live representative via checked F-side symmetries.
    Does not claim Boolean extensionality or equality between different quickSearch trees. -/
theorem PaschCompletion.profile25_u4_w1_liveActual {H E : List Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) : False := by
  obtain ⟨t,ht,hc⟩ := h.firstF25 hw
  obtain ⟨q,hq,f,⟨hi,hs,hB,hD,hSide⟩,hf⟩ := p25CanonF hc
  obtain ⟨HH,EE,hEE,he,hhC⟩ := h.renamedCounts hi hs hB hD hSide
  have hEEq : q ∈ EE := by
    rw [he,← hf]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hw' := (hhC true).trans hw
  have hv' := (hhC false).trans hv
  simp only [p25CanonicalF,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact p25SmallKill hEE hEEq hw' hv' (by decide +kernel) p25Small3073
  · exact p25SmallKill hEE hEEq hw' hv' (by decide +kernel) p25Small3080
  · exact p25SmallKill hEE hEEq hw' hv' (by decide +kernel) p25Small3088
  · exact p25HeavyKill hEE hEEq hw' hv'

#print axioms PaschCompletion.profile25_u4_w1_liveActual
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1

/-- All length-k subsequences, preserving the order of the input. -/
def paschChoose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: xs => (paschChoose k xs).map (a :: ·) ++ paschChoose (k+1) xs

theorem paschChoose_complete {α : Type} {D L : List α} (h : D.Sublist L) :
    D ∈ paschChoose D.length L := by
  induction h with
  | slnil => simp [paschChoose]
  | @cons l₁ l₂ a _ ih =>
    cases l₁ with
    | nil => simp [paschChoose]
    | cons b bs =>
      simp only [List.length_cons, paschChoose, List.mem_append]
      exact Or.inr ih
  | cons_cons a h ih =>
    simp only [List.length_cons, paschChoose, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, ih, rfl⟩

def paschViableSeeds (u : Nat) : List (List Mask) :=
  (paschChoose (u-2) paschPureADomain).filter fun D =>
    ShanDenseSearch.seedOK 4 (paschPartialSeed D)

def paschCheckProfile (u w v : Nat) : Bool :=
  (paschViableSeeds u).all fun D => !(paschRow D w v)

def paschCheckAll (m : Nat) : Bool :=
  (paschDegreeProfiles m).all fun p => paschCheckProfile p.1 p.2.1 p.2.2

theorem paschRowsChecked_of_checks (h24 : paschCheckAll 24 = true)
    (h25 : paschCheckAll 25 = true) : PaschRowsChecked := by
  intro D w v hsub _ _ hd hw hv hm
  let m := D.length + 6 + w + v
  have hc : paschCheckAll m = true := by rcases hm with h | h <;> simp_all [m]
  have hp : (D.length + 2, w, v) ∈ paschDegreeProfiles m :=
    paschDegreeProfiles_complete (by omega) (by omega) hw (by dsimp [m]; omega) (by omega)
  have hu := List.all_eq_true.mp hc _ hp
  change paschCheckProfile (D.length + 2) w v = true at hu
  have hmem := paschChoose_complete hsub
  have hx : D ∈ paschChoose (D.length + 2 - 2) paschPureADomain := by simpa using hmem
  by_cases hseed : ShanDenseSearch.seedOK 4 (paschPartialSeed D) = true
  · have hD : D ∈ paschViableSeeds (D.length + 2) :=
      List.mem_filter.mpr ⟨hx, hseed⟩
    have := List.all_eq_true.mp hu D hD
    simpa using this
  · simp [paschRow, Bool.eq_false_iff.mpr hseed]

open FanoMinus (rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def paschTwoReps : List (List Mask) := [[100,137],[100,140],[100,193],[73,82]]

def paschTwoCert : List (Nat × List Label) := [
  (3, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,5,4,2,0,1,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,2,0,1,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,5,4,2,0,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,2,0,1,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,5,4,3,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,4,3,5,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,4,5,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,2,0,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,2,0,1,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,4,3,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,4,3,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,5,3,4,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,2,0,1,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,2,1,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,5,3,4,6,7,8,9,10,11,12,13]),
  (1, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,2,1,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,0,2,1,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,1,2,0,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,5,4,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,5,3,4,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,3,4,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,2,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,2,1,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (0, [1,0,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,1,2,0,6,7,8,9,10,11,12,13]),
  (3, [0,2,1,5,4,3,6,7,8,9,10,11,12,13]),
  (3, [2,0,1,5,4,3,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,0,2,1,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,2,1,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,5,3,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,3,5,4,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,0,2,1,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,1,2,0,6,7,8,9,10,11,12,13]),
  (1, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,5,4,3,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (1, [2,0,1,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,4,5,3,7,6,8,9,10,11,12,13]),
  (0, [0,1,2,4,5,3,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,1,2,7,6,8,9,10,11,12,13]),
  (1, [3,4,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [2,1,0,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [5,3,4,1,0,2,6,7,8,9,10,11,12,13]),
  (0, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (0, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [0,2,1,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,5,3,7,6,8,9,10,11,12,13]),
  (1, [3,5,4,0,1,2,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [1,2,0,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [3,5,4,1,0,2,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (0, [1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (1, [3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1, [4,3,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2, [3,4,5,1,0,2,6,7,8,9,10,11,12,13]),
  (3, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,4,5,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,4,3,5,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,4,5,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,4,5,3,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,2,0,1,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,2,1,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,5,3,4,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,1,2,0,7,6,8,9,10,11,12,13]),
  (3, [0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,5,3,4,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,1,2,0,7,6,8,9,10,11,12,13]),
  (3, [0,2,1,5,4,3,7,6,8,9,10,11,12,13]),
  (3, [2,0,1,5,4,3,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,3,5,4,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,0,2,1,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,1,2,0,7,6,8,9,10,11,12,13]),
  (2, [2,0,1,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [2,1,0,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [5,3,4,1,0,2,7,6,8,9,10,11,12,13]),
  (2, [0,2,1,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [1,2,0,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [3,5,4,1,0,2,7,6,8,9,10,11,12,13]),
  (2, [0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [1,0,2,3,4,5,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,0,1,2,7,6,8,9,10,11,12,13]),
  (2, [3,4,5,1,0,2,7,6,8,9,10,11,12,13])
]

def paschTwoCheck (D : List Mask) (c : Nat × List Label) : Bool :=
  match paschTwoReps[c.1]? with
  | none => false
  | some R =>
    let f := rowPerm c.2
    decide (c.2.Nodup ∧ c.2.length = 14) &&
    (basePasch.map (renameMask f)).isPerm basePasch &&
    (D.map (renameMask f)).isPerm R &&
    (List.finRange 14).all (fun p => decide ((f p).val < 8 ↔ p.val < 8))

def paschTwoChecks : List Bool :=
  (paschViableSeeds 4).zipWith paschTwoCheck paschTwoCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoSeedsLength : (paschViableSeeds 4).length = 180 := by decide +kernel

theorem paschTwoCertLength : paschTwoCert.length = 180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChecksLength : paschTwoChecks.length ≤ 35*6 := by
  unfold paschTwoChecks
  rw [List.length_zipWith, paschTwoSeedsLength, paschTwoCertLength]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk0 : ((paschTwoChecks.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk1 : ((paschTwoChecks.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk2 : ((paschTwoChecks.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk3 : ((paschTwoChecks.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk4 : ((paschTwoChecks.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem paschTwoChunk5 : ((paschTwoChecks.drop (35*5)).take 35).all id = true := by decide +kernel

theorem paschTwoChecks_ok : paschTwoChecks.all id = true := by
  apply all_from_35_chunks paschTwoChecks 6 paschTwoChecksLength
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact paschTwoChunk0
  · exact paschTwoChunk1
  · exact paschTwoChunk2
  · exact paschTwoChunk3
  · exact paschTwoChunk4
  · exact paschTwoChunk5

def PaschSeedOrbitTwo : Prop :=
  ∀ {D : List Mask}, D ∈ paschViableSeeds 4 →
    ∃ R ∈ paschTwoReps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((basePasch.map (renameMask f)).Perm basePasch) ∧
      ((D.map (renameMask f)).Perm R) ∧ (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

theorem paschTwoOrbitCertified : PaschSeedOrbitTwo := by
  intro D hD
  obtain ⟨c,_,hc⟩ := zipAll_extract _ _ _ (paschTwoSeedsLength.trans paschTwoCertLength.symm)
    paschTwoChecks_ok hD
  cases he : paschTwoReps[c.1]? with
  | none => simp [paschTwoCheck,he] at hc
  | some R =>
    unfold paschTwoCheck at hc
    rw [he] at hc
    obtain ⟨abc,hs⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ab,hDmap⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨ha,hBase⟩ := Bool.and_eq_true_iff.mp ab
    have hL : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true ha
    obtain ⟨hi,hsurj⟩ := rowPerm_bijection hL.2 hL.1
    have hR := List.getElem?_eq_some_iff.mp he
    refine ⟨R,List.mem_iff_getElem.mpr ⟨c.1,hR.1,hR.2⟩,rowPerm c.2,hi,hsurj,
      List.isPerm_iff.mp hBase,List.isPerm_iff.mp hDmap,?_⟩
    intro p
    exact of_decide_eq_true (List.all_eq_true.mp hs p (List.mem_finRange p))

#print axioms paschTwoOrbitCertified
end ShanDenseSemantics.PJ25U4W1

namespace ShanDenseSemantics.PJ25U4W1
open ShanDenseSearch
theorem PaschCompletion.quickRow {H D E : List Mask} (h : PaschCompletion H D E) :
    quickRun 4 (paschPartialSeed D) (paschSlots D) (E.countP (fun t => hasTwoOn paschF t == true))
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
  have hr := quickRun_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn) hMD
  rwa [hCounts true,hCounts false] at hr


private theorem p25TransportCases {D : List Mask} (h : D ∈ paschTwoReps) :
    D = [100,137] ∨ D = [100,140] ∨ D = [100,193] ∨ D = [73,82] := by
  simpa [paschTwoReps] using h

private theorem p25RuleOfRepresentatives {H D E : List Mask}
    (h : PaschCompletion H D E) (hR : D ∈ paschTwoReps)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) : False := by
  have hr : quickRun 4 (paschPartialSeed D) (paschSlots D) 1 16 = true := by
    simpa only [hw,hv] using h.quickRow
  rcases p25TransportCases hR with rfl|rfl|rfl|rfl
  · exact p25Conflict _ hr pasch_25_u4_w1_quick_100_137
  · exact p25Conflict _ hr pasch_25_u4_w1_quick_100_140
  · exact h.profile25_u4_w1_liveActual hw hv
  · exact p25Conflict _ hr pasch_25_u4_w1_quick_73_82

theorem PaschCompletion.profile25_u4_w1 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 2)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 16) : False := by
  have hM := paschChoose_complete hSub
  rw [hLen] at hM
  have hSeed := (Bool.and_eq_true_iff.mp h.row).1
  have hD : D ∈ paschViableSeeds 4 := List.mem_filter.mpr ⟨hM,hSeed⟩
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschTwoOrbitCertified hD
  have hc := h.rename hi hs hBase hDmap hSide
  have hCounts (b : Bool) : (E.map (renameMask f)).countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  exact p25RuleOfRepresentatives hc hR ((hCounts true).trans hw) ((hCounts false).trans hv)

#print axioms PaschCompletion.profile25_u4_w1
end ShanDenseSemantics.PJ25U4W1
