import ShanDensePaschWrapper
import ShanDenseFanoMinusOrbitSemantic
import ShanDenseFanoMinusOrbitWitnessChunks


namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun seedOK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2200000 in
theorem pasch24U4W1_100_137_empty :
    quickRun 4 (paschPartialSeed [100,137]) (paschSlots [100,137]) 1 15 = false := by decide +kernel
theorem pasch24U4W1_100_137_viable :
    seedOK 4 (paschPartialSeed [100,137]) = true := by decide +kernel
theorem pasch24U4W1_in_census : (4,1,15) ∈ paschDegreeProfiles 24 := by decide +kernel
#print axioms pasch24U4W1_100_137_empty
#print axioms pasch24U4W1_100_137_viable
#print axioms pasch24U4W1_in_census
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed7382_suffix_3076 :
    let old := paschPartialSeed [73,82] ++ [3076]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p24U4W1_seed7382_suffix_3076
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W1_seed7382_suffix_3073_273 :
    let old := paschPartialSeed [73,82] ++ [3073,273]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed7382_suffix_3073_273
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W1_seed100140_suffix_3073 :
    let old := paschPartialSeed [100,140] ++ [3073]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p24U4W1_seed100140_suffix_3073
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W1_seed100140_suffix_3080 :
    let old := paschPartialSeed [100,140] ++ [3080]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p24U4W1_seed100140_suffix_3080
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W1_seed100140_suffix_3088 :
    let old := paschPartialSeed [100,140] ++ [3088]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p24U4W1_seed100140_suffix_3088
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W1_seed100140_suffix_3076_276 :
    let old := paschPartialSeed [100,140] ++ [3076,276]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100140_suffix_3076_276
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed100193_suffix_3073_265 :
    let old := paschPartialSeed [100,193] ++ [3073,265]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100193_suffix_3073_265
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed100193_suffix_3073_273 :
    let old := paschPartialSeed [100,193] ++ [3073,273]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100193_suffix_3073_273
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed100193_suffix_3080_265 :
    let old := paschPartialSeed [100,193] ++ [3080,265]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100193_suffix_3080_265
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed100193_suffix_3080_266 :
    let old := paschPartialSeed [100,193] ++ [3080,266]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100193_suffix_3080_266
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p24U4W1_seed100193_suffix_3104_416 :
    let old := paschPartialSeed [100,193] ++ [3104,416]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W1_seed100193_suffix_3104_416
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (quickRun slotFamily)
def p25old (X : List Mask) := paschPartialSeed [100,193] ++ X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem p24Near_3104_290 : quickRun 4 (p25old [3104,290]) (slotFamily (p25old [3104,290]) paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24Near_3104_290
end ShanDenseSemantics.PJ24U4W1
namespace ShanDenseSemantics.PJ24U4W1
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
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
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
private theorem p24U5_prefix_perm {E X : List Mask} (hn : E.Nodup) (hx : X.Nodup)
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



end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1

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
end ShanDenseSemantics.PJ24U4W1
namespace ShanDenseSemantics.PJ24U4W1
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


theorem PaschCompletion.no24U4W1Seed100137 {H E : List Mask}
    (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  have hr := h.quickRow
  rw [hw,hv] at hr
  exact Bool.noConfusion (hr.symm.trans pasch24U4W1_100_137_empty)

#print axioms PaschCompletion.no24U4W1Seed100137
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)
def p24W1_7382Allowed : List Mask := [8449,8450,8452,8456,8464,8480,4609,4610,4612,4616,4624,4640,3073,3074,3076,3080,3088,3104]
private def p24W1_7382Canon : List Mask := [3073,3076]

def p24W1_7382Sym (f : Label → Label) : Prop :=
  Function.Injective f ∧ Function.Surjective f ∧
  ((paschPartialSeed [73,82]).map (renameMask f)).Perm (paschPartialSeed [73,82]) ∧
  (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

private theorem p24W1_7382Pack (g : List Label) (hN : g.Nodup) (hL : g.length=14)
    (hSeed : ((paschPartialSeed [73,82]).map (renameMask (rowPerm g))).isPerm
      (paschPartialSeed [73,82]) = true)
    (hSide : (List.finRange 14).all (fun p =>
      decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true) : p24W1_7382Sym (rowPerm g) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hL hN
  exact ⟨hi,hs,List.isPerm_iff.mp hSeed,
    fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))⟩

theorem p24W1_7382Fcover {t : Mask} (ht : t ∈ p24W1_7382Allowed) :
    ∃ r ∈ p24W1_7382Canon, ∃ f : Label → Label, p24W1_7382Sym f ∧ renameMask f t = r := by
  simp only [p24W1_7382Allowed,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,4,3,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [4,3,5,1,0,2,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,4,3,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [4,3,5,1,0,2,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,4,3,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [4,3,5,1,0,2,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [3,4,5,0,1,2,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def p24W1_7382FCatalog : List Mask :=
  (paschSlots [73,82]).flatMap fun s =>
    if s.1 then s.2.filter (admissible 4 (paschPartialSeed [73,82])) else []

private theorem p24W1_7382_FCatalog_exact : p24W1_7382FCatalog = p24W1_7382Allowed := by decide +kernel

theorem PaschCompletion.p24W1_7382FirstF {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1) :
    ∃ t ∈ E, t ∈ p24W1_7382Allowed := by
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
    (P := fun side t => ∃ s ∈ paschSlots [73,82], s.1 = side ∧ t ∈ s.2)
    (fun s hs t ht => ⟨s,hs,rfl,ht⟩) z hz
  obtain ⟨slot,hs,hsSide,hsMem⟩ := hzLoc
  have hFull := h.2.2.2.2.2.2.1
  have hN := hFull.symm.nodup h.1
  have hCo := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have hadm := extension_admissible_of_full hCo (fun _ ht => hFull.mem_iff.mp ht) hN hzE
  refine ⟨z.2,hzE,?_⟩
  rw [← p24W1_7382_FCatalog_exact]
  apply List.mem_flatMap.mpr
  refine ⟨slot,hs,?_⟩
  simpa only [hsSide.trans hzT,ite_true] using List.mem_filter.mpr ⟨hsMem,hadm⟩


private theorem fits_force_any_slot {L : List Slot} {Z : List (Bool × Mask)} (h : Fits L Z) (k : Bool)
    (sat : pCount Z k (fun _ => true) = sCount L k (fun _ => true))
    {O : List Mask} (hS : (k,O) ∈ L) (hO : O ≠ []) :
    ∃ q ∈ O, (k,q) ∈ Z := by
  induction h with
  | nil => simp at hS
  | @skip L Z a hFit ih =>
    have hle := fits_count hFit k (fun _ => true)
    have bfalse : (a.1 == k && a.2.any (fun _ => true)) = false := by
      cases hT : (a.1 == k && a.2.any (fun _ => true)) with
      | false => rfl
      | true =>
        have hc : sCount (a::L) k (fun _ => true) =
            sCount L k (fun _ => true) + 1 := by
          unfold sCount
          rw [List.countP_cons,hT]
          rfl
        rw [hc] at sat
        omega
    have ht : pCount Z k (fun _ => true) = sCount L k (fun _ => true) := by
      have hDrop : sCount (a::L) k (fun _ => true) = sCount L k (fun _ => true) := by
        unfold sCount
        rw [List.countP_cons,bfalse]
        simp
      exact sat.trans hDrop
    rcases List.mem_cons.mp hS with he | hs
    · subst a
      obtain ⟨q,_,rfl⟩ := List.exists_cons_of_ne_nil hO
      simp at bfalse
    · exact ih ht hs
  | @take L Z k' opts q hq hFit ih =>
    have ho : opts.any (fun _ => true) = true := List.any_eq_true.mpr ⟨q,hq,rfl⟩
    have ht : pCount Z k (fun _ => true) = sCount L k (fun _ => true) := by
      cases k <;> cases k' <;>
        simp [pCount,sCount,ho] at sat ⊢ <;> omega
    rcases List.mem_cons.mp hS with he | hs
    · obtain ⟨hk,hopts⟩ := Prod.mk.inj he
      subst k'
      subst opts
      exact ⟨q,hq,List.mem_cons_self⟩
    · obtain ⟨t,h1,h2⟩ := ih ht hs
      exact ⟨t,h1,List.mem_cons_of_mem _ h2⟩



private def p24W1_7382RescueStock : List Slot :=
  (slotFamily (p24U5Old [73,82] [3073]) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [73,82] [3073]))))

private theorem p24W1_7382RescueCap :
    sCount p24W1_7382RescueStock false (fun _ => true) = 15 := by decide +kernel

private theorem p24W1_7382RescueSlot :
    (false,[273,529,4113,8209]) ∈ p24W1_7382RescueStock := by decide +kernel

private theorem p24W1_7382Forced {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (h3073 : 3073 ∈ E) : ∃ a ∈ E, a ∈ ([273,529,4113,8209] : List Mask) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let X : List Mask := [3073]
  have hx : X.Nodup := by decide
  have hX : X ⊆ E := by
    intro q hq
    change q ∈ ([3073] : List Mask) at hq
    exact (List.mem_singleton.mp hq).symm ▸ h3073
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [73,82] [3073] ++ Y).Perm H := by
    simpa only [p24U5Old,X,List.append_assoc] using (hPE.append_left (paschPartialSeed [73,82])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [73,82] [3073])).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [73,82] [3073]) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hold : Fits p24W1_7382RescueStock Z := hFit.filters (admissible 4 (p24U5Old [73,82] [3073])) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by decide +kernel
  rw [List.countP_append,h0,hv] at hCt
  have hY15 : Y.countP (fun t => hasTwoOn paschF t == false) = 15 := by omega
  have hSat := (hCounts false).trans (hY15.trans p24W1_7382RescueCap.symm)
  obtain ⟨q,hq,hZ⟩ := fits_force_any_slot hold false hSat p24W1_7382RescueSlot (by decide)
  have hqY := hPerm.mem_iff.mp (List.mem_map.mpr ⟨(false,q),hZ,rfl⟩)
  exact ⟨q,(List.mem_filter.mp hqY).1,hq⟩

#print axioms PaschCompletion.p24W1_7382FirstF
#print axioms p24W1_7382Fcover
#print axioms p24W1_7382Forced
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24W1_7382ColorCover {q : Mask} (hq : q ∈ ([273,529,4113,8209] : List Mask)) :
    ∃ f : Label → Label, p24W1_7382Sym f ∧ renameMask f 3073 = 3073 ∧ renameMask f q = 273 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_7382Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24W1_7382_renamed {H E : List Mask} (h : PaschCompletion H [73,82] E)
    {f : Label → Label} (hf : p24W1_7382Sym f) :
    ∃ HH EE : List Mask, PaschCompletion HH [73,82] EE ∧
      EE = E.map (renameMask f) ∧
      ∀ b : Bool, EE.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hi,hs,hSeed,hSide⟩ := hf
  refine ⟨_,_,h.renameSeed hi hs hSeed hSide,rfl,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]

private theorem p24W1_7382Finish {H E R : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E)
    (hT : R.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hF : quickRun 4 (p24U5Old [73,82] R) (slotFamily (p24U5Old [73,82] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hF)

private theorem p24W1_7382Kill3073 {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) (ht : 3073 ∈ E) : False := by
  obtain ⟨q,hq,hC⟩ := p24W1_7382Forced h hv ht
  obtain ⟨f,hSym,hF,hA⟩ := p24W1_7382ColorCover hC
  obtain ⟨HH,EE,hN,hee,hCount⟩ := p24W1_7382_renamed h hSym
  have hEE1 : (3073:Mask) ∈ EE := by
    rw [hee,← hF]
    exact List.mem_map.mpr ⟨3073,ht,rfl⟩
  have hEE2 : (273:Mask) ∈ EE := by
    rw [hee,← hA]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hSub : ([3073,273] : List Mask) ⊆ EE := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact hEE1
    · exact hEE2
  exact p24W1_7382Finish hN ((hCount true).trans hw) ((hCount false).trans hv)
    (by decide +kernel) hSub (by decide +kernel) p24U4W1_seed7382_suffix_3073_273

/-- Excludes actual completions for the one seed [73,82] in (24,4,1,15). -/
theorem PaschCompletion.no24U4W1Seed7382 {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨t,ht,hAllowed⟩ := h.p24W1_7382FirstF hw
  obtain ⟨q,hq,f,hSym,hMap⟩ := p24W1_7382Fcover hAllowed
  obtain ⟨HH,EE,hN,hee,hCount⟩ := p24W1_7382_renamed h hSym
  have hEEq : q ∈ EE := by
    rw [hee,← hMap]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hw' := (hCount true).trans hw
  have hv' := (hCount false).trans hv
  simp only [p24W1_7382Canon,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact p24W1_7382Kill3073 hN hw' hv' hEEq
  · have hSub : ([3076] : List Mask) ⊆ EE := by
      intro x hx
      have he : x = 3076 := List.mem_singleton.mp hx
      exact he.symm ▸ hEEq
    exact p24W1_7382Finish hN hw' hv' (by decide +kernel) hSub
      (by decide +kernel) p24U4W1_seed7382_suffix_3076

#print axioms PaschCompletion.no24U4W1Seed7382
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)
def p24W1_100140Allowed : List Mask := [8449,8450,8452,8456,8464,8480,4609,4610,4612,4616,4624,4640,3073,3074,3076,3080,3088,3104]
private def p24W1_100140Canon : List Mask := [3073,3076,3080,3088]

def p24W1_100140Sym (f : Label → Label) : Prop :=
  Function.Injective f ∧ Function.Surjective f ∧
  ((paschPartialSeed [100,140]).map (renameMask f)).Perm (paschPartialSeed [100,140]) ∧
  (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

private theorem p24W1_100140Pack (g : List Label) (hN : g.Nodup) (hL : g.length=14)
    (hSeed : ((paschPartialSeed [100,140]).map (renameMask (rowPerm g))).isPerm
      (paschPartialSeed [100,140]) = true)
    (hSide : (List.finRange 14).all (fun p =>
      decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true) : p24W1_100140Sym (rowPerm g) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hL hN
  exact ⟨hi,hs,List.isPerm_iff.mp hSeed,
    fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))⟩


theorem p24W1_100140Fcover {t : Mask} (ht : t ∈ p24W1_100140Allowed) :
    ∃ r ∈ p24W1_100140Canon, ∃ f : Label → Label, p24W1_100140Sym f ∧ renameMask f t = r := by
  simp only [p24W1_100140Allowed,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,5,4,3,7,6,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,5,4,3,7,6,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [1,0,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3076,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3088,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,5,4,3,7,6,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p24W1_100140FCatalog : List Mask :=
  (paschSlots [100,140]).flatMap fun s =>
    if s.1 then s.2.filter (admissible 4 (paschPartialSeed [100,140])) else []

private theorem p24W1_100140_FCatalog_exact : p24W1_100140FCatalog = p24W1_100140Allowed := by decide +kernel

theorem PaschCompletion.p24W1_100140FirstF {H E : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1) :
    ∃ t ∈ E, t ∈ p24W1_100140Allowed := by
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
    (P := fun side t => ∃ s ∈ paschSlots [100,140], s.1 = side ∧ t ∈ s.2)
    (fun s hs t ht => ⟨s,hs,rfl,ht⟩) z hz
  obtain ⟨slot,hs,hsSide,hsMem⟩ := hzLoc
  have hFull := h.2.2.2.2.2.2.1
  have hN := hFull.symm.nodup h.1
  have hCo := coherent_of_semantics h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have hadm := extension_admissible_of_full hCo (fun _ ht => hFull.mem_iff.mp ht) hN hzE
  refine ⟨z.2,hzE,?_⟩
  rw [← p24W1_100140_FCatalog_exact]
  apply List.mem_flatMap.mpr
  refine ⟨slot,hs,?_⟩
  simpa only [hsSide.trans hzT,ite_true] using List.mem_filter.mpr ⟨hsMem,hadm⟩


private def p24W1_100140RescueStock : List Slot :=
  (slotFamily (p24U5Old [100,140] [3076]) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,140] [3076]))))

private theorem p24W1_100140RescueCap :
    sCount p24W1_100140RescueStock false (fun _ => true) = 15 := by decide +kernel

private theorem p24W1_100140RescueSlot :
    (false,[276,532,4116,8212]) ∈ p24W1_100140RescueStock := by decide +kernel

private theorem p24W1_100140Forced {H E : List Mask} (h : PaschCompletion H [100,140] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (h3076 : 3076 ∈ E) : ∃ a ∈ E, a ∈ ([276,532,4116,8212] : List Mask) := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let X : List Mask := [3076]
  have hx : X.Nodup := by decide
  have hX : X ⊆ E := by
    intro q hq
    change q ∈ ([3076] : List Mask) at hq
    exact (List.mem_singleton.mp hq).symm ▸ h3076
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,140] [3076] ++ Y).Perm H := by
    simpa only [p24U5Old,X,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,140])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [100,140] [3076])).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,140] [3076]) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hold : Fits p24W1_100140RescueStock Z := hFit.filters (admissible 4 (p24U5Old [100,140] [3076])) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by decide +kernel
  rw [List.countP_append,h0,hv] at hCt
  have hY15 : Y.countP (fun t => hasTwoOn paschF t == false) = 15 := by omega
  have hSat := (hCounts false).trans (hY15.trans p24W1_100140RescueCap.symm)
  obtain ⟨q,hq,hZ⟩ := fits_force_any_slot hold false hSat p24W1_100140RescueSlot (by decide)
  have hqY := hPerm.mem_iff.mp (List.mem_map.mpr ⟨(false,q),hZ,rfl⟩)
  exact ⟨q,(List.mem_filter.mp hqY).1,hq⟩

#print axioms PaschCompletion.p24W1_100140FirstF
#print axioms p24W1_100140Fcover
#print axioms p24W1_100140Forced
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24W1_100140ColorCover {q : Mask} (hq : q ∈ ([276,532,4116,8212] : List Mask)) :
    ∃ f : Label → Label, p24W1_100140Sym f ∧ renameMask f 3076 = 3076 ∧ renameMask f q = 276 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,by decide +kernel,by decide +kernel⟩
    exact p24W1_100140Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24W1_100140_renamed {H E : List Mask} (h : PaschCompletion H [100,140] E)
    {f : Label → Label} (hf : p24W1_100140Sym f) :
    ∃ HH EE : List Mask, PaschCompletion HH [100,140] EE ∧
      EE = E.map (renameMask f) ∧
      ∀ b : Bool, EE.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hi,hs,hSeed,hSide⟩ := hf
  refine ⟨_,_,h.renameSeed hi hs hSeed hSide,rfl,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]

private theorem p24W1_100140Finish {H E R : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E)
    (hT : R.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hF : quickRun 4 (p24U5Old [100,140] R) (slotFamily (p24U5Old [100,140] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hF)

private theorem p24W1_100140Kill3076 {H E : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) (ht : 3076 ∈ E) : False := by
  obtain ⟨q,hq,hC⟩ := p24W1_100140Forced h hv ht
  obtain ⟨f,hSym,hF,hA⟩ := p24W1_100140ColorCover hC
  obtain ⟨HH,EE,hN,hee,hCount⟩ := p24W1_100140_renamed h hSym
  have hEE1 : (3076:Mask) ∈ EE := by
    rw [hee,← hF]
    exact List.mem_map.mpr ⟨3076,ht,rfl⟩
  have hEE2 : (276:Mask) ∈ EE := by
    rw [hee,← hA]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hSub : ([3076,276] : List Mask) ⊆ EE := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact hEE1
    · exact hEE2
  exact p24W1_100140Finish hN ((hCount true).trans hw) ((hCount false).trans hv)
    (by decide +kernel) hSub (by decide +kernel) p24U4W1_seed100140_suffix_3076_276


/-- Actual exclusion for seed [100,140] in the signed (24,4,1,15) row. -/
theorem PaschCompletion.no24U4W1Seed100140 {H E : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨t,ht,hAllowed⟩ := h.p24W1_100140FirstF hw
  obtain ⟨q,hq,f,hSym,hMap⟩ := p24W1_100140Fcover hAllowed
  obtain ⟨HH,EE,hN,hee,hCount⟩ := p24W1_100140_renamed h hSym
  have hEEq : q ∈ EE := by
    rw [hee,← hMap]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hw' := (hCount true).trans hw
  have hv' := (hCount false).trans hv
  have hSub : ([q] : List Mask) ⊆ EE := by
    intro x hx
    exact (List.mem_singleton.mp hx).symm ▸ hEEq
  simp only [p24W1_100140Canon,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact p24W1_100140Finish hN hw' hv' (by decide +kernel) hSub
      (by decide +kernel) p24U4W1_seed100140_suffix_3073
  · exact p24W1_100140Kill3076 hN hw' hv' hEEq
  · exact p24W1_100140Finish hN hw' hv' (by decide +kernel) hSub
      (by decide +kernel) p24U4W1_seed100140_suffix_3080
  · exact p24W1_100140Finish hN hw' hv' (by decide +kernel) hSub
      (by decide +kernel) p24U4W1_seed100140_suffix_3088

#print axioms PaschCompletion.no24U4W1Seed100140
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)
def p24W1_100193Allowed : List Mask := [8449,8456,8464,8480,4609,4616,4624,4640,3073,3080,3088,3104]
private def p24W1_100193Canon : List Mask := [3073,3080,3104]

def p24W1_100193Sym (f : Label → Label) : Prop :=
  Function.Injective f ∧ Function.Surjective f ∧
  ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
  (∀ p : Label, (f p).val < 8 ↔ p.val < 8)

private theorem p24W1_100193Pack (g : List Label) (hN : g.Nodup) (hL : g.length=14)
    (hSeed : ((paschPartialSeed [100,193]).map (renameMask (rowPerm g))).isPerm
      (paschPartialSeed [100,193]) = true)
    (hSide : (List.finRange 14).all (fun p =>
      decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true) : p24W1_100193Sym (rowPerm g) := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hL hN
  exact ⟨hi,hs,List.isPerm_iff.mp hSeed,
    fun p => of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))⟩



theorem p24W1_100193Fcover {t : Mask} (ht : t ∈ p24W1_100193Allowed) :
    ∃ r ∈ p24W1_100193Canon, ∃ f : Label → Label, p24W1_100193Sym f ∧ renameMask f t = r := by
  simp only [p24W1_100193Allowed,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,4,3,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,10,8,9,12,13,11],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,4,3,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,10,9,12,11,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3073,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3080,by decide +kernel,rowPerm [0,1,2,4,3,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨3104,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,by decide +kernel⟩
    exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p24W1_100193FCatalog : List Mask :=
  (paschSlots [100,193]).flatMap fun s =>
    if s.1 then s.2.filter (admissible 4 (paschPartialSeed [100,193])) else []

private theorem p24W1_100193_FCatalog_exact : p24W1_100193FCatalog = p24W1_100193Allowed := by decide +kernel

theorem PaschCompletion.p24W1_100193FirstF {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1) :
    ∃ t ∈ E, t ∈ p24W1_100193Allowed := by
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
  rw [← p24W1_100193_FCatalog_exact]
  apply List.mem_flatMap.mpr
  refine ⟨slot,hs,?_⟩
  simpa only [hsSide.trans hzT,ite_true] using List.mem_filter.mpr ⟨hsMem,hadm⟩



def p24W1_100193Stock (r : Mask) : List Slot :=
  (slotFamily (p24U5Old [100,193] [r]) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,193] [r]))))

def p24W1_100193Ban (r : Mask) : List Mask :=
  if r=3073 then [265,521,4105,8201,273,529,4113,8209] else
  if r=3080 then [265,521,4105,8201,266,522,4106,8202] else [290,546,4130,8226,416,672,4256,8352]

def p24W1_100193AReps (r : Mask) : List Mask :=
  if r=3073 then [265,273] else if r=3080 then [265,266] else [290,416]

private theorem p24W1_100193TwoSlotCap {r : Mask} (h : r ∈ p24W1_100193Canon) :
    sCount ((p24W1_100193Stock r).map (fun (k,o) => (k,o.filter fun t => !(p24W1_100193Ban r).contains t)))
      false (fun _ => true) = 14 := by
  simp only [p24W1_100193Canon,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

private theorem p24W1_100193TwoSlots {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    {r : Mask} (hR : r ∈ E) (hQ : r ∈ p24W1_100193Canon) (hTag : hasTwoOn paschF r = true) :
    ∃ a ∈ E, a ∈ p24W1_100193Ban r := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let X : List Mask := [r]
  have hx : X.Nodup := by simp [X]
  have hX : X ⊆ E := by
    intro q hq
    change q ∈ ([r] : List Mask) at hq
    exact (List.mem_singleton.mp hq).symm ▸ hR
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,193] [r] ++ Y).Perm H := by
    simpa only [p24U5Old,X,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,193])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [100,193] [r])).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,193] [r]) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p24W1_100193Stock r) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,193] [r])) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by simp [X,hTag]
  rw [List.countP_append,h0,hv] at hCt
  have hY15 : Y.countP (fun t => hasTwoOn paschF t == false) = 15 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p24W1_100193Ban r
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p24W1_100193Ban r).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p24W1_100193Ban r := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p24W1_100193Ban r).contains t) hClean)
      false (fun _ => true)
    rw [p24W1_100193TwoSlotCap hQ,hCounts false,hY15] at hCount
    omega


private theorem p24W1_100193ColorCover {r a : Mask}
    (hr : r ∈ p24W1_100193Canon) (ha : a ∈ p24W1_100193Ban r) :
    ∃ t ∈ p24W1_100193AReps r, ∃ f : Label → Label, p24W1_100193Sym f ∧
      renameMask f r = r ∧ renameMask f a = t := by
  simp only [p24W1_100193Canon,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · change a ∈ ([265,521,4105,8201,273,529,4113,8209] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([265,521,4105,8201,266,522,4106,8202] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([290,546,4130,8226,416,672,4256,8352] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨290,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨416,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨416,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,8,10,11,13,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨416,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,9,13,11,10,8,12],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨416,by decide +kernel,rowPerm [0,1,2,3,4,5,6,7,13,9,11,10,12,8],?_,
        by decide +kernel,by decide +kernel⟩
      exact p24W1_100193Pack _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24W1_100193_renamed {H E : List Mask} (h : PaschCompletion H [100,193] E)
    {f : Label → Label} (hf : p24W1_100193Sym f) :
    ∃ HH EE : List Mask, PaschCompletion HH [100,193] EE ∧
      EE = E.map (renameMask f) ∧
      ∀ b : Bool, EE.countP (fun t => hasTwoOn paschF t == b) =
        E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hi,hs,hSeed,hSide⟩ := hf
  refine ⟨_,_,h.renameSeed hi hs hSeed hSide,rfl,?_⟩
  intro b
  simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]

private theorem p24W1_100193Finish {H E R : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E)
    (hT : R.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hF : quickRun 4 (p24U5Old [100,193] R) (slotFamily (p24U5Old [100,193] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hF)


/-- Reuses the earlier exact (24,4,1,15) certificate at this same physical prefix. -/
theorem PaschCompletion.no24NearPrefix3104_290 {H E : List Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hF : 3104 ∈ E) (hA : 290 ∈ E) : False := by
  have hSub : ([3104,290] : List Mask) ⊆ E := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact hF
    · exact hA
  exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel) p24Near_3104_290

private theorem p24W1_100193_pairClose {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    {r a : Mask} (hr : r ∈ E) (ha : a ∈ E)
    (hQ : r ∈ p24W1_100193Canon) (hA : a ∈ p24W1_100193AReps r) : False := by
  have hSub : ([r,a] : List Mask) ⊆ E := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact hr
    · exact ha
  simp only [p24W1_100193Canon,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl
  · change a ∈ ([265,273] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W1_seed100193_suffix_3073_265
    · exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W1_seed100193_suffix_3073_273
  · change a ∈ ([265,266] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W1_seed100193_suffix_3080_265
    · exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W1_seed100193_suffix_3080_266
  · change a ∈ ([290,416] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact h.no24NearPrefix3104_290 hw hv hr ha
    · exact p24W1_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W1_seed100193_suffix_3104_416

private theorem p24W1_100193KillF {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    {r : Mask} (hR : r ∈ E) (hQ : r ∈ p24W1_100193Canon) : False := by
  have hTag := List.all_eq_true.mp
    (show p24W1_100193Canon.all (hasTwoOn paschF) = true from by decide +kernel) r hQ
  obtain ⟨a,ha,hBan⟩ := p24W1_100193TwoSlots h hv hR hQ hTag
  obtain ⟨was,hWas,f,hSym,hF,hA⟩ := p24W1_100193ColorCover hQ hBan
  obtain ⟨HH,EE,hNew,hee,hCount⟩ := p24W1_100193_renamed h hSym
  have hEE1 : r ∈ EE := by
    rw [hee,← hF]
    exact List.mem_map.mpr ⟨r,hR,rfl⟩
  have hEE2 : was ∈ EE := by
    rw [hee,← hA]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  exact p24W1_100193_pairClose hNew ((hCount true).trans hw) ((hCount false).trans hv)
    hEE1 hEE2 hQ hWas

theorem PaschCompletion.no24U4W1Seed100193 {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨t,ht,hAllowed⟩ := h.p24W1_100193FirstF hw
  obtain ⟨q,hq,f,hSym,hMap⟩ := p24W1_100193Fcover hAllowed
  obtain ⟨HH,EE,hNew,hee,hCount⟩ := p24W1_100193_renamed h hSym
  have hEEq : q ∈ EE := by
    rw [hee,← hMap]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  exact p24W1_100193KillF hNew ((hCount true).trans hw) ((hCount false).trans hv) hEEq hq

#print axioms p24W1_100193Fcover
#print axioms p24W1_100193TwoSlots
#print axioms PaschCompletion.no24U4W1Seed100193
end ShanDenseSemantics.PJ24U4W1

namespace ShanDenseSemantics.PJ24U4W1
open ShanDenseSearch (seedOK)
private theorem p24W1AllSeedCases {D : List Mask} (h : D ∈ paschTwoReps) :
    D = [100,137] ∨ D = [100,140] ∨ D = [100,193] ∨ D = [73,82] := by
  simpa [paschTwoReps] using h

/-- Physical exclusion of the signed Pasch profile (m,u,w,v)=(24,4,1,15). -/
theorem PaschCompletion.profile24_u4_w1 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 2)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  have hM := paschChoose_complete hSub
  rw [hLen] at hM
  have hSeed : seedOK 4 (paschPartialSeed D) = true := (Bool.and_eq_true_iff.mp h.row).1
  have hD : D ∈ paschViableSeeds 4 := List.mem_filter.mpr ⟨hM,hSeed⟩
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := paschTwoOrbitCertified hD
  have hActual := h.rename hi hs hBase hDmap hSide
  have hCounts (b : Bool) : (E.map (renameMask f)).countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  have hw' := (hCounts true).trans hw
  have hv' := (hCounts false).trans hv
  rcases p24W1AllSeedCases hR with rfl|rfl|rfl|rfl
  · exact hActual.no24U4W1Seed100137 hw' hv'
  · exact hActual.no24U4W1Seed100140 hw' hv'
  · exact hActual.no24U4W1Seed100193 hw' hv'
  · exact hActual.no24U4W1Seed7382 hw' hv'

#print axioms PaschCompletion.profile24_u4_w1
end ShanDenseSemantics.PJ24U4W1
