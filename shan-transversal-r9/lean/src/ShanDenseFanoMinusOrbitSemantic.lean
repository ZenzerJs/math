import ShanDenseFanoMinusOrbitDefs

namespace ShanDenseSearch

theorem fits_filter_kind {L : List Slot} {Z : List (Bool × Mask)} (h : Fits L Z) (p : Bool → Bool) :
    Fits (L.filter (fun s => p s.1)) (Z.filter (fun z => p z.1)) := by
  induction h with
  | nil => exact .nil
  | skip a _ ih =>
      cases hp : p a.1 with
      | false => simpa [List.filter_cons,hp] using ih
      | true => simpa [List.filter_cons,hp] using Fits.skip a ih
  | take k o t ht _ ih =>
      cases hp : p k with
      | false => simpa [List.filter_cons,hp] using ih
      | true => simpa [List.filter_cons,hp] using Fits.take k o t ht ih

end ShanDenseSearch

namespace ShanDenseSemantics
namespace FanoMinus
open ShanDenseSearch

theorem prefixGrow_zero (L : List Slot) (D : List Mask) : prefixGrow L 0 D = [D] := by
  cases L <;> rfl

theorem prefixGrow_covered {cap : Nat} {H : List Mask} (coh : Coherent cap H)
    {L : List Slot} {Z : List (Bool × Mask)} (hFit : Fits L Z) (D : List Mask)
    (hM : D ++ Z.map Prod.snd ⊆ H) (hN : (D ++ Z.map Prod.snd).Nodup) :
    D ++ Z.map Prod.snd ∈ prefixGrow L Z.length D := by
  induction hFit generalizing D with
  | nil => simp [prefixGrow]
  | @skip L Z a hF ih =>
      obtain ⟨k,o⟩ := a
      have h := ih D hM hN
      cases hZ : Z with
      | nil => simp [prefixGrow_zero]
      | cons z Z' =>
          rw [List.length_cons,prefixGrow]
          exact List.mem_append_left _ (by simpa only [hZ,List.length_cons] using h)
  | @take L Z k o t ht hF ih =>
      have mT : t ∈ ((k,t)::Z).map Prod.snd := by simp
      have hOK := (Bool.and_eq_true_iff.mp (extension_admissible_of_full coh (fun _ h => hM h) hN mT)).1
      have hNext : (D ++ [t]) ++ Z.map Prod.snd ∈ prefixGrow L Z.length (D ++ [t]) := by
        apply ih
        · simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hM
        · simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hN
      rw [List.length_cons,prefixGrow]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨ht,hOK⟩,
        by simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hNext⟩

theorem hasTwoOnF_distinct {t : Mask} : hasTwoOn FLabels t=true ↔
    ∃ p q : Label, 7 ≤ p.val ∧ 7 ≤ q.val ∧ p ≠ q ∧ bit t p ∧ bit t q := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,hij,hiT,hjT⟩ := hasTwoOn_true.mp h
    have hiF := FLabels_mem.mp hi
    have hjF := FLabels_mem.mp hj
    exact ⟨⟨i,hiF.2⟩,⟨j,hjF.2⟩,hiF.1,hjF.1,
      fun h => Nat.ne_of_lt hij (congrArg Fin.val h),hiT,hjT⟩
  · rintro ⟨p,q,hp,hq,hneq,hpT,hqT⟩
    have hne : p.val≠q.val := fun he => hneq (Fin.ext he)
    apply hasTwoOn_true.mpr
    by_cases h : p.val < q.val
    · exact ⟨p.val,FLabels_mem.mpr ⟨hp,p.isLt⟩,q.val,FLabels_mem.mpr ⟨hq,q.isLt⟩,h,hpT,hqT⟩
    · exact ⟨q.val,FLabels_mem.mpr ⟨hq,q.isLt⟩,p.val,FLabels_mem.mpr ⟨hp,p.isLt⟩,by omega,hqT,hpT⟩

theorem rename_hasTwoOnF {f : Label → Label} (hi : Function.Injective f) (hs : Function.Surjective f)
    (hSide : ∀ p : Label, (f p).val<7 ↔ p.val<7) (t : Mask) :
    hasTwoOn FLabels (renameMask f t) = hasTwoOn FLabels t := by
  apply Bool.eq_iff_iff.mpr
  rw [hasTwoOnF_distinct,hasTwoOnF_distinct]
  constructor
  · rintro ⟨x,y,hx,hy,hne,hxT,hyT⟩
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    have hp : 7 ≤ p.val := by
      have hh := (hSide p).mpr
      omega
    have hq : 7 ≤ q.val := by
      have hh := (hSide q).mpr
      omega
    exact ⟨p,q,hp,hq,fun h => hne (congrArg f h),(bit_rename_at hi).mp hxT,(bit_rename_at hi).mp hyT⟩
  · rintro ⟨p,q,hp,hq,hne,hpT,hqT⟩
    have hp' : 7 ≤ (f p).val := by have hh := (hSide p).mp; omega
    have hq' : 7 ≤ (f q).val := by have hh := (hSide q).mp; omega
    exact ⟨f p,f q,hp',hq',fun h => hne (hi h),(bit_rename_at hi).mpr hpT,(bit_rename_at hi).mpr hqT⟩


end FanoMinus
end ShanDenseSemantics

namespace ShanDenseSemantics
namespace FanoMinus
open ShanDenseSearch

def orbitSix (m u w : Nat) : Bool :=
  (reps6 u w).any (fun B =>
    let old := sixSeed u ++ B
    let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
    turboRun 6 old A 0 (m-6-u-w))

theorem orbitSix_of_fits {H : List Mask} {Z : List (Bool × Mask)} {m u w : Nat}
    (hOrbit : OrbitCover)
    (hProfile : (u=2∧w=1) ∨ (u=2∧w=2) ∨ (u=2∧w=3) ∨ (u=3∧w=3))
    (hFit : Fits (slotFamily (sixSeed u) ALabels FLabels) Z)
    (hP : (sixSeed u ++ Z.map Prod.snd).Perm H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hno : ¬HasFour H) (hcap : RemainderBound 6 H)
    (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ sixSeed u)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ sixSeed u)
    (hF : pCount Z true (fun _ => true)=w) (hA : pCount Z false (fun _ => true)=m-6-u-w) :
    orbitSix m u w = true := by
  let FZ := Z.filter Prod.fst
  let AZ := Z.filter (fun a => !a.1)
  let W := FZ.map Prod.snd
  let X := AZ.map Prod.snd
  have hZX : (W++X).Perm (Z.map Prod.snd) := by
    simpa only [W,X,FZ,AZ,List.map_append] using (List.filter_append_perm Prod.fst Z).map Prod.snd
  have hFull : ((sixSeed u ++ W)++X).Perm H := by
    simpa only [List.append_assoc] using (hZX.append_left (sixSeed u)).trans hP
  have hFullN := hFull.symm.nodup hn
  obtain ⟨hSWN,_,_⟩ := List.nodup_append.mp hFullN
  have hWN : W.Nodup := (List.nodup_append.mp hSWN).2.1
  have hWF : W ⊆ H := fun t ht => hFull.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _ ht))
  have hFitF : Fits (prefixSlots u) FZ := fits_filter_kind hFit id
  have hWL : FZ.length=w := by
    simp only [FZ,← List.countP_eq_length_filter]
    simpa [pCount] using hF
  have hXL : X.length=m-6-u-w := by
    simp only [X,AZ,List.length_map,← List.countP_eq_length_filter]
    have hh : Z.countP (fun z => !z.1) = pCount Z false (fun _ => true) := by
      apply List.countP_congr
      intro x _
      cases x.1 <;> simp
    exact hh.trans hA
  have coh := coherent_of_semantics htr hl hno hcap
  have hPrefix := prefixGrow_covered coh hFitF [] hWF hWN
  change W ∈ prefixGrow (prefixSlots u) FZ.length [] at hPrefix
  rw [hWL] at hPrefix
  obtain ⟨B,hB,g,hgi,hgs,hSeedMap,hWMap,hSide⟩ := hOrbit hPrefix hProfile
  let HH := H.map (renameMask g)
  let X' := X.map (renameMask g)
  let old := sixSeed u ++ B
  have hRename := hFull.map (renameMask g)
  simp only [List.map_append] at hRename
  change (((sixSeed u).map (renameMask g) ++ W.map (renameMask g)) ++ X').Perm HH at hRename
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
  have hTA : pCount T false (fun _ => true)=m-6-u-w := by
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

#print axioms orbitSix_of_fits
end FanoMinus
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoMinus
open ShanDenseSearch

def orbitASlots (old : List Mask) : List Slot :=
  (slotFamily old ALabels FLabels).filter (fun s => !s.1)

def orbFront (m u w i depth : Nat) : List CutState :=
  match (reps6 u w)[i]? with
  | none => []
  | some B =>
    let old := sixSeed u ++ B
    turboLeaves 6 depth old (orbitASlots old) 0 (m-6-u-w)

theorem orbitSix_from_fronts {m u w : Nat} (depth : Nat → Nat)
    (h : ∀ i < (reps6 u w).length, (orbFront m u w i (depth i)).any (turboEval 6) = false) :
    orbitSix m u w = false := by
  unfold orbitSix
  apply List.any_eq_false.mpr
  intro B hB hRun
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hB
  have hGet : (reps6 u w)[i]? = some B := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
  have hh := h i hi
  unfold orbFront at hh
  rw [hGet,turboLeaves_eval] at hh
  change turboRun 6 (sixSeed u ++ B) (orbitASlots (sixSeed u ++ B)) 0 (m-6-u-w) = true at hRun
  rw [hRun] at hh
  contradiction

#print axioms orbitSix_from_fronts
end FanoMinus
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoMinus
open ShanDenseSearch
def OrbitSixRowsChecked : Prop := ∀ t ∈ sixRowsToCheck, orbitSix t.1 t.2.1 t.2.2 = false
theorem orbit_normalized_six_row_true {H E : List Mask} {s m u : Nat}
    (hOrbit : OrbitCover) (hmSizes : m=24 ∨ m=25) (hs : s=6) (hm : H.length = m) (hu₁ : 2 ≤ u) (hu₂ : u ≤ 5)
    (hperm : (seed s u ++ E).Perm H)
    (hn : H.Nodup) (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound s H) (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed s u)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed s u) :
    ∃ w, (u,w) ∈ normalizedProfiles s m ∧ orbitSix m u w = true := by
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
  · have hZP := (hPermZ.append_left (seed s u)).trans hperm
    subst s
    have hProfile : (u=2∧w=1) ∨ (u=2∧w=2) ∨ (u=2∧w=3) ∨ (u=3∧w=3) := by omega
    have hFC : pCount Z true (fun _ => true) = w := hcnt true
    have hAC : pCount Z false (fun _ => true) = m-6-u-w := (hcnt false).trans hv
    exact orbitSix_of_fits hOrbit hProfile hFit hZP hn htr hl hno hcap hdeg hPureA hPureF hFC hAC


theorem orbit_literal_six_row {H : List Mask} {s m : Nat} (hOrbit : OrbitCover) (hmSizes : m=24 ∨ m=25) (hs : s=6)
    (hm : H.length=m) (hA : (7 : Mask) ∈ H) (hB : (56 : Mask) ∈ H)
    (hBase : (residue H 7 56).Perm (base s)) (hn : H.Nodup) (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hno : ¬HasFour H) (hcap : RemainderBound s H) (hDeg : MinDegree H) :
    ∃ u w, (u,w) ∈ normalizedProfiles s m ∧ orbitSix m u w = true := by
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
  obtain ⟨w,hw,hr⟩ := orbit_normalized_six_row_true hOrbit hmSizes hs hHHm hu₁ hu₂ hEH hHHN hHHtr
    (rename_linear hf hl) (rename_noFour hf (fun t ht => (htr t ht).1) hno)
    hCap (rename_minDegree hf hf' hDeg) hPureA hPureF
  exact ⟨u,w,hw,hr⟩


theorem orbit_actual_six_row {H : List Mask} {a b : Mask} {s m : Nat}
    (hOrbit : OrbitCover) (hmSizes : m=24 ∨ m=25) (hs : s=6) (hm : H.length = m) (hLen : (residue H a b).length = s)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hcap : RemainderBound s H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    ∃ u w, (u,w) ∈ normalizedProfiles s m ∧ orbitSix m u w = true := by
  classical
  have hsz : (residue H a b).length = 5 ∨ (residue H a b).length = 6 := hLen ▸ Or.inr hs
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
  exact orbit_literal_six_row hOrbit hmSizes hs hHHm hHH7 hHH56 hP (rename_nodup hgi (fun t ht => (htr t ht).1) hN)
    hHHtr (rename_linear hgi hl) (rename_noFour hgi (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hgi (fun t ht => (htr t ht).1) hcap) (rename_minDegree hgi hgs hdeg)


theorem no_six_if_orbitrows {H : List Mask} {a b : Mask} (hOrbit : OrbitCover) (rows : OrbitSixRowsChecked)
    (hm : H.length = 24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hcap : RemainderBound 6 H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) : (residue H a b).length ≠ 6 := by
  intro he
  obtain ⟨u,w,hmw,hr⟩ := orbit_actual_six_row hOrbit hm rfl rfl he htr hl hN hno hcap hdeg ha hb hab
  have hm24 : H.length ∈ ([24,25] : List Nat) := by simpa using hm
  have hx : (H.length,u,w) ∈ sixRowsToCheck := by
    rw [← exact_six_rows]
    exact List.mem_flatMap.mpr ⟨H.length,hm24,List.mem_map.mpr ⟨(u,w),hmw,rfl⟩⟩
  have hF := rows (H.length,u,w) hx
  change orbitSix H.length u w = false at hF
  rw [hr] at hF
  contradiction


#print axioms orbit_actual_six_row
#print axioms no_six_if_orbitrows
end FanoMinus
end ShanDenseSemantics
