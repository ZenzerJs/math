import SharedPhysCore
namespace ShanDenseSearch.Historical2537
open ShanDenseSemantics Fano13 Fano12 Fano2426Compact SharedPhysical22
open Fano2423Orbit (decode validMap_sound)
set_option maxRecDepth 16000
set_option maxHeartbeats 0
structure Actual (G : List Mask) : Prop where
  tr : ∀ t ∈ G, triple t
  lin : Linear G
  no4 : ¬ HasFour G
  rem : RemainderBound 4 G
  seed_in : Fano2423Orbit.seed ⊆ G

private theorem actual_rename {n : Nat} {G : List Mask} (h : Actual G) (ok : moveOK n = true) :
    Actual (G.map (ren n)) := by
  unfold moveOK at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hi,_,_,hseed⟩ := validMap_sound ok.1.1
  have b (t : Mask) (ht : t ∈ G) := (h.tr t ht).1
  refine ⟨?_, rename_linear hi h.lin, rename_noFour hi b h.no4, rename_remainderBound hi b h.rem, ?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (h.tr a ha)
  · intro t ht
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (hseed.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨a,h.seed_in ha,eq⟩
private theorem transport_side {n : Nat} {opts : Mask → List Mask} {L pool R H : List Mask}
    (ok : pool.all (fun a => ((opts a).map (ren n)).isPerm (opts (ren n a))) = true)
    (hL : L ⊆ pool) (hp : (L.map (ren n)).Perm R)
    (hits : ∀ a ∈ L, ∃ t ∈ opts a, t ∈ H) :
    ∀ b ∈ R, ∃ t ∈ opts b, t ∈ H.map (ren n) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr hb)
  obtain ⟨t,ht,htH⟩ := hits a ha
  refine ⟨ren n t,?_,List.mem_map.mpr ⟨t,htH,rfl⟩⟩
  exact (List.isPerm_iff.mp (List.all_eq_true.mp ok a (hL ha))).mem_iff.mp
    (List.mem_map.mpr ⟨t,ht,rfl⟩)

private theorem actual_transport {n : Nat} {H B A C Q : List Mask}
    (h : Actual H) (hn : moveOK n = true)
    (hb : B ⊆ fAxes) (ha : A ⊆ aAxes)
    (pb : (B.map (ren n)).Perm C) (pa : (A.map (ren n)).Perm Q)
    (hits : Hits B A H) :
    Actual (H.map (ren n)) ∧ Hits C Q (H.map (ren n)) := by
  have act := actual_rename h hn
  unfold moveOK at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨hn,hF⟩,hA⟩ := hn
  exact ⟨act,
    transport_side hF hb pb hits.1, transport_side hA ha pa hits.2⟩

theorem transfer_actual {R S H : List Mask} {T : List AxisPair} (p : Pick)
    (row : Actual H) (hit : Hits R S H)
    (hR : R ⊆ fAxes) (hS : S ⊆ aAxes) (tF : ∀ z ∈ T, z.1 ⊆ fAxes)
    (off : ∀ z ∈ T, DomainExcluded z.1 z.2) (ok : validShared T (R,S) p = true) : False := by
  unfold validShared at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cf,ca,bf,ba,bt,epf,epa⟩ := ok
  let nf := fMaps[p.fMap]
  let na := AM[p.aMap]
  let z := T[p.target]
  have hz : z ∈ T := List.getElem_mem bt
  have fp : (p.subF.map (ren nf)).Perm z.1 := by
    apply List.isPerm_iff.mp
    simpa [nf,z,Array.getElem?_eq_getElem bf,List.getElem?_eq_getElem bt] using epf
  have ap : (p.subA.map (ren na)).Perm z.2 := by
    apply List.isPerm_iff.mp
    simpa [na,z,Array.getElem?_eq_getElem ba,List.getElem?_eq_getElem bt] using epa
  have fn : moveOK nf = true ∧ fixOK aAxes nf = true := by
    have hm : nf ∈ fMaps.toList := by
      exact Array.getElem_mem_toList bf
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp Fmoves nf hm)
  have an : moveOK na = true ∧ fixOK fAxes na = true := by
    have hm : na ∈ AM.toList := by
      exact Array.getElem_mem_toList ba
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp Amoves na hm)
  have sf : p.subF ⊆ R := fun b hb => List.contains_iff_mem.mp (List.all_eq_true.mp cf b hb)
  have sa : p.subA ⊆ S := fun b hb => List.contains_iff_mem.mp (List.all_eq_true.mp ca b hb)
  have sy : p.subA ⊆ aAxes := sa.trans hS
  have ap0 : (p.subA.map (ren nf)).Perm p.subA := by rw [map_fixed fn.2 sy]
  have op : Hits p.subF p.subA H :=
    ⟨fun b hb => hit.1 b (sf hb),fun b hb => hit.2 b (sa hb)⟩
  obtain ⟨h1,hit1⟩ := actual_transport row fn.1 (sf.trans hR) sy fp ap0 op
  have zx : z.1 ⊆ fAxes := tF z hz
  have fp1 : (z.1.map (ren na)).Perm z.1 := by rw [map_fixed an.2 zx]
  obtain ⟨h2,hit2⟩ := actual_transport h1 an.1 zx sy fp1 ap hit1
  exact off z hz (coherent_of_semantics h2.tr h2.lin h2.no4 h2.rem)
    h2.seed_in hit2

theorem roster_actual {T : List AxisPair} {entries : List PlanEntry}
    (checked : entries.all (testEntry T) = true)
    (tf : ∀ z ∈ T, z.1 ⊆ fAxes)
    (off : ∀ z ∈ T, DomainExcluded z.1 z.2)
    {H R S : List Mask} (h : Actual H)
    (hb : R ⊆ fAxes) (ha : S ⊆ aAxes) (hit : Hits R S H)
    (mem : (R,S) ∈ entries.map Prod.fst) : False := by
  obtain ⟨⟨xy,p⟩,hxy,eq⟩ := List.mem_map.mp mem
  change xy = (R,S) at eq
  subst xy
  exact transfer_actual p h hit hb ha tf off (List.all_eq_true.mp checked _ hxy)
def seed3 := aSeed 3 ++ fanoSeed
def slots3 := slotFamily seed3 ALabels FLabels
def axesA3 : List Mask := [17,33,10,18,34,66,12,20,36,68,80,96]
def parts3 (m w : Nat) := (splitF slots3 w).flatMap fun P => FanoU2TwoSided.splitA P (m-4-3-w)
def doms (L : List Slot) : Array (List Mask) := (L.map Prod.snd).toArray
open FanoU2TwoSided (splitA swapSlot fits_splitA splitF_shape splitA_shape fit_hits)
private theorem count_partition (Z : List (Bool × Mask)) :
    pCount Z true (fun _ => true) + pCount Z false (fun _ => true) = Z.length := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨b,t⟩ := a
    cases b <;> simp [pCount] at * <;> omega

private theorem tag_partition (L : List Slot) :
    L.countP Prod.fst + L.countP (fun a => !a.1) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨b,t⟩ := a
    cases b <;> simp at * <;> omega

theorem physical_part3 {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 3 w H E) :
    ∃ P ∈ parts3 m w, Coherent 4 H ∧ seed3.Nodup ∧ seed3 ⊆ H ∧
      ∀ (d : Nat) opts, (doms P)[d]? = some opts → ∃ t ∈ opts,t ∈ H := by
  have hb : (seed3 ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hb
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed3 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed3 := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have cf : pCount Z true (fun _ => true) = w := (hcnt true).trans h.countF
  have ca : pCount Z false (fun _ => true) = m - 4 - 3 - w := (hcnt false).trans h.countA
  obtain ⟨F,hF,ff⟩ := fits_splitF hfit
  rw [cf] at hF
  change F ∈ splitF slots3 w at hF
  obtain ⟨P,hP,fit⟩ := fits_splitA ff
  rw [ca] at hP
  have ff := (splitF_shape hF).1
  obtain ⟨ac,fc⟩ := splitA_shape hP
  have z := count_partition Z
  have p := tag_partition P
  have len : Z.length = P.length := by omega
  refine ⟨P,List.mem_flatMap.mpr ⟨F,hF,hP⟩,
    coherent_of_semantics h.triples h.linear h.noFour h.residue,hsN,hs,?_⟩
  intro d opts hd
  have hm : opts ∈ P.map Prod.snd := by
    obtain ⟨i,hi⟩ := Array.getElem?_eq_some_iff.mp hd
    rw [← hi]; exact List.getElem_mem (l := P.map Prod.snd) (n := d) i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,ht,hZ⟩ := fit_hits fit len a ha
  exact ⟨t,ht,he (hperm.mem_iff.mp (List.mem_map.mpr ⟨(a.1,t),hZ,rfl⟩))⟩

theorem slots3_eq : slots3 = fAxes.map tagF ++ axesA3.map tagA := by decide +kernel

theorem parts_factor3 (m w : Nat) :
    parts3 m w =
      (choose w fAxes).flatMap fun B =>
        (choose (m - 4 - 3 - w) axesA3).map fun A => B.map tagF ++ A.map tagA := by
  have h1 := split_front optsF fAxes (axesA3.map tagA)
    (by intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl) w
  have h2 (B : List Mask) : splitA (B.map tagF ++ axesA3.map tagA) (m-4-3-w) =
      (choose (m-4-3-w) axesA3).map (fun A => B.map tagF ++ A.map tagA) := by
    unfold splitA
    simp only [List.map_append,List.map_map,Function.comp_def,tagF,tagA,swapSlot,Bool.not_true,Bool.not_false]
    rw [split_tail optsA axesA3 (B.map fun x => (false,optsF x)) (by simp)]
    simp only [Function.comp_def,swapSlot,List.map_map,List.map_append,Bool.not_false,Bool.not_true]
    rfl
  unfold parts3
  rw [slots3_eq]
  change (splitF (fAxes.map (fun a => (true,optsF a)) ++ axesA3.map tagA) w).flatMap _ = _
  rw [h1,List.flatMap_map]
  change (choose w fAxes).flatMap (fun B => splitA (B.map tagF ++ axesA3.map tagA) (m-4-3-w)) = _
  simp only [h2]

theorem physical_chosen3 {m w q a : Nat} {H E : List Mask} (h : FanoSemanticRow m 3 w H E)
    (hs : m - 4 - 3 - w = a) (hq : q ≤ w) :
    ∃ B ∈ choose q fAxes, ∃ A ∈ choose a axesA3, Hits B A H := by
  obtain ⟨P,hP,_,_,_,hit⟩ := physical_part3 h
  rw [parts_factor3,hs] at hP
  obtain ⟨C,hC,hA⟩ := List.mem_flatMap.mp hP
  obtain ⟨A,hAm,rfl⟩ := List.mem_map.mp hA
  have optHits (z : Slot) (hz : z ∈ C.map tagF ++ A.map tagA) :
      ∃ t ∈ z.2, t ∈ H := by
    obtain ⟨d,hd⟩ := List.getElem?_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩ :
      z.2 ∈ (C.map tagF ++ A.map tagA).map Prod.snd)
    exact hit d z.2 (by simpa [doms] using hd)
  let B := C.take q
  have bt : B.Sublist C := List.take_sublist ..
  have hC' := choose_spec.mp hC
  have hb : B ∈ choose q fAxes := choose_spec.mpr ⟨bt.trans hC'.1, by simp [B,hC'.2,Nat.min_eq_left hq]⟩
  refine ⟨B,hb,A,hAm,?_,?_⟩
  · intro b hm
    exact optHits (tagF b) (List.mem_append_left _ (List.mem_map.mpr ⟨b,bt.subset hm,rfl⟩))
  · intro a ha
    exact optHits (tagA a) (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem of_row {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 3 w H E) : Actual H := by
  refine ⟨h.triples,h.linear,h.noFour,h.residue,?_⟩
  have inc : Fano2423Orbit.seed ⊆ seed3 := by decide +kernel
  exact fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ (inc ht))
#print axioms of_row
#print axioms physical_chosen3
#print axioms roster_actual
end ShanDenseSearch.Historical2537
