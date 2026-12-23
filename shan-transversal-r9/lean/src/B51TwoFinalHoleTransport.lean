import B51Four5444Complete
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51Zero
open ShanRankNineArithmetic.RainbowB49
variable {α : Type}
def holeGuard (B C : List Nat) :=
  (List.range 10).all (fun v => C.any (hit v) ||
    !(hasDisjoint 3 ((badEdges B C).filter (fun d => !(hit v d)))))
theorem hole_guard_gives_rainbow {B C D : List Nat} (hG : holeGuard B C=true)
    {v : Nat} (hv : v<10) (hCv : C.any (hit v)=false) (hDv : D.any (hit v)=false)
    (hD : D.length≥3) (hSep : D.Pairwise (fun x y=>sep x y=true))
    (hEdges : D⊆pairs) (hAd : ∀ d∈D, admiss a B C d=true) :
    ∃ p∈a,∃ q∈B,∃ r∈C,∃ d∈D,
      sep p q=true ∧ sep p r=true ∧ sep p d=true ∧ sep q r=true ∧ sep q d=true ∧ sep r d=true := by
  have hN := List.all_eq_true.mp hG v (List.mem_range.mpr hv)
  simp only [hCv,Bool.false_or,Bool.not_eq_true'] at hN
  have good : ∃ d∈D,triple a B C d=true := by
    apply Classical.byContradiction
    intro hn
    have hs : D⊆(badEdges B C).filter (fun d => !(hit v d)) := by
      intro d hd
      have hh : hit v d=false := by
        cases h : hit v d
        · rfl
        · have hw := List.any_eq_true.mpr ⟨d,hd,h⟩
          rw [hDv] at hw
          contradiction
      have hu : triple a B C d=false := by
        cases h : triple a B C d
        · rfl
        · exact False.elim (hn ⟨d,hd,h⟩)
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hEdges hd,?_⟩,by simp [hh]⟩
      simp [hAd d hd,hu]
    have htake : 3=(D.take 3).length := by simp [Nat.min_eq_left hD]
    have ht := List.take_sublist 3 D
    have H := hasDisjoint_complete (fun p hp=>hs (ht.subset hp)) (hSep.sublist ht)
    rw [←htake,hN] at H
    contradiction
  obtain ⟨d,hd,hT⟩ := good
  obtain ⟨p,hp,hp'⟩ := List.any_eq_true.mp hT
  simp only [Bool.and_eq_true] at hp'
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp hp'.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  exact ⟨p,hp,q,hq,r,hr,d,hd,hq'.1.1,hr'.1.1,hp'.1,hr'.1.2,hq'.1.2,hr'.2⟩
#print axioms hole_guard_gives_rainbow
def Hole5543Rows : Prop :=
  ∀ (B C : List Nat), (B=b10 ∨ B=b46) → C∈nearEligible B → holeGuard B C=true
theorem hit_true_bit {d v : Nat} (h : hit v d=true) : d.testBit v=true := by
  apply Bool.eq_true_of_ne_false
  intro hf
  have hz : (d &&& 2^v)=0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : v=k
    · subst k
      simp [hf,Nat.testBit_and]
    · simp [Nat.testBit_and,hk]
  simp [hit,hz] at h
theorem missing_label_means_empty_coordinate [Inhabited α] [DecidableEq α]
    {U : List α} {A : Matching α} {E : List Nat} (hs : A.support⊆U) (hr : represents U A E)
    {w : α} (hw : w∈U) (hn : w∉A.support) : E.any (hit (U.idxOf w))=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨d,hd,hh⟩ := List.any_eq_true.mp he
  obtain ⟨e,he,heq⟩ := lift_edge hs hr hd
  exact hn (List.mem_flatMap.mpr ⟨e,he,(heq _ hw).mpr (hit_true_bit hh)⟩)
theorem physical_5543_with_common_hole [Inhabited α] [DecidableEq α] (hFinite : Hole5543Rows)
    {U : List α} (hn : U.Nodup) (hu : U.length=10)
    (A B C D : Matching α)
    (ha : A.support ⊆ U) (hb : B.support ⊆ U) (hc : C.support ⊆ U) (hd : D.support ⊆ U)
    (h5a : A.blocks.length=5) (h5b : B.blocks.length=5)
    (hcLen : C.blocks.length=4) (hdLen : 3≤D.blocks.length)
    (hHole : ∃ w∈U,w∉C.support ∧ w∉D.support)
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D) :
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s := by
  obtain ⟨V,hv,hvlen,huv,hA,t,hB⟩ := physical_two_normal A B hn hu ha hb h5a h5b hab
  have haV : A.support ⊆ V := fun _ hx => huv (ha hx)
  have hbV : B.support ⊆ V := fun _ hx => huv (hb hx)
  have hcV : C.support ⊆ V := fun _ hx => huv (hc hx)
  have hdV : D.support ⊆ V := fun _ hx => huv (hd hx)
  obtain ⟨CE,hCE,hC⟩ := physical_near_enumeration hv hvlen hcV hcLen
  let DE := D.blocks.map (edgeMask V)
  have hD : represents V D DE := represented_by_blocks V D
  let BE := if t then b46 else b10
  have hBE : BE = b10 ∨ BE = b46 := by cases t <;> simp [BE]
  have hC_adm : CE.all (fun d=>!(a.contains d||BE.contains d))=true := by
    apply List.all_eq_true.mpr
    intro d hd'
    have h1 := disjoint_codes hcV haV hC hA hac.symm d hd'
    have h2 := disjoint_codes hcV hbV hC hB hbc.symm d hd'
    simp [BE,h1,h2]
  have hCp : CE∈nearEligible BE := List.mem_filter.mpr ⟨hCE,hC_adm⟩
  have hDE' (d : Nat) (hd' : d∈DE) : admiss a BE CE d = true := by
    have h1 := disjoint_codes hdV haV hD hA had.symm d hd'
    have h2 := disjoint_codes hdV hbV hD hB hbd.symm d hd'
    have h3 := disjoint_codes hdV hcV hD hC hcd.symm d hd'
    simp [admiss,BE,h1,h2,h3]
  have hLen : 3≤DE.length := by simpa only [DE,List.length_map] using hdLen
  obtain ⟨w,hw,hcw,hdw⟩ := hHole
  have hwV := huv hw
  have hvw : V.idxOf w<10 := hvlen ▸ List.idxOf_lt_length_iff.mpr hwV
  have hc0 := missing_label_means_empty_coordinate hcV hC hwV hcw
  have hd0 := missing_label_means_empty_coordinate hdV hD hwV hdw
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ :=
    hole_guard_gives_rainbow (hFinite BE CE hBE hCp) hvw hc0 hd0 hLen (matching_edgeMasks_separate hdV)
      (represented_masks_in_pairs hvlen hdV hD) hDE'
  obtain ⟨x,hx,hX⟩ := lift_edge haV hA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hbV hB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hcV hC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hdV hD hs
  have sx : x ⊆ V := fun _ hk => haV (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y ⊆ V := fun _ hk => hbV (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z ⊆ V := fun _ hk => hcV (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩
#print axioms physical_5543_with_common_hole
end B51Zero
