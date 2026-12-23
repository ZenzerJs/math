import B51Four456Rainbow
set_option autoImplicit false
macro "qAnchor% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "qaStar" => qAnchor% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "qaStarLen" => qAnchor% ShanRankNineArithmetic.LoFaroGeometry.star_len
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

structure AnchorSpec (canon : List Nat) (rows : List (List Nat)) : Prop where
  num : rows.length=4
  distinctRows : rows.Nodup
  blocksUnique : ∀ R∈rows,R.Nodup
  admissible : ∀ R∈rows,∀ b∈R,b<1024 ∧
    ((overlap 10 b b=2 ∧ ∀ v∈canon,overlap 10 b v≤1) ∨ (b∈canon ∧ overlap 10 b b=3))
  matching : ∀ R∈rows,∀ b∈R,∀ d∈R,b≠d → overlap 10 b d=0
  separate : ∀ R∈rows,∀ S∈rows,R≠S → ∀ b∈R,b∉S
  caps : ∀ i, i<10 → rows.countP (fun R=> !(hasBit R i))≤canon.countP (fun m=>m.testBit i)
  noOutsideSingles : ∀ i, i<10 → canon.countP (fun m=>m.testBit i)=0 → ∀ R∈rows,hasBit R i=true
  fewLifts : (rows.map (fun R=>R.countP (fun b=>decide (overlap 10 b b=3)))).sum≤1
  three : ∀ p, GoodPicks rows p → p.length=3 →
    bitsCovered (p.map Prod.snd)≤6 ∧ ∀ v∈canon,bitsCovered (p.map Prod.snd++[v])≤8
  four : ∀ p, GoodPicks rows p → p.length=4 →
    bitsCovered (p.map Prod.snd)≤7 ∧ ∀ v∈canon,bitsCovered (p.map Prod.snd++[v])≤9

theorem anchor_456_physical {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {t : Nat} (hCount : degreeCountOn (clear H Q) (clear H Q).vertices 3=t)
    (hts : t=4 ∨ t=5 ∨ t=6) :
    let K := clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧ ∃ canon∈canonicalModels t,
      (physicalMaskList K V).Perm canon ∧ ∃ a∈Q,
        AnchorSpec canon ((H.star a).map (traceRow K V)) := by
  let K := clear H Q
  obtain ⟨V,hv,c,hc,hcp⟩ := physical_456_literal_triple_models hH ht hm hQ hQ4 hCount hts
  obtain ⟨a,ha,hl⟩ := anchor_with_at_most_one_lift hH hd hQ hQ4 (by omega)
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let rows := (H.star a).map (traceRow K V)
  have caps := fun i (hi : i<10)=>trace_absences hH ht hm hQ hQ4 ha hv hcp hi
  have outside (i : Nat) (hi : i<10) (h0 : c.countP (fun m=>m.testBit i)=0)
      (R : List Nat) (hR : R∈rows) : hasBit R i=true := by
    have cap := caps i hi
    rw [h0] at cap
    have hn := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero cap) R hR
    cases hh : hasBit R i <;> simp_all
  have h9 : c.countP (fun m=>m.testBit 9)=0 := by
    have h : ∀ c∈canonicalModels t,c.countP (fun m=>m.testBit 9)=0 := by
      rcases hts with rfl|rfl|rfl <;> decide
    exact h c hc
  have nonempty (R : List Nat) (hR : R∈rows) : ∃ b,b∈R := by
    obtain ⟨m,hb,_⟩ := List.any_eq_true.mp (outside 9 (by decide) h9 R hR)
    exact ⟨m,hb⟩
  refine ⟨V,hv,c,hc,hcp,a,ha,?_⟩
  change AnchorSpec c rows
  constructor
  · exact (List.length_map (f:=traceRow K V)).trans ((qaStarLen H a).trans (hQ.1 _ ha).2)
  · dsimp only [rows]
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hn : (H.star a).Nodup := List.filter_sublist.nodup hH.2.1
    apply (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem
    intro e f he hf hef heq
    obtain ⟨b,hb⟩ := nonempty _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact different_rows_no_shared_block hH ha he hf hef hv hmK hb (heq ▸ hb)
  · rintro _ hR
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hR
    exact trace_row_nodup hH hK ((qaStar).mp he).1 hv hmK
  · rintro _ hR b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hR
    exact row_block hH ht hm hQ hQ4 hv hcp hb
  · rintro _ hR b hb d hd' hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hR
    exact row_disjoint_bits hH ha he hv hmK hb hd' hn
  · rintro _ hR _ hS hn b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hR
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hS
    exact different_rows_no_shared_block hH ha he hf (fun h=>hn (h ▸ rfl)) hv hmK hb
  · exact caps
  · exact outside
  · change (((H.star a).map (traceRow K V)).map
      (fun R=>R.countP (fun b=>decide (overlap 10 b b=3)))).sum≤1
    rw [List.map_map]
    have hrow : ∀ e∈H.star a, ((fun R=>R.countP (fun b=>decide (overlap 10 b b=3))) ∘ traceRow K V) e=threeHits K e :=
      fun e _=>trace_lifts hv hmK e
    rw [List.map_congr_left hrow]; exact hl
  · exact fun _ hp hlen=>(physical_rainbow_limits hH ht hm hQ hQ4 ha hv hcp hp).1 hlen
  · exact fun _ hp hlen=>(physical_rainbow_limits hH ht hm hQ hQ4 ha hv hcp hp).2 hlen

theorem exclude_456_of_canonical_anchor_exclusion {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {t : Nat} (hts : t=4 ∨ t=5 ∨ t=6)
    (cert : ∀ c∈canonicalModels t,∀ rows, ¬ AnchorSpec c rows) :
    degreeCountOn (clear H Q) (clear H Q).vertices 3≠t := by
  intro h
  obtain ⟨_,_,c,hc,_,_,_,ha⟩ := anchor_456_physical hH ht hm hd hQ hQ4 h hts
  exact cert c hc _ ha
#print axioms anchor_456_physical
#print axioms exclude_456_of_canonical_anchor_exclusion
end ShanRankNineArithmetic.B51Geometry.FourSix
