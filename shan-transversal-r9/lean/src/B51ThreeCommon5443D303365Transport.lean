import B51ThreeCommon5543Physical
import B51ThreeCommon5443D303365Numeric
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51ThreeCommon5443DescPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "DC_at_most_one_common" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.at_most_one_common
local notation "DC_star_iff" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "DC_outer_point_info" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "DC_outerMatching" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "DC_outer_matching_length" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "DC_star_anchor_outer" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "DC_outer_matching_separated" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "DC_outer_support_subset" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "DC_degree_point_count_identity" => b51ThreeCommon5443DescPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon

def physicalLabelSetMask (U W : List (List Nat)) : Nat :=
  linkBits ((List.range 10).filter (fun i=>decide (label U i∈W)))

theorem physicalLabelSetMask_bit (U W : List (List Nat)) (i : Nat) :
    (physicalLabelSetMask U W).testBit i=true ↔ i<10 ∧ label U i∈W := by
  simp only [physicalLabelSetMask,linkBits_mem,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem physicalLabelSetMask_move (W : List (List Nat)) {U : List (List Nat)} {P : List Nat}
    (hUN : U.Nodup) (hUL : U.length=10) (hP : permOK P=true) :
    physicalLabelSetMask (reordered U P) W=commonMoveTripleMask P (physicalLabelSetMask U W) := by
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,hI⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [physicalLabelSetMask_bit,commonMoveTripleMask,linkBits_mem]
  constructor
  · intro ⟨hj,hw⟩
    let w := label V j
    have hjV : j<V.length := hVL ▸ hj
    have hwV : w∈V := label_mem hjV
    have hwU := hVU hwV
    let i := codeIdx U w
    have hiU : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
    rw [physical_and_matching_indices_agree U w] at hiU
    have hi : i<10 := hUL ▸ hiU
    have hwu : label U i=w := label_idx hwU
    have hwj : codeIdx V w=j := idx_label hVN hjV
    have hjI : labelValue P i=j := (hI w hwU).symm.trans hwj
    have hx : (physicalLabelSetMask U W).testBit i=true :=
      (physicalLabelSetMask_bit U W i).mpr ⟨hi,hwu.symm ▸ hw⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hx⟩,hjI⟩
  · intro hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hi10,hx⟩ := (physicalLabelSetMask_bit U W i).mp (List.mem_filter.mp hi).2
    let w := label U i
    have hiU : i<U.length := hUL ▸ hi10
    have hwU : w∈U := label_mem hiU
    have hwV := hUV hwU
    have hwi : codeIdx U w=i := idx_label hUN hiU
    have hwm : codeIdx V w=labelValue P i := by
      have h := hI w hwU
      change codeIdx V w=labelValue P (codeIdx U w) at h
      simpa only [hwi] using h
    have hh : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
    rw [physical_and_matching_indices_agree V w,hwm,hVL] at hh
    have hLabel : label V (labelValue P i)=w := hwm ▸ label_idx hwV
    exact ⟨hh,hLabel.symm ▸ hx⟩

theorem matchHoleCode_actual {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid) (hSub : K.edges⊆H.edges)
    {l : List Nat} (hl : l∈outsideLines H K)
    {U : List (List Nat)} (hU : U.Perm K.edges) (hUL : U.length=10)
    {R : List Nat} (hR : represents U (DC_outerMatching hH hK hSub l hl) R) :
    matchHoleCode R=physicalLabelSetMask U (physicalHoleList K l) := by
  let M := DC_outerMatching hH hK hSub l hl
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hS : M.support⊆U := fun _ h=>hU.symm.subset (DC_outer_support_subset hH hK hSub hl h)
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [physicalLabelSetMask_bit,matchHoleCode,linkBits_mem,List.mem_filter,List.mem_range]
  constructor
  · intro ⟨hi,hMiss⟩
    have hiU : i<U.length := hUL ▸ hi
    let w := label U i
    have hwK : w∈K.edges := hU.subset (label_mem hiU)
    refine ⟨hi,?_⟩
    apply Classical.byContradiction
    intro hNo
    have hSupp := (outer_support_iff_not_physical_hole hH hK hSub hl hwK).mpr hNo
    have hHit := represented_support_index_hit hUN hiU hS hR hSupp
    rw [hHit] at hMiss
    contradiction
  · intro ⟨hi,hh⟩
    refine ⟨hi,?_⟩
    apply Bool.eq_true_of_ne_false
    intro hFalse
    have hHit : R.any (hit i)=true := by
      cases hh' : R.any (hit i) <;> simp_all
    obtain ⟨d,hd,hDi⟩ := List.any_eq_true.mp hHit
    obtain ⟨p,hp,rp⟩ := lift_edge hS hR hd
    have hiU : i<U.length := hUL ▸ hi
    have hwU : label U i∈U := label_mem hiU
    have hi' : codeIdx U (label U i)=i := idx_label hUN hiU
    have hBi : d.testBit (codeIdx U (label U i))=true := by
      rw [hi']
      exact common_short_hit_true_bit hDi
    have hWp := (rp _ hwU).mpr hBi
    exact hole_not_in_outer_support hH hK hSub hl hh (List.mem_flatMap.mpr ⟨p,hp,hWp⟩)

def physical5443HoleCodes (K : Hypergraph) (U : List (List Nat)) (j f g : List Nat) : List Nat :=
  [physicalLabelSetMask U (physicalHoleList K j),
    physicalLabelSetMask U (physicalHoleList K f),physicalLabelSetMask U (physicalHoleList K g)]

theorem physical5443HoleCodes_move (K : Hypergraph) {U : List (List Nat)} {P : List Nat}
    (hUN : U.Nodup) (hUL : U.length=10) (hP : permOK P=true) (j f g : List Nat) :
    physical5443HoleCodes K (reordered U P) j f g=c5443Move P (physical5443HoleCodes K U j f g) := by
  simp only [physical5443HoleCodes,c5443Move,List.map_cons,List.map_nil,physicalLabelSetMask_move _ hUN hUL hP]

#print axioms physicalLabelSetMask_move
#print axioms matchHoleCode_actual
end ShanRankNineArithmetic.B51Geometry
