import B51ThreeLoose5552Numeric
import B51ThreeActualModel
import B51ThreePhysicalHoleCap
set_option autoImplicit false
set_option maxHeartbeats 5000000
macro "b51PilotPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_sum_map_const" => b51PilotPriv% ShanRankNineArithmetic.sum_map_const
local notation "RT_at_most_one_common" => b51PilotPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => b51PilotPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => b51PilotPriv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_line_info" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "RT_quad_packing_nodup" => b51PilotPriv% ShanRankNineArithmetic.B50Common.quad_packing_nodup
local notation "RT_quad_packing_disjoint" => b51PilotPriv% ShanRankNineArithmetic.B50Common.quad_packing_disjoint
local notation "RT_outerPairPts" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outerPairPts
local notation "RT_outer_point_info" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51PilotPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51PilotPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_picked_lines_cover_bound" => b51PilotPriv% ShanRankNineArithmetic.B50Common.picked_lines_cover_bound
local notation "RT_quad_erase_packing" => b51PilotPriv% ShanRankNineArithmetic.B50Common.quad_erase_packing
local notation "RT_quad_stars_nodup" => b51PilotPriv% ShanRankNineArithmetic.B50Common.quad_stars_nodup
local notation "RT_outer_support_subset" => b51PilotPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose

theorem original_26_rainbow_three_and_missed_forbidden {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a)
    (hg : g∈H.star a) (hLines : ([e,f,g] : List (List Nat)).Nodup)
    {x y z w : Nat} (hx : x∈RT_outerPairPts (clear H Q) e) (hy : y∈RT_outerPairPts (clear H Q) f)
    (hz : z∈RT_outerPairPts (clear H Q) g) (hw : w∈triples7 (clear H Q))
    (hxy : Disjoint ((clear H Q).star x) ((clear H Q).star y))
    (hxz : Disjoint ((clear H Q).star x) ((clear H Q).star z))
    (hxw : Disjoint ((clear H Q).star x) ((clear H Q).star w))
    (hyz : Disjoint ((clear H Q).star y) ((clear H Q).star z))
    (hyw : Disjoint ((clear H Q).star y) ((clear H Q).star w))
    (hzw : Disjoint ((clear H Q).star z) ((clear H Q).star w)) : False := by
  let K := clear H Q
  let hK := clear_valid hH Q
  have hxE : x∈e := ((RT_outer_point_info).mp hx).1
  have hyE : y∈f := ((RT_outer_point_info).mp hy).1
  have hzE : z∈g := ((RT_outer_point_info).mp hz).1
  have hX2 : K.degree x=2 := ((RT_outer_point_info).mp hx).2
  have hY2 : K.degree y=2 := ((RT_outer_point_info).mp hy).2
  have hZ2 : K.degree z=2 := ((RT_outer_point_info).mp hz).2
  have hW3 : K.degree w=3 := (mem_triples7.mp hw).2
  let S := x::y::z::w::Q.erase a
  let W := (Q.erase a).flatMap H.star
  let U := [e,f,g] ++ W
  let R := ((K.star x++K.star y)++K.star z)++K.star w
  have hS : S ⊆ H.vertices := by
    intro v hv
    change v∈x::y::z::w::Q.erase a at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|rfl|hv
    · exact (hH.2.2.1 e ((RT_star_iff).mp he).1).2.2 hxE
    · exact (hH.2.2.1 f ((RT_star_iff).mp hf).1).2.2 hyE
    · exact (hH.2.2.1 g ((RT_star_iff).mp hg).1).2.2 hzE
    · exact clear_vertices_subset H Q (mem_triples7.mp hw).1
    · exact (hQ.1 v (List.mem_of_mem_erase hv)).1
  have hS7 : S.length=7 := by simp [S,List.length_erase_of_mem ha,hQ4]
  have hW12 : W.length=12 := by
    unfold W
    rw [List.length_flatMap]
    have hs : ∀ b∈Q.erase a,(H.star b).length=4 :=
      fun b hb=>(RT_star_len H b).trans (hQ.1 b (List.mem_of_mem_erase hb)).2
    rw [List.map_congr_left hs,RT_sum_map_const,List.length_erase_of_mem ha,hQ4]
  have hR9 : R.length=9 := by simp [R,List.length_append,RT_star_len,hX2,hY2,hZ2,hW3]
  have hRSub : R ⊆ K.edges := by
    intro v hv
    simp only [R,List.mem_append] at hv
    rcases hv with ((h|h)|h)|h <;> exact ((RT_star_iff).mp h).1
  have hOut : ∀ v∈U,v∈H.edges ∧ v∉K.edges := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact (RT_outside_line_info).mp (RT_star_anchor_outer ha he)
      · exact (RT_outside_line_info).mp (RT_star_anchor_outer ha hf)
      · exact (RT_outside_line_info).mp (RT_star_anchor_outer ha hg)
    · obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp h
      exact (RT_outside_line_info).mp (RT_star_anchor_outer (List.mem_of_mem_erase hb) hv)
  have hWn : W.Nodup := RT_quad_stars_nodup hH (RT_quad_erase_packing hQ a)
  have hUn : U.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hLines,hWn,?_⟩
    intro v hv u hu hh
    subst u
    obtain ⟨b,hb,hvb⟩ := List.mem_flatMap.mp hu
    have hbn : b≠a := ((RT_quad_packing_nodup hQ).mem_erase_iff.mp hb).1
    have hba := RT_quad_packing_disjoint hQ ha (List.mem_of_mem_erase hb) (Ne.symm hbn)
    have hvA : v∈H.star a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    exact hba v ((RT_star_iff).mp hvA).1 ((RT_star_iff).mp hvA).2 ((RT_star_iff).mp hvb).2
  have hRn : R.Nodup := by
    have hs (t : Nat) : (K.star t).Nodup := List.filter_sublist.nodup hK.2.1
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hs x,hs y,?_⟩,hs z,?_⟩,hs w,?_⟩
    · intro a ha b hb h
      exact hxy a ha (h ▸ hb)
    · intro a ha b hb h
      rcases List.mem_append.mp ha with hx|hy
      · exact hxz a hx (h ▸ hb)
      · exact hyz a hy (h ▸ hb)
    · intro a ha b hb h
      simp only [List.mem_append] at ha
      rcases ha with (hx|hy)|hz
      · exact hxw a hx (h ▸ hb)
      · exact hyw a hy (h ▸ hb)
      · exact hzw a hz (h ▸ hb)
  have hC : (U++R).Nodup := List.nodup_append.mpr
    ⟨hUn,hRn,fun e he f hf hh=>(hOut e he).2 (hh ▸ hRSub hf)⟩
  have hCH : U++R ⊆ H.edges := fun e he=> (List.mem_append.mp he).elim
    (fun h=>(hOut e h).1) (fun h=>clear_edges_sublist H Q |>.subset (hRSub h))
  have hHit : ∀ b∈U++R,∃ v∈S,v∈b := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · rcases List.mem_append.mp hb with hb|hb
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl|rfl|rfl
        · exact ⟨x,by simp [S],hxE⟩
        · exact ⟨y,by simp [S],hyE⟩
        · exact ⟨z,by simp [S],hzE⟩
      · obtain ⟨v,hv,hV⟩ := List.mem_flatMap.mp hb
        exact ⟨v,by simp [S,hv],((RT_star_iff).mp hV).2⟩
    · simp only [R,List.mem_append] at hb
      rcases hb with ((h|h)|h)|h
      · exact ⟨x,by simp [S],((RT_star_iff).mp h).2⟩
      · exact ⟨y,by simp [S],((RT_star_iff).mp h).2⟩
      · exact ⟨z,by simp [S],((RT_star_iff).mp h).2⟩
      · exact ⟨w,by simp [S],((RT_star_iff).mp h).2⟩
  have hB := RT_picked_lines_cover_bound hH ht S hS hC hCH hHit
  have hC24 : (U++R).length=24 := by simp [U,List.length_append,hW12,hR9]
  omega



theorem from_loose_mask_match
    {K : Hypergraph} {V : List (List Nat)} {x y z t : Nat}
    (hXYZ : triples7 K=[x,y,z])
    (hm : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples)
    (ht : t∈looseTriples) :
    ∃ w∈triples7 K,physicalTripleMask w V=t := by
  have h : t=7∨t=25∨t=42 := by simpa [looseTriples] using ht
  have hEq : physicalTripleMask x V=7 ∧ physicalTripleMask y V=25 ∧ physicalTripleMask z V=42 := by
    simpa [looseTriples] using hm
  rcases h with rfl|rfl|rfl
  · exact ⟨x,by simp [hXYZ],hEq.1⟩
  · exact ⟨y,by simp [hXYZ],hEq.2.1⟩
  · exact ⟨z,by simp [hXYZ],hEq.2.2⟩

abbrev codeIdx (V : List (List Nat)) (w : List Nat) : Nat :=
  @List.idxOf (List Nat) (@instBEqOfDecidableEq (List Nat) inferInstance) w V

theorem physical_and_matching_indices_agree (V : List (List Nat)) (w : List Nat) :
    V.idxOf w=codeIdx V w := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    change List.idxOf w (v::V)=codeIdx (v::V) w
    simp only [codeIdx,List.idxOf_cons]
    by_cases h : w=v
    · simp [h]
    · have hn : v≠w := Ne.symm h
      simpa [h,hn,codeIdx] using congrArg Nat.succ ih

theorem block_disjoint_from_missed_mask {K : Hypergraph} {V : List (List Nat)} {p : List (List Nat)}
    {d t x : Nat} (hp : BlockRep V p d) (hs : p⊆V)
    (hmask : physicalTripleMask x V=t) (hsep : sep d t=true) : Disjoint p (K.star x) := by
  intro w hw hW
  have hwV := hs hw
  have hy : t.testBit (codeIdx V w)=true := by
    rw [←physical_and_matching_indices_agree]
    exact hmask ▸ (physicalTripleMask_indexed_label x V hwV).mpr ((RT_star_iff).mp hW).2
  have hx : d.testBit (codeIdx V w)=true := (hp w hwV).mp hw
  have h := congrArg (fun n : Nat=>n.testBit (codeIdx V w)) (beq_iff_eq.mp hsep)
  change (d &&& t).testBit (codeIdx V w)=(0:Nat).testBit (codeIdx V w) at h
  simp only [Nat.testBit_and,hx,hy,Bool.and_self,Nat.zero_testBit] at h
  contradiction

theorem actual_three_links_no_loose_rainbow
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,f,g] : List (List Nat)).Nodup)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) {x y z : Nat}
    (hXYZ : triples7 (clear H Q)=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples)
    {A B C : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A)
    (hB : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset f (RT_star_anchor_outer ha hf)) B)
    (hC : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset g (RT_star_anchor_outer ha hg)) C) :
    looseRainbowThree A B C=false := by
  apply Bool.eq_false_iff.mpr
  intro hR
  obtain ⟨t,htm,h⟩ := List.any_eq_true.mp hR
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  let K := clear H Q
  let hK := clear_valid hH Q
  let hs := (clear_edges_sublist H Q).subset
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hs l hl).support⊆V := fun _ hx => hV.symm.subset (RT_outer_support_subset hH hK hs hl hx)
  obtain ⟨P,hP,hRepP⟩ := lift_edge (hS _) hA hp
  obtain ⟨R,hR,hRepQ⟩ := lift_edge (hS _) hB hq
  obtain ⟨S,hS',hRepR⟩ := lift_edge (hS _) hC hr
  have hpV : P⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨P,hP,hx⟩)
  have hqV : R⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨R,hR,hx⟩)
  have hrV : S⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨S,hS',hx⟩)
  obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hP
  obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hR
  obtain ⟨z',hz',rfl⟩ := List.mem_map.mp hS'
  obtain ⟨w,hw,hmw⟩ := from_loose_mask_match hXYZ hMasks htm
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha he hf hg hN hx' hy' hz' hw
    (lift_sep hRepP hRepQ hpV hq'.1.2)
    (lift_sep hRepP hRepR hpV hr'.1.2)
    (block_disjoint_from_missed_mask hRepP hpV hmw h.1)
    (lift_sep hRepQ hRepR hqV hr'.2)
    (block_disjoint_from_missed_mask hRepQ hqV hmw hq'.1.1)
    (block_disjoint_from_missed_mask hRepR hrV hmw hr'.1.1)

theorem actual_loose_pair_avoids_triples
    {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) {x y z : Nat}
    (hXYZ : triples7 (clear H Q)=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples)
    {A : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A) :
    A.all looseAllowed=true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply List.all_eq_true.mpr
  intro t ht
  let K := clear H Q
  let hK := clear_valid hH Q
  let hSub := (clear_edges_sublist H Q).subset
  let hE := RT_star_anchor_outer ha he
  let M := RT_outerMatching hH hK hSub e hE
  have hS : M.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hE hx)
  obtain ⟨p,hp,hRep⟩ := lift_edge hS hA hd
  obtain ⟨u,v,heq⟩ := pair_list (M.pair _ hp).1
  have huv : u≠v := by simpa [heq] using (M.pair _ hp).2
  have hup : u∈p := by simp [heq]
  have hvp : v∈p := by simp [heq]
  have huV : u∈V := hS (List.mem_flatMap.mpr ⟨p,hp,hup⟩)
  have hvV : v∈V := hS (List.mem_flatMap.mpr ⟨p,hp,hvp⟩)
  obtain ⟨w,hw,hwm⟩ := from_loose_mask_match hXYZ hMasks ht
  change ((d &&& t) != d)=true
  apply bne_iff_ne.mpr
  intro hEq
  have hUbit : t.testBit (V.idxOf u)=true := by
    rw [physical_and_matching_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (codeIdx V u)) hEq
    have hb : d.testBit (codeIdx V u)=true := (hRep u huV).mp hup
    change (d &&& t).testBit (codeIdx V u)=d.testBit (codeIdx V u) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hVbit : t.testBit (V.idxOf v)=true := by
    rw [physical_and_matching_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (codeIdx V v)) hEq
    have hb : d.testBit (codeIdx V v)=true := (hRep v hvV).mp hvp
    change (d &&& t).testBit (codeIdx V v)=d.testBit (codeIdx V v) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hwu := (physicalTripleMask_indexed_label w V huV).mp (hwm.symm ▸ hUbit)
  have hwv := (physicalTripleMask_indexed_label w V hvV).mp (hwm.symm ▸ hVbit)
  obtain ⟨b,hbp,rfl⟩ := List.mem_map.mp hp
  have heqBW : b=w := RT_at_most_one_common hK (hV.subset huV) (hV.subset hvV) huv
    ((RT_star_iff).mp hup).2 hwu ((RT_star_iff).mp hvp).2 hwv
  have hb2 : K.degree b=2 := ((RT_outer_point_info).mp hbp).2
  have hw3 : K.degree w=3 := (mem_triples7.mp hw).2
  rw [heqBW,hw3] at hb2
  contradiction

theorem actual_loose_outsider_degree_zero {K : Hypergraph} (hK : K.Valid) {V : List (List Nat)} (hV : V.Perm K.edges)
    (hLen : V.length=10) (hN : V.Nodup) {x y z : Nat}
    (hXYZ : triples7 K=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples)
    {i : Nat} (hi : i∈([6,7,8,9] : List Nat)) :
    degreeCountOn K (label V i) 3=0 := by
  have hiB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) i hi
  have hiV : i<V.length := hLen ▸ hiB
  have hw := label_mem (U:=V) hiV
  have hI : V.idxOf (label V i)=i :=
    (physical_and_matching_indices_agree V _).trans (idx_label hN hiV)
  have h0 := (by decide : ∀ k∈([6,7,8,9] : List Nat), (7:Nat).testBit k=false ∧
      (25:Nat).testBit k=false ∧ (42:Nat).testBit k=false) i hi
  have hEq : physicalTripleMask x V=7 ∧ physicalTripleMask y V=25 ∧ physicalTripleMask z V=42 := by
    simpa [looseTriples] using hMasks
  have hx : x∉label V i := by
    intro hh
    have hz := (physicalTripleMask_indexed_label x V hw).mpr hh
    rw [hI,hEq.1,h0.1] at hz
    contradiction
  have hy : y∉label V i := by
    intro hh
    have hz := (physicalTripleMask_indexed_label y V hw).mpr hh
    rw [hI,hEq.2.1,h0.2.1] at hz
    contradiction
  have hz : z∉label V i := by
    intro hh
    have hh' := (physicalTripleMask_indexed_label z V hw).mpr hh
    rw [hI,hEq.2.2,h0.2.2] at hh'
    contradiction
  apply List.countP_eq_zero.mpr
  intro w hw'
  intro h3
  have hWV : w∈K.vertices := (hK.2.2.1 (label V i) (hV.subset hw)).2.2 hw'
  have hwt := mem_triples7.mpr ⟨hWV,decide_eq_true_eq.mp h3⟩
  rw [hXYZ] at hwt
  have hCases : w=x∨w=y∨w=z := by simpa using hwt
  rcases hCases with rfl|rfl|rfl <;> contradiction

theorem represented_loose_apart {V : List (List Nat)} {A B : Matching (List Nat)}
    {E F : List Nat} (hs : A.support⊆V) (hs' : B.support⊆V)
    (he : represents V A E) (hf : represents V B F) (hsep : EdgeSeparate A B) :
    looseApart E F=true := by
  apply List.all_eq_true.mpr
  intro p hp
  simpa using disjoint_codes hs hs' he hf hsep p hp

theorem actual_loose_5552_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h5g : twoHits (clear H Q) g=5) (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    {x y z : Nat} (hXYZ : triples7 (clear H Q)=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha he)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha hf)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support ⊆ V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hl hx)
  obtain ⟨EA,hEA,rA⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha he))
    ((RT_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨EB,hEB,rB⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hf))
    ((RT_outer_matching_length hH hK hSub _).trans h5f)
  obtain ⟨EC,hEC,rC⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hg))
    ((RT_outer_matching_length hH hK hSub _).trans h5g)
  let ED := D.blocks.map (edgeMask V)
  have rD : represents V D ED := represented_by_blocks V D
  have h2 : ED.length=2 := by
    rw [List.length_map]
    exact (RT_outer_matching_length hH hK hSub _).trans h2j
  have hDcov : coversOutside4 ED=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hw : w∈V := label_mem hiV
    have hwK := hV.subset hw
    have hzero := actual_loose_outsider_degree_zero hK hV hVL hVN hXYZ hMasks hi
    have hDw : w∈D.support := by
      apply (outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hj) hwK).mpr
      intro hHole
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hmem : j∈anchorHoleLines H K a w :=
        List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hHole).2⟩
      have hpos := List.length_pos_of_mem hmem
      change degreeCountOn K w 3=0 at hzero
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      omega
    obtain ⟨v,hM⟩ := mate_exists hDw
    have hv := hS (RT_star_anchor_outer ha hj) (mate_support hM).2
    have hidx : codeIdx V w=i := idx_label hVN hiV
    have hwv : w≠v := by
      obtain ⟨_,_,_,_,h⟩ := hM
      exact h
    have hI : i≠codeIdx V v := by
      intro h
      exact hwv (ix_inj hw hv (hidx.trans h))
    apply List.any_eq_true.mpr
    refine ⟨2^i+2^(codeIdx V v),?_,pair_hit hI⟩
    rw [←hidx]
    exact (rD _).mpr ⟨w,v,hM,rfl⟩
  obtain ⟨p,q,hED⟩ := pair_list h2
  have hPair : ED⊆B51Zero.pairs := represented_masks_in_pairs hVL (hS (RT_star_anchor_outer ha hj)) rD
  have hSep : ED.Pairwise (fun p q=>sep p q=true) := matching_edgeMasks_separate (hS (RT_star_anchor_outer ha hj))
  rw [hED] at hDcov hPair hSep
  have hpq := (List.pairwise_cons.mp hSep).1 q (by simp)
  obtain ⟨FD,hFD,hFDperm⟩ := classifyOutside2_pair_masks (p:=p) (q:=q) (hPair (by simp)) (hPair (by simp)) hpq hDcov
  have hPD := (List.Perm.of_eq hED).trans hFDperm
  have rFD : represents V D FD := fun d=> (hPD.mem_iff.symm).trans (rD d)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have sepM {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) :
      EdgeSeparate (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu))
        (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) := RT_outer_matching_separated hH ha hu hv hne
  have ap {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v)
      {E F : List Nat}
      (hE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (hF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS _) (hS _) hE hF (sepM hu hv hne)
  have mem {u : List Nat} (hu : u∈H.star a) (hju : j≠u)
      {E : List Nat} (hE : E∈matchings 5 (List.range 10))
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E) :
      E∈looseCandidates FD := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hE,?_⟩,ap hj hu hju rFD rE⟩
    exact actual_loose_pair_avoids_triples hH ha hu hV hXYZ hMasks rE
  have compat {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a)
      (hju : j≠u) (hjv : j≠v) (huv : u≠v) {E F : List Nat}
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (rF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      ArrowCompatible FD E F := ⟨ap hu hv huv rE rF,actual_three_links_no_loose_rainbow hH ht hm hQ hQ4 ha hj hu hv
        (by simp [hju,hjv,huv]) hV hXYZ hMasks rFD rE rF⟩
  exact loose5552_numeric_excluded hFD (mem he hej.symm hEA rA) (mem hf hfj.symm hEB rB) (mem hg hgj.symm hEC rC)
    (compat he hf hej.symm hfj.symm hef rA rB)
    (compat he hg hej.symm hgj.symm heg rA rC)
    (compat hf hg hfj.symm hgj.symm hfg rB rC)

#print axioms original_26_rainbow_three_and_missed_forbidden
#print axioms actual_three_links_no_loose_rainbow
#print axioms actual_loose_5552_checked
end ShanRankNineArithmetic.B51Geometry
