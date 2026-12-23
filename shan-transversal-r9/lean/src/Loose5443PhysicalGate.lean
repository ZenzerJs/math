import Loose5443ActualTransport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
macro "looseGate20Priv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_sum_map_const" => looseGate20Priv% ShanRankNineArithmetic.sum_map_const
local notation "RT_at_most_one_common" => looseGate20Priv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => looseGate20Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => looseGate20Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_line_info" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "RT_quad_packing_nodup" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_packing_nodup
local notation "RT_quad_packing_disjoint" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_packing_disjoint
local notation "RT_outerPairPts" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outerPairPts
local notation "RT_outer_point_info" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => looseGate20Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_picked_lines_cover_bound" => looseGate20Priv% ShanRankNineArithmetic.B50Common.picked_lines_cover_bound
local notation "RT_quad_erase_packing" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_erase_packing
local notation "RT_quad_stars_nodup" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_stars_nodup
local notation "RT_outer_support_subset" => looseGate20Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset


namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
def looseAllowed (d : Nat) := OML.Loose5443.loose.all (fun t=> (d &&& t) != d)
def looseApart (A B : List Nat) : Bool := A.all (fun p=>!B.contains p)
def looseRainbowThree (A B C : List Nat) : Bool :=
  OML.Loose5443.loose.any (fun t => A.any (fun p=>sep p t &&
    B.any (fun q=>sep q t && sep p q && C.any (fun r=>sep r t && sep p r && sep q r))))

def pinRainbow (A B C D : List Nat) : Bool := D.any (fun w=>triple A B C w)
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



theorem block_disjoint_from_missed_mask {K : Hypergraph} {V : List (List Nat)} {p : List (List Nat)}
    {d t x : Nat} (hp : BlockRep V p d) (hs : p⊆V)
    (hmask : physicalTripleMask x V=t) (hsep : sep d t=true) : Disjoint p (K.star x) := by
  intro w hw hW
  have hwV := hs hw
  have hy : t.testBit (looseAuditCodeIdx V w)=true := by
    rw [←looseAudit_indices_agree]
    exact hmask ▸ (physicalTripleMask_indexed_label x V hwV).mpr ((RT_star_iff).mp hW).2
  have hx : d.testBit (looseAuditCodeIdx V w)=true := (hp w hwV).mp hw
  have h := congrArg (fun n : Nat=>n.testBit (looseAuditCodeIdx V w)) (beq_iff_eq.mp hsep)
  change (d &&& t).testBit (looseAuditCodeIdx V w)=(0:Nat).testBit (looseAuditCodeIdx V w) at h
  simp only [Nat.testBit_and,hx,hy,Bool.and_self,Nat.zero_testBit] at h
  contradiction

theorem represented_loose_apart {V : List (List Nat)} {A B : Matching (List Nat)}
    {E F : List Nat} (hs : A.support⊆V) (hs' : B.support⊆V)
    (he : represents V A E) (hf : represents V B F) (hsep : EdgeSeparate A B) :
    looseApart E F=true := by
  apply List.all_eq_true.mpr
  intro p hp
  simpa using disjoint_codes hs hs' he hf hsep p hp

theorem from_loose_mask_match_perm
    {K : Hypergraph} {V : List (List Nat)} {t : Nat}
    (hm : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm OML.Loose5443.loose)
    (ht : t∈OML.Loose5443.loose) :
    ∃ w∈triples7 K,physicalTripleMask w V=t :=
  List.mem_map.mp (hm.symm.subset ht)

theorem actual_three_links_no_loose_rainbow_perm
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,f,g] : List (List Nat)).Nodup)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm OML.Loose5443.loose)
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
  obtain ⟨w,hw,hmw⟩ := from_loose_mask_match_perm hMasks htm
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha he hf hg hN hx' hy' hz' hw
    (lift_sep hRepP hRepQ hpV hq'.1.2)
    (lift_sep hRepP hRepR hpV hr'.1.2)
    (block_disjoint_from_missed_mask hRepP hpV hmw h.1)
    (lift_sep hRepQ hRepR hqV hr'.2)
    (block_disjoint_from_missed_mask hRepQ hqV hmw hq'.1.1)
    (block_disjoint_from_missed_mask hRepR hrV hmw hr'.1.1)

theorem actual_loose_pair_avoids_triples_perm
    {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm OML.Loose5443.loose)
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
  obtain ⟨w,hw,hwm⟩ := from_loose_mask_match_perm hMasks ht
  change ((d &&& t) != d)=true
  apply bne_iff_ne.mpr
  intro hEq
  have hUbit : t.testBit (V.idxOf u)=true := by
    rw [looseAudit_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (looseAuditCodeIdx V u)) hEq
    have hb : d.testBit (looseAuditCodeIdx V u)=true := (hRep u huV).mp hup
    change (d &&& t).testBit (looseAuditCodeIdx V u)=d.testBit (looseAuditCodeIdx V u) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hVbit : t.testBit (V.idxOf v)=true := by
    rw [looseAudit_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (looseAuditCodeIdx V v)) hEq
    have hb : d.testBit (looseAuditCodeIdx V v)=true := (hRep v hvV).mp hvp
    change (d &&& t).testBit (looseAuditCodeIdx V v)=d.testBit (looseAuditCodeIdx V v) at h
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

theorem pin_rainbow_lift {V : List (List Nat)} {A B C D : Matching (List Nat)}
    {AE BE CE DE : List Nat} (hAS : A.support⊆V) (hBS : B.support⊆V) (hCS : C.support⊆V) (hDS : D.support⊆V)
    (rA : represents V A AE) (rB : represents V B BE)
    (rC : represents V C CE) (rD : represents V D DE) (h : pinRainbow AE BE CE DE=true) :
    FourPhysicalRainbow A B C D := by
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  have hps := h.1
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  have hpq := hq'.1.1
  have hqs := hq'.1.2
  have hpr := hr'.1.1
  have hqr := hr'.1.2
  have hrs := hr'.2
  obtain ⟨x,hx,hX⟩ := lift_edge hAS rA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hBS rB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hCS rC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hDS rD hs
  have sx : x⊆V := fun _ hk=>hAS (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y⊆V := fun _ hk=>hBS (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z⊆V := fun _ hk=>hCS (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩


def okMatch (k : Nat) (D : List Nat) : List (List Nat) :=
  (matchings k D).filter (fun L=> L.all looseAllowed)

def checkSNM (S N M : List Nat) : Bool := (okMatch 5 (List.range 10)).all (fun A =>
  !(looseApart S A && looseApart N A && looseApart M A) ||
  looseRainbowThree S N A || looseRainbowThree S M A || looseRainbowThree N M A || pinRainbow S N M A)

def checkSN (v : Nat) (S N : List Nat) : Bool :=
  ((okMatch 4 (domain v)).filter (fun M => looseApart S M && looseApart N M && !(looseRainbowThree S N M))).all
    (fun M=>checkSNM S N M)

def checkS (u v : Nat) (S : List Nat) : Bool :=
  ((okMatch 4 (domain u)).filter (looseApart S)).all (fun N=>checkSN v S N)

def checkRow (s u v : Nat) : Bool := (okMatch 3 (domain s)).all (checkS u v)

def checkTable : Bool := reps.all (fun row => match row with
  | [s,u,v] => checkRow s u v
  | _ => false)
theorem physical_loose_5443_of_checkTable (hTable : checkTable=true)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) : False := by
  obtain ⟨V,F,G,hV,hMask,hFG,hF,hG,s,u,v,hrep,A,hA,S,hS,N,hN0,M,hM,rA,rS,rN,rM⟩ :=
    actual_four_matchings_at_rep hH ht hm hQ hQ4 ha he h5e hf hg hj (List.nodup_cons.mp hN).2 h4f h4g h3j hFree hU hMaskU
  have hN4 : ([e,j,F,G] : List (List Nat)).Nodup := by
    rcases hFG with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hN
    · simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, false_or, not_or,
        List.nodup_nil, and_true, and_comm, and_left_comm, and_assoc, ne_comm] using hN
  have n0 := (List.nodup_cons.mp hN4).1
  have n1 := (List.nodup_cons.mp (List.nodup_cons.mp hN4).2).1
  have n2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN4).2).2).1
  have ej : e≠j := fun eq=>n0 (by simp [eq])
  have ef : e≠F := fun eq=>n0 (by simp [eq])
  have eg : e≠G := fun eq=>n0 (by simp [eq])
  have jf : j≠F := fun eq=>n1 (by simp [eq])
  have jg : j≠G := fun eq=>n1 (by simp [eq])
  have fg : F≠G := fun eq=>n2 (by simp [eq])
  let K := clear H Q
  have sup {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l hl).support⊆V :=
    fun _ hx => hV.symm.subset (RT_outer_support_subset hH (clear_valid hH Q) (clear_edges_sublist H Q).subset hl hx)
  have ap {a1 a2 : List Nat} (h1 : a1∈H.star a) (h2 : a2∈H.star a) (hn : a1≠a2) {E E' : List Nat}
      (hr : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a1 (RT_star_anchor_outer ha h1)) E)
      (hr' : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a2 (RT_star_anchor_outer ha h2)) E') :
      looseApart E E'=true := represented_loose_apart (sup _) (sup _) hr hr' (RT_outer_matching_separated hH ha h1 h2 hn)
  have ok {k : Nat} {D : List Nat} {l : List Nat} (hl : l∈H.star a) {E : List Nat} (hE : E∈matchings k D)
      (hr : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l (RT_star_anchor_outer ha hl)) E) :
      E∈okMatch k D := List.mem_filter.mpr ⟨hE,actual_loose_pair_avoids_triples_perm hH ha hl hV hMask hr⟩
  have row : checkRow s u v=true := List.all_eq_true.mp hTable _ hrep
  have cs := List.all_eq_true.mp row S (ok hj hS rS)
  have cn := List.all_eq_true.mp cs N (List.mem_filter.mpr ⟨ok hF hN0 rN,ap hj hF jf rS rN⟩)
  have mx := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hF hG
    (by simp [jf,jg,fg]) hV hMask rS rN rM
  have cm := List.all_eq_true.mp cn M (List.mem_filter.mpr ⟨ok hG hM rM,
    by simp [ap hj hG jg rS rM,ap hF hG fg rN rM,mx]⟩)
  have ca := List.all_eq_true.mp cm A (ok he hA rA)
  have mx1 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hF he
    (by simp [jf,ej.symm,ef.symm]) hV hMask rS rN rA
  have mx2 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hG he
    (by simp [jg,ej.symm,eg.symm]) hV hMask rS rM rA
  have mx3 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hF hG he
    (by simp [fg,ef.symm,eg.symm]) hV hMask rN rM rA
  have rain : pinRainbow S N M A=true := by
    simpa only [ap hj he ej.symm rS rA,ap hF he ef.symm rN rA,ap hG he eg.symm rM rA,
      mx1,mx2,mx3,Bool.and_self,Bool.not_true,Bool.false_or] using ca
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha hj hF hG he
    (by simp [jf,jg,ej.symm,fg,ef.symm,eg.symm])
    (pin_rainbow_lift (sup _) (sup _) (sup _) (sup _) rS rN rM rA rain)

#print axioms physical_loose_5443_of_checkTable
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
