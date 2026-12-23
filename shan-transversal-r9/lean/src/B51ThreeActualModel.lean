import B51Four5444PinIntegrated
set_option autoImplicit false
set_option maxHeartbeats 5000000
macro "b51TriPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_at_most_one_common" => b51TriPriv% ShanRankNineArithmetic.at_most_one_common

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

def tripleIncidenceCode (x y z : Nat) (e : List Nat) : Nat :=
  (if x∈e then 1 else 0) + (if y∈e then 2 else 0) + (if z∈e then 4 else 0)

theorem tripleIncidenceCode_facts (x y z : Nat) (e : List Nat) :
    tripleIncidenceCode x y z e < 8 ∧
      (tripleIncidenceCode x y z e).testBit 0=decide (x∈e) ∧
      (tripleIncidenceCode x y z e).testBit 1=decide (y∈e) ∧
      (tripleIncidenceCode x y z e).testBit 2=decide (z∈e) := by
  by_cases hx : x∈e <;> by_cases hy : y∈e <;> by_cases hz : z∈e <;>
    simp [tripleIncidenceCode,hx,hy,hz] <;> decide

def commonTripleWord : List Nat := [7,1,1,2,2,4,4,0,0,0]
def looseTripleWord : List Nat := [3,5,1,6,2,4,0,0,0,0]

def CodeTally (v : List Nat) : Prop :=
    v.length=v.count 0+v.count 1+v.count 2+v.count 3+v.count 4+v.count 5+v.count 6+v.count 7 ∧
    v.countP (fun k=>k.testBit 0)=v.count 1+v.count 3+v.count 5+v.count 7 ∧
    v.countP (fun k=>k.testBit 1)=v.count 2+v.count 3+v.count 6+v.count 7 ∧
    v.countP (fun k=>k.testBit 2)=v.count 4+v.count 5+v.count 6+v.count 7 ∧
    v.countP (fun k=>k.testBit 0 && k.testBit 1)=v.count 3+v.count 7 ∧
    v.countP (fun k=>k.testBit 0 && k.testBit 2)=v.count 5+v.count 7 ∧
    v.countP (fun k=>k.testBit 1 && k.testBit 2)=v.count 6+v.count 7

theorem code_tally (v : List Nat) (h : ∀ k∈v,k<8) : CodeTally v := by
  induction v with
  | nil => simp [CodeTally]
  | cons k v ih =>
    obtain ⟨hN,h0,h1,h2,h01,h02,h12⟩ := ih (fun l hl=>h l (List.mem_cons_of_mem _ hl))
    simp only [Nat.testBit_zero] at h0 h01 h02
    have hk := h k List.mem_cons_self
    have hs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
    unfold CodeTally
    simp only [List.length_cons,List.count_cons,List.countP_cons]
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide <;> omega

theorem normalized_code_word {v : List Nat}
    (h : ∀ k∈v,k<8) (hN : v.length=10)
    (h0 : v.countP (fun k=>k.testBit 0)=3)
    (h1 : v.countP (fun k=>k.testBit 1)=3)
    (h2 : v.countP (fun k=>k.testBit 2)=3)
    (h01 : v.countP (fun k=>k.testBit 0 && k.testBit 1)=1)
    (h02 : v.countP (fun k=>k.testBit 0 && k.testBit 2)=1)
    (h12 : v.countP (fun k=>k.testBit 1 && k.testBit 2)=1) :
    v.Perm commonTripleWord ∨ v.Perm looseTripleWord := by
  obtain ⟨hN',h0',h1',h2',h01',h02',h12'⟩ := code_tally v h
  have h7 : v.count 7=1 ∨ v.count 7=0 := by omega
  have hOut (k : Nat) (hk : ¬k<8) : v.count k=0 :=
    List.count_eq_zero.mpr (fun hh=>hk (h k hh))
  rcases h7 with h7|h7
  · left
    apply List.perm_iff_count.mpr
    intro k
    by_cases hk : k<8
    · have hs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [commonTripleWord] <;> omega
    · rw [hOut k hk]
      apply Eq.symm
      apply List.count_eq_zero.mpr
      intro hm
      have hi := (by decide : ∀ z∈commonTripleWord,z<8)
      exact hk (hi k hm)
  · right
    apply List.perm_iff_count.mpr
    intro k
    by_cases hk : k<8
    · have hs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [looseTripleWord] <;> omega
    · rw [hOut k hk]
      apply Eq.symm
      apply List.count_eq_zero.mpr
      intro hm
      have hi := (by decide : ∀ z∈looseTripleWord,z<8)
      exact hk (hi k hm)

theorem permute_labels_for_word {α : Type} [DecidableEq α] (code : α→Nat)
    (U : List α) (w : List Nat) (hw : (U.map code).Perm w) :
    ∃ V : List α, V.Perm U ∧ V.map code=w := by
  induction w generalizing U with
  | nil =>
    have hU : U=[] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hw.length_eq)
    exact ⟨[],List.Perm.of_eq hU.symm,rfl⟩
  | cons b w ih =>
    have hb : b∈U.map code := hw.symm.subset List.mem_cons_self
    obtain ⟨u,hu,huc⟩ := List.mem_map.mp hb
    have hU := List.perm_cons_erase hu
    have hTail : ((U.erase u).map code).Perm w := by
      have h := (hU.map code).symm.trans hw
      rw [List.map_cons,huc] at h
      exact h.cons_inv
    obtain ⟨V,hV,hCode⟩ := ih _ hTail
    exact ⟨u::V,(hV.cons u).trans hU.symm,by simp [huc,hCode]⟩

def physicalTripleMask (x : Nat) : List (List Nat) → Nat
  | [] => 0
  | e::V => (if x∈e then 1 else 0)+2*physicalTripleMask x V

def codeColumnMask (i : Nat) : List Nat → Nat
  | [] => 0
  | v::V => (if v.testBit i then 1 else 0)+2*codeColumnMask i V

theorem physicalTripleMask_eq_column (x i : Nat) (code : List Nat → Nat)
    (h : ∀ e,(code e).testBit i=decide (x∈e)) (V : List (List Nat)) :
    physicalTripleMask x V=codeColumnMask i (V.map code) := by
  induction V with
  | nil => rfl
  | cons e V ih => simp [physicalTripleMask,codeColumnMask,ih,h]

theorem physicalTripleMask_bit_at (x : Nat) (V : List (List Nat)) (i : Nat)
    (hi : i<V.length) : (physicalTripleMask x V).testBit i=decide (x∈V[i]) := by
  induction V generalizing i with
  | nil => simp at hi
  | cons w V ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have hh : physicalTripleMask x (w::V) % 2=(if x∈w then 1 else 0) := by
        unfold physicalTripleMask
        by_cases hx : x∈w <;> simp [hx] <;> omega
      simp [hh]
    | succ i =>
      rw [Nat.testBit_succ]
      have hh : physicalTripleMask x (w::V) / 2=physicalTripleMask x V := by
        change ((if x∈w then 1 else 0)+2*physicalTripleMask x V)/2=physicalTripleMask x V
        by_cases hx : x∈w
        · rw [ite_eq_left hx]
          omega
        · rw [ite_eq_right hx]
          omega
      rw [hh]
      exact ih i (by simpa using hi)

theorem physicalTripleMask_indexed_label (x : Nat) (V : List (List Nat)) {w : List Nat}
    (hw : w∈V) : (physicalTripleMask x V).testBit (V.idxOf w)=true ↔ x∈w := by
  rw [physicalTripleMask_bit_at x V (V.idxOf w) (List.idxOf_lt_length_iff.mpr hw),
    List.getElem_idxOf]
  simp

theorem triple_pair_count_one {K : Hypergraph} (hK : K.Valid)
    {x y : Nat} (hxy : x≠y) (hMeet : ∃ e∈K.edges,x∈e ∧ y∈e) :
    K.edges.countP (fun e=>decide (x∈e ∧ y∈e))=1 := by
  obtain ⟨e,he,hxe,hye⟩ := hMeet
  rw [List.countP_eq_length_filter]
  have p : (K.edges.filter (fun e=>decide (x∈e ∧ y∈e))).Perm [e] := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hK.2.1) (by simp)).mpr
    intro f
    constructor
    · intro hf
      obtain ⟨hfK,hprop⟩ := List.mem_filter.mp hf
      obtain ⟨hxf,hyf⟩ := decide_eq_true_eq.mp hprop
      by_cases hef : e=f
      · simp [hef]
      · exact False.elim (hxy (RT_at_most_one_common hK he hfK hef hxe hye hxf hyf))
    · intro hf
      have hfe : f=e := by simpa using hf
      subst f
      exact List.mem_filter.mpr ⟨he,decide_eq_true ⟨hxe,hye⟩⟩
  exact p.length_eq

theorem list_of_length_three {α : Type} (V : List α) (hn : V.length=3) :
    ∃ x y z, V=[x,y,z] := by
  rcases V with _|⟨x,_|⟨y,_|⟨z,V⟩⟩⟩ <;> simp_all

theorem actual_three_residual_triple_models {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ V x y z, V.Perm K.edges ∧ V.Nodup ∧ V.length=10 ∧ triples7 K=[x,y,z] ∧
      ((V.map (tripleIncidenceCode x y z)=commonTripleWord ∧
        [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=[7,25,97]) ∨
       (V.map (tripleIncidenceCode x y z)=looseTripleWord ∧
        [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=[7,25,42])) := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  change K.edges.length=10 at hmK
  have hLen : (triples7 K).length=3 := by
    simpa only [triples7,degreeCountOn,List.countP_eq_length_filter] using h3
  obtain ⟨x,y,z,hXYZ⟩ := list_of_length_three (triples7 K) hLen
  have hx : x∈triples7 K := by rw [hXYZ]; simp
  have hy : y∈triples7 K := by rw [hXYZ]; simp
  have hz : z∈triples7 K := by rw [hXYZ]; simp
  have hN : ([x,y,z] : List Nat).Nodup := hXYZ ▸ List.filter_sublist.nodup hK.1
  have hxy : x≠y := fun hh=>(List.nodup_cons.mp hN).1 (by simp [hh])
  have hxz : x≠z := fun hh=>(List.nodup_cons.mp hN).1 (by simp [hh])
  have hyz : y≠z := fun hh=>(List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [hh])
  let code := tripleIncidenceCode x y z
  let A := K.edges.map code
  have hA (k : Nat) (hk : k∈A) : k<8 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hk
    exact (tripleIncidenceCode_facts x y z e).1
  have hA0 : A.countP (fun k=>k.testBit 0)=3 := by
    rw [List.countP_map]
    calc
      _ = K.degree x := by
        apply List.countP_congr
        intro e _
        change (code e).testBit 0=true ↔ decide (x∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.1]
      _ = 3 := (mem_triples7.mp hx).2
  have hA1 : A.countP (fun k=>k.testBit 1)=3 := by
    rw [List.countP_map]
    calc
      _ = K.degree y := by
        apply List.countP_congr
        intro e _
        change (code e).testBit 1=true ↔ decide (y∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.2.1]
      _ = 3 := (mem_triples7.mp hy).2
  have hA2 : A.countP (fun k=>k.testBit 2)=3 := by
    rw [List.countP_map]
    calc
      _ = K.degree z := by
        apply List.countP_congr
        intro e _
        change (code e).testBit 2=true ↔ decide (z∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.2.2]
      _ = 3 := (mem_triples7.mp hz).2
  have hA01 : A.countP (fun k=>k.testBit 0 && k.testBit 1)=1 := by
    rw [List.countP_map]
    calc
      _ = K.edges.countP (fun e=>decide (x∈e ∧ y∈e)) := by
        apply List.countP_congr
        intro e _
        change ((code e).testBit 0 && (code e).testBit 1)=true ↔ decide (x∈e ∧ y∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.1,(tripleIncidenceCode_facts x y z e).2.2.1]
        simp
      _ = 1 := triple_pair_count_one hK hxy
        (residual_10_triples_intersect hH ht hm hQ hQ4 hx hy)
  have hA02 : A.countP (fun k=>k.testBit 0 && k.testBit 2)=1 := by
    rw [List.countP_map]
    calc
      _ = K.edges.countP (fun e=>decide (x∈e ∧ z∈e)) := by
        apply List.countP_congr
        intro e _
        change ((code e).testBit 0 && (code e).testBit 2)=true ↔ decide (x∈e ∧ z∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.1,(tripleIncidenceCode_facts x y z e).2.2.2]
        simp
      _ = 1 := triple_pair_count_one hK hxz
        (residual_10_triples_intersect hH ht hm hQ hQ4 hx hz)
  have hA12 : A.countP (fun k=>k.testBit 1 && k.testBit 2)=1 := by
    rw [List.countP_map]
    calc
      _ = K.edges.countP (fun e=>decide (y∈e ∧ z∈e)) := by
        apply List.countP_congr
        intro e _
        change ((code e).testBit 1 && (code e).testBit 2)=true ↔ decide (y∈e ∧ z∈e)=true
        rw [(tripleIncidenceCode_facts x y z e).2.2.1,(tripleIncidenceCode_facts x y z e).2.2.2]
        simp
      _ = 1 := triple_pair_count_one hK hyz
        (residual_10_triples_intersect hH ht hm hQ hQ4 hy hz)
  have hAL : A.length=10 := by simpa only [A,List.length_map] using hmK
  have hMask (V : List (List Nat)) :
      [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V] =
      [codeColumnMask 0 (V.map code),codeColumnMask 1 (V.map code),codeColumnMask 2 (V.map code)] := by
    rw [physicalTripleMask_eq_column x 0 code (fun e=>(tripleIncidenceCode_facts x y z e).2.1),
      physicalTripleMask_eq_column y 1 code (fun e=>(tripleIncidenceCode_facts x y z e).2.2.1),
      physicalTripleMask_eq_column z 2 code (fun e=>(tripleIncidenceCode_facts x y z e).2.2.2)]
  rcases normalized_code_word hA hAL hA0 hA1 hA2 hA01 hA02 hA12 with hp|hp
  · obtain ⟨V,hV,hWord⟩ := permute_labels_for_word code K.edges commonTripleWord hp
    refine ⟨V,x,y,z,hV,hV.nodup_iff.mpr hK.2.1,hV.length_eq.trans hmK,hXYZ,Or.inl ⟨hWord,?_⟩⟩
    rw [hMask,hWord]
    decide +kernel
  · obtain ⟨V,hV,hWord⟩ := permute_labels_for_word code K.edges looseTripleWord hp
    refine ⟨V,x,y,z,hV,hV.nodup_iff.mpr hK.2.1,hV.length_eq.trans hmK,hXYZ,Or.inr ⟨hWord,?_⟩⟩
    rw [hMask,hWord]
    decide +kernel

#print axioms actual_three_residual_triple_models
#print axioms physicalTripleMask_indexed_label
end ShanRankNineArithmetic.B51Geometry
