import ShanDenseActualIntersectionIncidenceFactors

namespace ShanDenseSemantics.ExactMoment.TriangleDecomposition

abbrev EdgeTriple := Mask × Mask × Mask
abbrev LabelTriple := Label × Label × Label

def cartTriple {α : Type} (L : List α) : List (α × α × α) :=
  L.flatMap fun a => L.flatMap fun b => L.map (fun c => (a,b,c))

theorem mem_cartTriple {α : Type} {L : List α} {a b c : α} :
    (a,b,c) ∈ cartTriple L ↔ a ∈ L ∧ b ∈ L ∧ c ∈ L := by
  unfold cartTriple
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    rcases he with ⟨⟩
    exact ⟨hx,hy,hz⟩
  · rintro ⟨ha,hb,hc⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩

theorem finite_fibers_nodup {α β : Type} {L : List α} {g : α → List β}
    (hN : L.Nodup) (hG : ∀ a ∈ L, (g a).Nodup)
    (hD : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∈ g a, x ∈ g b → a = b) :
    (L.flatMap g).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hNot,hn⟩ := List.nodup_cons.mp hN
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hG a List.mem_cons_self,ih hn (fun b hb => hG b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc x hx hy => hD b (List.mem_cons_of_mem _ hb)
        c (List.mem_cons_of_mem _ hc) x hx hy),?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b,hb,hx'⟩ := List.mem_flatMap.mp hy
    have hab := hD a List.mem_cons_self b (List.mem_cons_of_mem _ hb) x hx hx'
    exact hNot (hab.symm ▸ hb)

theorem cartTriple_nodup {α : Type} {L : List α} (hN : L.Nodup) :
    (cartTriple L).Nodup := by
  unfold cartTriple
  apply finite_fibers_nodup hN
  · intro a ha
    apply finite_fibers_nodup hN
    · intro b hb
      apply List.pairwise_map.mpr
      exact hN.imp (fun hne he => hne (congrArg (fun p : α × α × α => p.2.2) he))
    · intro b hb c hc t ht hu
      obtain ⟨x,hx,he⟩ := List.mem_map.mp ht
      obtain ⟨y,hy,hf⟩ := List.mem_map.mp hu
      exact congrArg (fun p : α × α × α => p.2.1) (he.trans hf.symm)
  · intro a ha b hb t ht hu
    obtain ⟨x,hx,ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy,hu'⟩ := List.mem_flatMap.mp hu
    obtain ⟨c,hc,he⟩ := List.mem_map.mp ht'
    obtain ⟨d,hd,hf⟩ := List.mem_map.mp hu'
    exact congrArg (fun p : α × α × α => p.1) (he.trans hf.symm)

theorem finite_relation_bijection {α β : Type} [Inhabited β] {A : List α} {B : List β}
    (R : α → β → Prop) (hA : A.Nodup) (hB : B.Nodup)
    (ht : ∀ a ∈ A, ∃ b ∈ B, R a b) (hs : ∀ b ∈ B, ∃ a ∈ A, R a b)
    (hf : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, R a b → R a c → b = c)
    (hg : ∀ b ∈ B, ∀ a ∈ A, ∀ c ∈ A, R a b → R c b → a = c) :
    A.length = B.length := by
  classical
  let f (a : α) : β := if h : a ∈ A then Classical.choose (ht a h) else default
  have hF (a : α) (ha : a ∈ A) : f a ∈ B ∧ R a (f a) := by
    simpa [f,ha] using Classical.choose_spec (ht a ha)
  have hm : (A.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hA
    intro x y hx hy hxy he
    exact hxy (hg (f x) (hF x hx).1 x hx y hy (hF x hx).2 (he ▸ (hF y hy).2))
  have hP : (A.map f).Perm B := by
    apply (List.perm_ext_iff_of_nodup hm hB).mpr
    intro b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact (hF a ha).1
    · intro hb
      obtain ⟨a,ha,hr⟩ := hs b hb
      exact List.mem_map.mpr ⟨a,ha,hf a ha (f a) (hF a ha).1 b hb (hF a ha).2 hr⟩
  simpa only [List.length_map] using hP.length_eq

def commonPoint (p : Label) (t : EdgeTriple) : Prop :=
  bit t.1 p ∧ bit t.2.1 p ∧ bit t.2.2 p

def concurrentB (t : EdgeTriple) : Bool :=
  (List.finRange 14).any (fun p => t.1.testBit p.val && t.2.1.testBit p.val && t.2.2.testBit p.val)

theorem concurrentB_spec {t : EdgeTriple} : concurrentB t = true ↔ ∃ p, commonPoint p t := by
  simp [concurrentB,Bool.and_eq_true,commonPoint,bit,and_assoc]

def orderedEdgeTriangles (F : List Mask) : List EdgeTriple :=
  (cartTriple F).filter threeIntersectionsB

def looseEdgeTriangles (F : List Mask) : List EdgeTriple :=
  (orderedEdgeTriangles F).filter (fun t => !concurrentB t)

theorem mem_orderedEdgeTriangles {F : List Mask} {a b c : Mask} :
    (a,b,c) ∈ orderedEdgeTriangles F ↔
      a ∈ F ∧ b ∈ F ∧ c ∈ F ∧
        intersectionEdgeB a b = true ∧ intersectionEdgeB a c = true ∧ intersectionEdgeB b c = true := by
  simp [orderedEdgeTriangles,mem_cartTriple,threeIntersectionsB,Bool.and_eq_true,and_assoc]

theorem mem_looseEdgeTriangles {F : List Mask} {t : EdgeTriple} :
    t ∈ looseEdgeTriangles F ↔ t ∈ orderedEdgeTriangles F ∧ ¬∃ p, commonPoint p t := by
  simp [looseEdgeTriangles,Bool.eq_false_iff,concurrentB_spec]

def labelDistinctB (p : LabelTriple) : Bool :=
  decide (p.1 ≠ p.2.1) && decide (p.1 ≠ p.2.2) && decide (p.2.1 ≠ p.2.2)

def usedLabelTriangleB (F : List Mask) (p : LabelTriple) : Bool :=
  labelDistinctB p && pairUsedB F p.1 p.2.1 &&
    pairUsedB F p.1 p.2.2 && pairUsedB F p.2.1 p.2.2

def orderedUsedTriangles (F : List Mask) : List LabelTriple :=
  (cartTriple (List.finRange 14)).filter (usedLabelTriangleB F)

def onOneBlock (e : Mask) (p : LabelTriple) : Prop :=
  bit e p.1 ∧ bit e p.2.1 ∧ bit e p.2.2

def originalBlockB (F : List Mask) (p : LabelTriple) : Bool :=
  F.any (fun e => e.testBit p.1.val && e.testBit p.2.1.val && e.testBit p.2.2.val)

theorem originalBlockB_spec {F : List Mask} {p : LabelTriple} :
    originalBlockB F p = true ↔ ∃ e ∈ F, onOneBlock e p := by
  simp [originalBlockB,onOneBlock,Bool.and_eq_true,and_assoc,bit]

def looseUsedTriangles (F : List Mask) : List LabelTriple :=
  (orderedUsedTriangles F).filter (fun p => !originalBlockB F p)

theorem mem_orderedUsedTriangles {F : List Mask} {x y z : Label} :
    (x,y,z) ∈ orderedUsedTriangles F ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      pairUsedB F x y = true ∧ pairUsedB F x z = true ∧ pairUsedB F y z = true := by
  simp [orderedUsedTriangles,mem_cartTriple,usedLabelTriangleB,labelDistinctB,
    List.mem_finRange,Bool.and_eq_true,and_assoc]

theorem mem_looseUsedTriangles {F : List Mask} {p : LabelTriple} :
    p ∈ looseUsedTriangles F ↔ p ∈ orderedUsedTriangles F ∧ ¬∃ e ∈ F, onOneBlock e p := by
  simp [looseUsedTriangles,Bool.eq_false_iff,originalBlockB_spec]

/-- Coordinates x,y,z are, in order, the intersection labels of ab, ac, bc.
    Conversely the edge coordinates a,b,c contain xy, xz, yz. -/
def IntersectsAs (t : EdgeTriple) (p : LabelTriple) : Prop :=
  bit t.1 p.1 ∧ bit t.2.1 p.1 ∧ bit t.1 p.2.1 ∧
    bit t.2.2 p.2.1 ∧ bit t.2.1 p.2.2 ∧ bit t.2.2 p.2.2

theorem edge_unique_on_pair {F : List Mask} (hl : Linear F) {a b : Mask}
    (ha : a ∈ F) (hb : b ∈ F) {p q : Label} (hpq : p ≠ q)
    (hap : bit a p) (hbp : bit b p) (haq : bit a q) (hbq : bit b q) : a = b := by
  by_cases h : a = b
  · exact h
  · exact False.elim (hpq (hl a ha b hb h p q hap hbp haq hbq))

private theorem edge_intersection_of_label {a b : Mask} (ha : triple a) (hne : a ≠ b)
    {x : Label} (haX : bit a x) (hbX : bit b x) : intersectionEdgeB a b = true :=
  intersectionEdgeB_eq_true.mpr ⟨hne,fun h => no_common_of_disjoint ha.1 h haX hbX⟩

theorem looseEdge_has_label_triangle {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) {t : EdgeTriple} (ht : t ∈ looseEdgeTriangles F) :
    ∃ p ∈ looseUsedTriangles F, IntersectsAs t p := by
  rcases t with ⟨a,b,c⟩
  obtain ⟨he,hno⟩ := mem_looseEdgeTriangles.mp ht
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := mem_orderedEdgeTriangles.mp he
  obtain ⟨x,haX,hbX⟩ := common_label_of_not_disjoint (htr a ha).1 (intersectionEdgeB_eq_true.mp hab).2
  obtain ⟨y,haY,hcY⟩ := common_label_of_not_disjoint (htr a ha).1 (intersectionEdgeB_eq_true.mp hac).2
  obtain ⟨z,hbZ,hcZ⟩ := common_label_of_not_disjoint (htr b hb).1 (intersectionEdgeB_eq_true.mp hbc).2
  have hxy : x ≠ y := by
    intro hh; subst y; exact hno ⟨x,haX,hbX,hcY⟩
  have hxz : x ≠ z := by
    intro hh; subst z; exact hno ⟨x,haX,hbX,hcZ⟩
  have hyz : y ≠ z := by
    intro hh; subst z; exact hno ⟨y,haY,hbZ,hcY⟩
  refine ⟨(x,y,z),mem_looseUsedTriangles.mpr ⟨mem_orderedUsedTriangles.mpr
    ⟨hxy,hxz,hyz,pairUsedB_eq_true.mpr ⟨a,ha,haX,haY⟩,
      pairUsedB_eq_true.mpr ⟨b,hb,hbX,hbZ⟩,pairUsedB_eq_true.mpr ⟨c,hc,hcY,hcZ⟩⟩,?_⟩,
    haX,hbX,haY,hcY,hbZ,hcZ⟩
  rintro ⟨e,he,heX,heY,heZ⟩
  have heq := edge_unique_on_pair hl he ha hxy heX haX heY haY
  subst e
  exact hno ⟨z,heZ,hbZ,hcZ⟩

theorem looseUsed_has_edge_triangle {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) {p : LabelTriple} (hp : p ∈ looseUsedTriangles F) :
    ∃ t ∈ looseEdgeTriangles F, IntersectsAs t p := by
  rcases p with ⟨x,y,z⟩
  obtain ⟨hp,hno⟩ := mem_looseUsedTriangles.mp hp
  obtain ⟨hxy,hxz,hyz,hXY,hXZ,hYZ⟩ := mem_orderedUsedTriangles.mp hp
  obtain ⟨a,ha,haX,haY⟩ := pairUsedB_eq_true.mp hXY
  obtain ⟨b,hb,hbX,hbZ⟩ := pairUsedB_eq_true.mp hXZ
  obtain ⟨c,hc,hcY,hcZ⟩ := pairUsedB_eq_true.mp hYZ
  have hab : a ≠ b := by
    intro hh; subst b; exact hno ⟨a,ha,haX,haY,hbZ⟩
  have hac : a ≠ c := by
    intro hh; subst c; exact hno ⟨a,ha,haX,haY,hcZ⟩
  have hbc : b ≠ c := by
    intro hh; subst c; exact hno ⟨b,hb,hbX,hcY,hbZ⟩
  refine ⟨(a,b,c),mem_looseEdgeTriangles.mpr ⟨mem_orderedEdgeTriangles.mpr
    ⟨ha,hb,hc,edge_intersection_of_label (htr a ha) hab haX hbX,
      edge_intersection_of_label (htr a ha) hac haY hcY,
      edge_intersection_of_label (htr b hb) hbc hbZ hcZ⟩,?_⟩,
    haX,hbX,haY,hcY,hbZ,hcZ⟩
  rintro ⟨u,haU,hbU,hcU⟩
  have hE : u = x := hl a ha b hb hab u x haU hbU haX hbX
  subst u
  exact hno ⟨c,hc,hcU,hcY,hcZ⟩

theorem loose_triangle_count_eq {F : List Mask}
    (hN : F.Nodup) (htr : ∀ e ∈ F, triple e) (hl : Linear F) :
    (looseEdgeTriangles F).length = (looseUsedTriangles F).length := by
  apply finite_relation_bijection IntersectsAs
  · exact ((cartTriple_nodup hN).filter _).filter _
  · exact ((cartTriple_nodup (List.nodup_finRange 14)).filter _).filter _
  · exact fun _ ht => looseEdge_has_label_triangle htr hl ht
  · exact fun _ hp => looseUsed_has_edge_triangle htr hl hp
  · rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' h1 h2
    obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := mem_orderedEdgeTriangles.mp (mem_looseEdgeTriangles.mp ht).1
    rcases h1 with ⟨haX,hbX,haY,hcY,hbZ,hcZ⟩
    rcases h2 with ⟨haX',hbX',haY',hcY',hbZ',hcZ'⟩
    have ex := hl a ha b hb (intersectionEdgeB_eq_true.mp hab).1 x x' haX hbX haX' hbX'
    have ey := hl a ha c hc (intersectionEdgeB_eq_true.mp hac).1 y y' haY hcY haY' hcY'
    have ez := hl b hb c hc (intersectionEdgeB_eq_true.mp hbc).1 z z' hbZ hcZ hbZ' hcZ'
    simp [ex,ey,ez]
  · rintro ⟨x,y,z⟩ hp ⟨a,b,c⟩ ht ⟨a',b',c'⟩ ht' h1 h2
    obtain ⟨hxy,hxz,hyz,hXY,hXZ,hYZ⟩ := mem_orderedUsedTriangles.mp (mem_looseUsedTriangles.mp hp).1
    obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := mem_orderedEdgeTriangles.mp (mem_looseEdgeTriangles.mp ht).1
    obtain ⟨ha',hb',hc',hab',hac',hbc'⟩ := mem_orderedEdgeTriangles.mp (mem_looseEdgeTriangles.mp ht').1
    rcases h1 with ⟨haX,hbX,haY,hcY,hbZ,hcZ⟩
    rcases h2 with ⟨haX',hbX',haY',hcY',hbZ',hcZ'⟩
    have ea := edge_unique_on_pair hl ha ha' hxy haX haX' haY haY'
    have eb := edge_unique_on_pair hl hb hb' hxz hbX hbX' hbZ hbZ'
    have ec := edge_unique_on_pair hl hc hc' hyz hcY hcY' hcZ hcZ'
    simp [ea,eb,ec]

#print axioms looseEdge_has_label_triangle
#print axioms looseUsed_has_edge_triangle
#print axioms loose_triangle_count_eq
end ShanDenseSemantics.ExactMoment.TriangleDecomposition

