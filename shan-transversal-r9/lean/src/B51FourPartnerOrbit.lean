import B51FourAnchorSymmetry
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open B50Common RainbowB49
set_option maxRecDepth 16384

def available (pool : List Nat) (i : Nat) := pool.filter (fun m=>m.testBit i)
def increasing : Nat→List Nat→List (List Nat)
  | 0, _ => [[]]
  | n+1,xs => xs.flatMap (fun x=>(increasing n (xs.filter (fun y=>decide (x<y)))).map (x::·))
theorem inc_mem {xs pool : List Nat} (hs : xs.Pairwise (·<·)) (hh : xs⊆pool) :
    xs∈increasing xs.length pool := by
  induction xs generalizing pool with
  | nil => simp [increasing]
  | cons a as ih =>
    have hlt := (List.pairwise_cons.mp hs).1
    apply List.mem_flatMap.mpr
    refine ⟨a, hh List.mem_cons_self, List.mem_map.mpr ⟨as,?_,rfl⟩⟩
    exact ih (List.pairwise_cons.mp hs).2 (fun y hy=>List.mem_filter.mpr
      ⟨hh (List.mem_cons_of_mem a hy),decide_eq_true (hlt y hy)⟩)

def tableTransform (pool : List Nat) (packed m : Nat) := (packed >>> (10*pool.idxOf m)) &&& 1023

structure Act where
  P : List Nat
  fw : Nat
  bw : Nat

def Act.ok (z : Act) (canon pool : List Nat) (i : Nat) : Bool :=
  let f := tableTransform pool z.fw
  let g := tableTransform pool z.bw
  decide (z.P.Perm (List.range 10)) && decide (coord z.P i=i) &&
  canon.all (fun b=>pool.contains b) &&
  pool.all (fun b=>decide (b<1024) && pool.contains (f b) && decide (g (f b)=b) &&
    (List.range 10).all (fun j=>decide ((f b).testBit j=b.testBit (coord z.P j)))) &&
  decide ((canon.map f).Perm canon)
theorem act_sym {z : Act} {canon pool : List Nat} {i : Nat} (h : z.ok canon pool i=true) :
    Sym pool canon z.P (tableTransform pool z.fw) (tableTransform pool z.bw) ∧ coord z.P i=i := by
  simp only [Act.ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hp,hi⟩,hsub⟩,hf⟩,hm⟩ := h
  refine ⟨⟨hp,fun _ hb=>hsub _ hb,fun m hb=>(hf m hb).1.1.1,fun m hb=>(hf m hb).1.1.2,
    fun m hb=>(hf m hb).1.2,fun m hb j hj=>(hf m hb).2 j (List.mem_range.mpr hj),hm⟩,hi⟩

structure Entry where
  key : List Nat
  rep : List Nat
  act : Act

def Entry.ok (e : Entry) (pool : List Nat) (reps : List (List Nat)) : Bool :=
  reps.contains e.rep && decide (e.rep.Pairwise (·<·)) &&
    decide ((e.key.map (tableTransform pool e.act.fw)).Perm e.rep)

def keyUnits (rep : List Nat) : List Pick := (List.range rep.length).map (fun j=>(j,rep[j]?.getD 0))

theorem chosen_units {canon : List Nat} {rs : List (List Nat)} {i : Nat} (h : AnchorSpec canon rs)
    (hi : i<10) (hz : canon.countP (fun b=>b.testBit i)=0) :
    ∀ p∈keyUnits (rs.map (pivot i)),chosen rs p := by
  rintro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hLen : j<rs.length := by simpa using List.mem_range.mp hj
  refine ⟨hLen,?_⟩
  simp only [List.getElem?_map,List.getElem?_eq_getElem hLen,Option.map_some,Option.getD_some,row_eq hLen]
  exact (pivot_found h hi hz (List.getElem_mem hLen)).1

def orbitCoverage (pool : List Nat) (i : Nat) (T : List Entry) :=
  (increasing 4 (available pool i)).all (fun ks=> (T.map Entry.key).contains ks)

theorem orbitCut {canon pool : List Nat} {rs : List (List Nat)} {i : Nat}
    {T : List Entry} {reps : List (List Nat)}
    (h : AnchorSpec canon rs) (hc : Covers pool rs) (hi : i<10) (hz : canon.countP (fun b=>b.testBit i)=0)
    (cov : orbitCoverage pool i T=true)
    (acts : ∀ e∈T,e.act.ok canon pool i=true) (images : ∀ e∈T,e.ok pool reps=true) :
    ∃ r∈reps,∃ ss,AnchorSpec canon ss ∧ Sorted i ss ∧ ∀ p∈keyUnits r,chosen ss p := by
  obtain ⟨ss,pp,hs,hso⟩ := sortAnchors h hi hz
  let ks := ss.map (pivot i)
  have hsLen : ks.length=4 := (List.length_map _).trans hs.num
  have hks : ks.Pairwise (·<·) := List.pairwise_map.mpr hso
  have coverS : Covers pool ss := fun a ha=>hc a (pp.subset ha)
  have ok : ks ⊆available pool i := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hx,hb⟩ := pivot_found hs hi hz ha
    exact List.mem_filter.mpr ⟨coverS a ha hx,hb⟩
  have occ := inc_mem hks ok
  rw [hsLen] at occ
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp cov ks occ))
  obtain ⟨hsym,hfix⟩ := act_sym (acts e he)
  have hi' := images e he
  simp only [Entry.ok,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at hi'
  obtain ⟨⟨repM,repSort⟩,moveK⟩ := hi'
  rw [hkey] at moveK
  let f := tableTransform pool e.act.fw
  let rr := ss.map (List.map f)
  have hrr : AnchorSpec canon rr := sym_anchor hsym hs coverS
  have eqkeys : rr.map (pivot i)=ks.map f := by
    simp only [rr,ks,List.map_map]
    apply List.map_congr_left
    intro a ha
    have hpivot := pivot_found hs hi hz ha
    have hRow : a.map f∈rr := List.mem_map_of_mem ha
    have hh := pivot_found hrr hi hz hRow
    have hb : (f (pivot i a)).testBit i=true := by rw [hsym.bits _ (coverS a ha hpivot.1) i hi,hfix]; exact hpivot.2
    exact one_pivot hrr hi hRow hh.1 (List.mem_map_of_mem hpivot.1) hh.2 hb
  obtain ⟨ss',hpp,hh,ssort⟩ := sortAnchors hrr hi hz
  have hp' := hpp.map (pivot i)
  rw [eqkeys] at hp'
  have hs' : (ss'.map (pivot i)).Pairwise (·<·) := List.pairwise_map.mpr ssort
  have eq := List.Perm.eq_of_pairwise (fun a b _ _ (x:a<b) (y:b<a)=>by omega) hs' repSort (hp'.trans moveK)
  refine ⟨e.rep,repM,ss',hh,ssort,?_⟩
  rw [←eq]
  exact chosen_units hh hi hz
#print axioms orbitCut
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
