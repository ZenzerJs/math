import B51Four456Relabel
set_option autoImplicit false
set_option maxRecDepth 10000
namespace ShanRankNineArithmetic.B51Geometry.FourSix
def sortN (L : List Nat) : List Nat := L.mergeSort (fun x y=>decide (x≤y))
theorem sortN_perm (L : List Nat) : (sortN L).Perm L := List.mergeSort_perm _ _
theorem sortN_strict {L : List Nat} (hn : L.Nodup) : (sortN L).Pairwise (· < ·) := by
  have hw : (sortN L).Pairwise (fun x y=>decide (x≤y)=true) := List.pairwise_mergeSort (le:=fun a b : Nat=>decide (a≤b))
    (fun _ _ _ a b=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp a) (decide_eq_true_eq.mp b)))
    (fun a b=>by by_cases h:a≤b <;> have := Nat.le_total a b <;> simp_all) L
  have hN := List.nodup_iff_pairwise_ne.mp ((sortN_perm L).nodup_iff.mpr hn)
  exact (hw.and hN).imp (fun ⟨h1,h2⟩=>Nat.lt_of_le_of_ne (decide_eq_true_eq.mp h1) h2)

def sampleOK (t : Nat) (w : List Nat) (m : Nat) : Bool :=
  decide (overlap 10 m m=3) && (List.range w.length).all (fun i=>
    let z := w[i]?.getD 99
    (decide (z≠0) || !(m.testBit i)) && (decide (z≠t) || m.testBit i))
def pool (t : Nat) (w : List Nat) := (List.range 1024).filter (sampleOK t w)
theorem physical_in_pool {t : Nat} {w L : List Nat} (h : MaskSystem t w L) :
    L⊆pool t w := by
  intro m hm
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (h.triples _ hm).1,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.triples _ hm).2,?_⟩⟩
  apply List.all_eq_true.mpr
  intro i hi
  have hw := List.mem_range.mp hi
  have hx := h.columns i hw
  rw [List.getElem?_eq_getElem hw,Option.getD_some]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · by_cases hv : w[i]=0
    · have hz : L.countP (fun p=>p.testBit i)=0 := hx.trans hv
      have hv' := List.countP_eq_zero.mp hz m hm
      simp [hv,hv']
    · simp [hv]
  · by_cases hv : w[i]=t
    · have hf : L.countP (fun p=>p.testBit i)=L.length := (hx.trans hv).trans h.pointCount.symm
      have hh := List.countP_eq_length.mp hf m hm
      simp [hv,hh]
    · simp [hv]

def succPool (p : Nat) (ps : List Nat) := ps.filter (fun q=>decide (p<q ∧ overlap 10 p q=1))

def generate : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,ps => ps.flatMap (fun p=>(generate n (succPool p ps)).map (p::·))

theorem appears {ps L : List Nat} (b : L⊆ps) (hs : L.Pairwise (· < ·))
    (hp : ∀ p∈L, ∀ q∈L, p≠q → overlap 10 p q=1) : L∈generate L.length ps := by
  induction L generalizing ps with
  | nil => simp [generate]
  | cons a as ih =>
    obtain ⟨less,ss⟩ := List.pairwise_cons.mp hs
    apply List.mem_flatMap.mpr
    refine ⟨a,b List.mem_cons_self,List.mem_map.mpr ⟨as,?_,rfl⟩⟩
    refine ih ?_ ss ?_
    · intro q hq
      have hlt := less q hq
      exact List.mem_filter.mpr ⟨b (List.mem_cons_of_mem _ hq),decide_eq_true
        ⟨hlt,hp a List.mem_cons_self q (List.mem_cons_of_mem _ hq) (Nat.ne_of_lt hlt)⟩⟩
    · intro p h q j
      exact hp p (List.mem_cons_of_mem _ h) q (List.mem_cons_of_mem _ j)

def columnOK (w L : List Nat) := (List.range w.length).all (fun i=>
  decide (L.countP (fun p=>p.testBit i) = w[i]?.getD 99))

theorem physical_appears {t : Nat} {w L : List Nat} (h : MaskSystem t w L) :
    sortN L∈generate t (pool t w) ∧ columnOK w (sortN L)=true := by
  have hp := sortN_perm L
  have hl := hp.length_eq.trans h.pointCount
  constructor
  · have hh := appears (ps:=pool t w) (fun _ hm=>physical_in_pool h (hp.subset hm)) (sortN_strict h.distinct)
      (fun p x q y=>h.pairMeet p (hp.subset x) q (hp.subset y))
    rw [hl] at hh
    exact hh
  · apply List.all_eq_true.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    exact decide_eq_true (by rw [List.getElem?_eq_getElem hi',Option.getD_some,hp.countP_eq,h.columns i hi'])

abbrev OrbitTable := List (List Nat × List Nat)
def witnessOK (canon : List Nat) (z : List Nat × List Nat) : Bool :=
  decide (z.2.Perm (List.range 10)) && decide ((z.1.map (move z.2)).Perm canon)
def audit (t : Nat) (w : List Nat) (table : OrbitTable) :=
  (generate t (pool t w)).all (fun L=> !(columnOK w L) || (table.map Prod.fst).contains L)

theorem verified_orbit {t : Nat} {w L canon : List Nat} {tab : OrbitTable}
    (h : MaskSystem t w L) (hk : audit t w tab=true)
    (hc : tab.all (witnessOK canon)=true) :
    ∃ P : List Nat, P.Perm (List.range 10) ∧ (L.map (move P)).Perm canon := by
  obtain ⟨hm,hcol⟩ := physical_appears h
  have hb := List.all_eq_true.mp hk _ hm
  rw [hcol] at hb
  obtain ⟨⟨row,P⟩,htab,hr⟩ := List.mem_map.mp (List.contains_iff_mem.mp hb)
  have hcert := List.all_eq_true.mp hc _ htab
  obtain ⟨hperm,hrep⟩ := Bool.and_eq_true_iff.mp hcert
  change row=sortN L at hr
  subst row
  exact ⟨P,decide_eq_true_eq.mp hperm,((sortN_perm L).symm.map (move P)).trans (decide_eq_true_eq.mp hrep)⟩
end ShanRankNineArithmetic.B51Geometry.FourSix
