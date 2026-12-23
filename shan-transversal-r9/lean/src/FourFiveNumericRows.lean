import Std
set_option maxRecDepth 10000
namespace ShanRankNineArithmetic.B51Geometry.FourFiveNum

def canon : List Nat := [13,22,42,49,67]
def low : List Nat := List.range 10
def bitsCovered (ms : List Nat) := low.countP (fun i => ms.any (fun m => m.testBit i))
def overlap (a b : Nat) := low.countP (fun i => a.testBit i && b.testBit i)
def load (i : Nat) := canon.countP (fun m => m.testBit i)
def maskOK (b : Nat) := (bitsCovered [b] == 2 && canon.all (fun t => overlap b t ≤ 1)) || canon.contains b
def pool : List Nat := [13, 22, 24, 36, 42, 49, 67, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768]

private theorem chunk0 : (List.range' 0 64).filter maskOK = [13, 22, 24, 36, 42, 49] := by decide +kernel
private theorem chunk1 : (List.range' 64 64).filter maskOK = [67, 68, 72, 80, 96] := by decide +kernel
private theorem chunk2 : (List.range' 128 64).filter maskOK = [129, 130, 132, 136, 144, 160] := by decide +kernel
private theorem chunk3 : (List.range' 192 64).filter maskOK = [192] := by decide +kernel
private theorem chunk4 : (List.range' 256 64).filter maskOK = [257, 258, 260, 264, 272, 288] := by decide +kernel
private theorem chunk5 : (List.range' 320 64).filter maskOK = [320] := by decide +kernel
private theorem chunk6 : (List.range' 384 64).filter maskOK = [384] := by decide +kernel
private theorem chunk7 : (List.range' 448 64).filter maskOK = [] := by decide +kernel
private theorem chunk8 : (List.range' 512 64).filter maskOK = [513, 514, 516, 520, 528, 544] := by decide +kernel
private theorem chunk9 : (List.range' 576 64).filter maskOK = [576] := by decide +kernel
private theorem chunk10 : (List.range' 640 64).filter maskOK = [640] := by decide +kernel
private theorem chunk11 : (List.range' 704 64).filter maskOK = [] := by decide +kernel
private theorem chunk12 : (List.range' 768 64).filter maskOK = [768] := by decide +kernel
private theorem chunk13 : (List.range' 832 64).filter maskOK = [] := by decide +kernel
private theorem chunk14 : (List.range' 896 64).filter maskOK = [] := by decide +kernel
private theorem chunk15 : (List.range' 960 64).filter maskOK = [] := by decide +kernel
private theorem range_split : List.range 1024 = (List.range' 0 64) ++ (List.range' 64 64) ++ (List.range' 128 64) ++ (List.range' 192 64) ++ (List.range' 256 64) ++ (List.range' 320 64) ++ (List.range' 384 64) ++ (List.range' 448 64) ++ (List.range' 512 64) ++ (List.range' 576 64) ++ (List.range' 640 64) ++ (List.range' 704 64) ++ (List.range' 768 64) ++ (List.range' 832 64) ++ (List.range' 896 64) ++ (List.range' 960 64) := by decide +kernel
theorem pool_eq : pool = (List.range 1024).filter maskOK := by
  rw [range_split]
  simp only [List.filter_append,chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15]
  rfl
def zeroMust (i : Nat) : Bool := load i == 0
def covers (b : Nat) (I : List Nat) : Bool := low.all (fun i => !b.testBit i || I.contains i)

structure RowSpec (R : List Nat) : Prop where
  nodup : R.Nodup
  valid : ∀ b ∈ R, b < 1024 ∧
    ((bitsCovered [b] = 2 ∧ ∀ t ∈ canon, overlap b t ≤ 1) ∨ b ∈ canon)
  disj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ i < 10, a.testBit i = true → b.testBit i = false
  zero : ∀ i < 10, load i = 0 → ∃ b ∈ R, b.testBit i = true

-- Include exactly those disjoint non-singleton blocks tagged by their first available bit.
def generate : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => [[]]
  | n+1, i::is =>
    (if zeroMust i then [] else generate n is) ++
    (pool.filter (fun b => b.testBit i && covers b (i::is))).flatMap fun b =>
      (generate n (is.filter fun j => !b.testBit j)).map (b::·)

def roster := generate 10 low

theorem pool_mem_of_valid {R : List Nat} (h : RowSpec R) {b : Nat} (hb : b ∈ R) :
    b ∈ pool := by
  rw [pool_eq]
  obtain ⟨hh, ⟨h1,h2⟩ | h2⟩ := h.valid b hb
  · refine List.mem_filter.mpr ⟨List.mem_range.mpr hh,?_⟩
    unfold maskOK
    apply Bool.or_eq_true_iff.mpr
    left
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h1,
      List.all_eq_true.mpr fun t ht => decide_eq_true (h2 _ ht)⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hh,
      Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr h2))⟩

private theorem pool_nonempty_support : pool.all (fun b => low.any (fun i => b.testBit i)) = true := by
  decide +kernel

private theorem empty_of_no_labels {I R : List Nat} (hPool : R ⊆ pool)
  (hSub : ∀ b ∈ R, ∀ i < 10, b.testBit i = true → i ∈ I) (he : I = []) : R = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp (List.all_eq_true.mp pool_nonempty_support _ (hPool hb))
  have hJ := hSub b hb j (List.mem_range.mp hj) hj'
  simp [he] at hJ

theorem full_generator_cover {n : Nat} {I R : List Nat}
    (hL : I.length ≤ n)
    (hPool : R ⊆ pool) (hN : R.Nodup)
    (hI : ∀ i ∈ I, i < 10)
    (hSub : ∀ b ∈ R, ∀ i < 10, b.testBit i = true → i ∈ I)
    (hDis : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ i < 10, a.testBit i = true → b.testBit i = false)
    (hZero : ∀ i ∈ I, load i = 0 → ∃ b ∈ R, b.testBit i = true) :
    ∃ S ∈ generate n I, S.Perm R := by
  induction n generalizing I R with
  | zero =>
    have he : I = [] := by cases I <;> simp_all
    have hr := empty_of_no_labels hPool hSub he
    subst R
    subst I
    exact ⟨[],by simp [generate],.refl _⟩
  | succ n ih =>
    cases I with
    | nil =>
      have hr := empty_of_no_labels hPool hSub rfl
      subst R
      exact ⟨[],by simp [generate],.refl _⟩
    | cons i is =>
      have hi : i < 10 := hI i List.mem_cons_self
      have his : ∀ j ∈ is, j < 10 := fun j hj => hI j (List.mem_cons_of_mem _ hj)
      have hlen : is.length ≤ n := by simp at hL; omega
      by_cases occ : ∃ b ∈ R, b.testBit i = true
      · obtain ⟨b,hb,hit⟩ := occ
        have hbPool := hPool hb
        have hc : covers b (i::is) = true := by
          apply List.all_eq_true.mpr
          intro j hj
          by_cases hj' : b.testBit j = true
          · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (hSub b hb j (List.mem_range.mp hj) hj')))
          · simp [show b.testBit j = false by simpa using hj']
        let J := is.filter (fun j => !b.testBit j)
        have lenJ : J.length ≤ n := Nat.le_trans (List.length_filter_le _ _) hlen
        have hjR : R.erase b ⊆ R := by intro a ha; exact List.mem_of_mem_erase ha
        have hSub' : ∀ a ∈ R.erase b, ∀ j < 10, a.testBit j = true → j ∈ J := by
          intro a ha j hj ht
          have ab : a ≠ b := (hN.mem_erase_iff.mp ha).1
          have nei := hDis a (hjR ha) b hb ab j hj ht
          have is' := (List.mem_cons.mp (hSub a (hjR ha) j hj ht)).resolve_left (by
            intro eq; subst j; rw [hit] at nei; contradiction)
          exact List.mem_filter.mpr ⟨is',by simp [nei]⟩
        have hzero' : ∀ j ∈ J, load j = 0 → ∃ a ∈ R.erase b, a.testBit j = true := by
          intro j hj hz
          obtain ⟨hjIs,hjB⟩ := List.mem_filter.mp hj
          obtain ⟨a,ha,ha'⟩ := hZero j (List.mem_cons_of_mem _ hjIs) hz
          refine ⟨a,hN.mem_erase_iff.mpr ⟨?_,ha⟩,ha'⟩
          intro eq
          subst a
          simp [ha'] at hjB
        obtain ⟨T,hT,pt⟩ := ih lenJ (hjR.trans hPool) (hN.erase _)
          (fun j hj => his j ((List.mem_filter.mp hj).1)) hSub'
          (fun a ha c hC neq => hDis a (hjR ha) c (hjR hC) neq) hzero'
        refine ⟨b::T,?_,(pt.cons b).trans (List.perm_cons_erase hb).symm⟩
        rw [generate]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        exact ⟨b,List.mem_filter.mpr ⟨hbPool,by simp [hit,hc]⟩,
          List.mem_map.mpr ⟨T,hT,rfl⟩⟩
      · have hz : zeroMust i = false := by
          unfold zeroMust
          by_cases hz' : load i = 0
          · exact (occ (hZero i List.mem_cons_self hz')).elim
          · simp [hz']
        have hh : ∀ b ∈ R, ∀ j < 10, b.testBit j = true → j ∈ is := by
          intro b hb j hj ht
          have hh := List.mem_cons.mp (hSub b hb j hj ht)
          exact hh.resolve_left (fun eq => occ ⟨b,hb,by simpa only [eq] using ht⟩)
        obtain ⟨T,hT,hp⟩ := ih hlen hPool hN his hh hDis
          (fun j hj => hZero j (List.mem_cons_of_mem _ hj))
        refine ⟨T,?_,hp⟩
        simp only [generate,hz,Bool.false_eq_true,ite_false]
        exact List.mem_append_left _ hT

theorem roster_complete {R : List Nat} (h : RowSpec R) :
    ∃ S ∈ roster, S.Perm R :=
  full_generator_cover (by decide) (fun b hb => pool_mem_of_valid h hb) h.nodup
    (fun _ hm => List.mem_range.mp hm) (fun _ _ i hi _ => List.mem_range.mpr hi)
    h.disj (fun i hi => h.zero i (List.mem_range.mp hi))

#print axioms roster_complete
end ShanRankNineArithmetic.B51Geometry.FourFiveNum
