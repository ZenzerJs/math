import Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace OML.Four4444

def cap (T W : List Nat) : Bool := (List.range 10).all fun i =>
  decide (W.countP (fun m=>m.testBit i) ≤ T.countP (fun m=>m.testBit i))

theorem cap_prefix {T A B : List Nat} (hc : cap T (A++B)=true) : cap T A=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp hc i hi)
  simp only [List.countP_append] at h
  apply decide_eq_true
  omega

def generate (T pairs : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,pre => [pre.reverse]
  | n+1,lower,pre => (pairs.filter (fun c=>decide (lower≤c) && cap T (pre.reverse++[c]))).flatMap
      (fun c=>generate T pairs n c (c::pre))

theorem generate_complete {T pairs : List Nat} (xs : List Nat) {pre : List Nat} {lower : Nat}
    (hSort : xs.Pairwise (·≤·)) (hL : ∀ x∈xs,lower≤x)
    (hP : xs⊆pairs) (hC : cap T (pre.reverse++xs)=true) :
    pre.reverse++xs∈generate T pairs xs.length lower pre := by
  induction xs generalizing pre lower with
  | nil => simp [generate]
  | cons x xs ih =>
    have hrev : (x::pre).reverse++xs=pre.reverse++(x::xs) := by simp
    rw [List.length_cons,generate]
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_filter.mpr ⟨hP (by simp),Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hL _ (by simp)),?_⟩⟩,?_⟩
    · exact cap_prefix (B:=xs) (by simpa using hC)
    · rw [←hrev]
      exact ih (List.pairwise_cons.mp hSort).2 (List.pairwise_cons.mp hSort).1
        (fun _ hz=>hP (List.mem_cons_of_mem _ hz)) (hrev.symm ▸ hC)

def sort (xs : List Nat) := xs.mergeSort (fun a b=>decide (a≤b))
theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := List.mergeSort_perm _ _
theorem sorted (xs : List Nat) : (sort xs).Pairwise (·≤·) := by
  have h := List.pairwise_mergeSort (le:=fun a b : Nat=>decide (a≤b))
    (fun _ _ _ a b=>decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b=>by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) xs
  simpa only [sort,decide_eq_true_eq] using h

theorem canonical_roster {T pairs W : List Nat} (h4 : W.length=4)
    (hp : W⊆pairs) (hc : cap T W=true) : sort W ∈ generate T pairs 4 0 [] := by
  have hW := sort_perm W
  have hc' : cap T (sort W)=true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true
    rw [hW.countP_eq]
    exact of_decide_eq_true (List.all_eq_true.mp hc i hi)
  have hs := generate_complete (sort W) (pre:=[]) (sorted _) (fun _ _=>Nat.zero_le _)
    (fun _ h=>hp (hW.subset h)) (by simpa using hc')
  simpa only [List.reverse_nil,List.nil_append,hW.length_eq,h4] using hs

def countCodes (w k : Nat) := (List.range (2^w)).filter (fun m=>(List.range w).countP m.testBit==k)
def move (p : List Nat) (m : Nat) := (List.range p.length).foldl
  (fun acc i=>if m.testBit i then acc ||| (1<<< (p[i]?.getD 0)) else acc) 0
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insert x ys
def tinySort : List Nat → List Nat
  | [] => []
  | x::xs => insert x (tinySort xs)
theorem insert_perm (x : Nat) (xs : List Nat) : (insert x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [insert]; split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
theorem tinySort_perm (xs : List Nat) : (tinySort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x (tinySort xs)).trans (.cons x ih)
def images (p W : List Nat) := tinySort (W.map (move p))
def renames (width : Nat) (T p : List Nat) := decide (p.Perm (List.range width)) &&
  decide ((T.map (move p)).Perm T)

end OML.Four4444
