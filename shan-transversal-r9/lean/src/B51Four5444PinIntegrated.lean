import ShanDensePureANormalization
import ShanRankNineB50Classifier
import ShanRankNineA0Matcher
import Std

/- Exact rank-nine necessary arithmetic, not an implementation of the
   structural flag or geometric last-cell proofs. Kernel checked with Lean 4.37.0. -/
namespace ShanRankNineArithmetic

def pairs (x : Nat) : Nat := x * (x - 1) / 2

def cheap (t m d n : Nat) : Bool :=
  decide (1 ≤ d ∧ d ≤ m ∧ 2*t-1 ≤ m ∧ d+2*t-3 ≤ m ∧ m ≤ 1+9*(d-1) ∧
         1+8*d ≤ n ∧ 9*m ≤ n*d ∧ 81*m ≤ n*(m+8)) &&
  (List.range d).all (fun q => decide (18*(q+1)*m ≤ 2*pairs m+n*(q+1)*(q+2)))

def flagOK (t m : Nat) : Bool :=
  !(decide ((6 ≤ t ∧ 11 ≤ m ∧ m ≤ 12) ∨
             (7 ≤ t ∧ 13 ≤ m ∧ m ≤ 15) ∨ (8 ≤ t ∧ 16 ≤ m ∧ m ≤ 20)))

/-- Count histograms, including arbitrary unused vertex slots. -/
def hist : Nat → Nat → Nat → Nat → Bool
  | 0, _, a, b => decide (a = 0 ∧ b = 0)
  | 1, n, a, b => decide (a ≤ n ∧ b = 0)
  | j+2, n, a, b =>
    let d := j+2
    let s := pairs d
    if a > n*d || 2*b > (d-1)*a then false else
    (List.range (min n (min (a/d) (b/s))+1)).any
      (fun c => hist (j+1) (n-c) (a-c*d) (b-c*s))

def checkLocal (t m d n : Nat) : Bool :=
  cheap t m d n && flagOK t m &&
    hist d (n-1) (9*m-d) (pairs m-pairs d)

/-- In the recursive terms t is a LOWER bound on the transversal number. -/
def residual : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | 1, m, d, n => checkLocal 1 m d n
  | t+2, m, d, n =>
    checkLocal (t+2) m d n &&
      (List.range d).any (fun e => residual (t+1) (m-d) (e+1) (n-1))

def candidate (t m d n : Nat) : Bool :=
  decide (t = 9 ∧ ((m = 25 ∧ d = 4 ∧ (n = 63 ∨ n = 64)) ∨
    (m = 26 ∧ n = 63 ∧ (d = 4 ∨ d = 5))))

/-- A fixed ambient scan bound 27, exactly as in the signed replay. -/
def scan (t : Nat) : Bool :=
  (List.range 7).all fun i =>
    let d := i+2
    (List.range 28).all fun m =>
      (List.range (10*t-m)).all fun n =>
        !residual t m d n || candidate t m d n


private theorem range_subset {a b : Nat} (h : a ≤ b) : List.range a ⊆ List.range b := by
  intro x hx
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) h)

theorem hist_mono (d n n' a b : Nat) (hN : n ≤ n') (h : hist d n a b = true) :
    hist d n' a b = true := by
  induction d generalizing n n' a b with
  | zero => simpa only [hist] using h
  | succ d ih =>
    cases d with
    | zero =>
      simp only [hist, decide_eq_true_eq] at h ⊢
      omega
    | succ j =>
      simp only [hist, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      split at h
      · contradiction
      · rename_i hsmall
        have hBig : ¬(a > n' * (j + 2) ∨ 2*b > (j+2-1)*a) := by
          have := Nat.mul_le_mul_right (j + 2) hN
          omega
        simp only [hBig, ↓reduceIte] 
        rcases List.any_eq_true.mp h with ⟨c, hc, hp⟩
        apply List.any_eq_true.mpr
        refine ⟨c, range_subset (by omega) hc, ?_⟩
        exact ih (n-c) (n'-c) _ _ (Nat.sub_le_sub_right hN c) hp

theorem cheap_mono (t m d n n' : Nat) (hN : n ≤ n') (h : cheap t m d n = true) :
    cheap t m d n' = true := by
  simp only [cheap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  rcases h with ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8⟩, hr⟩
  refine ⟨⟨h1,h2,h3,h4,h5,Nat.le_trans h6 hN,Nat.le_trans h7 (Nat.mul_le_mul_right d hN),
    Nat.le_trans h8 (Nat.mul_le_mul_right (m+8) hN)⟩, ?_⟩
  intro x hx
  have hh := hr x hx
  have hn := Nat.mul_le_mul_right (x+2) (Nat.mul_le_mul_right (x+1) hN)
  omega

theorem checkLocal_mono (t m d n n' : Nat) (hN : n ≤ n')
    (h : checkLocal t m d n = true) : checkLocal t m d n' = true := by
  simp only [checkLocal, Bool.and_eq_true] at h ⊢
  exact ⟨⟨cheap_mono t m d n n' hN h.1.1,h.1.2⟩,
    hist_mono d (n-1) (n'-1) _ _ (Nat.sub_le_sub_right hN 1) h.2⟩

theorem residual_mono (t m d n n' : Nat) (hN : n ≤ n')
    (h : residual t m d n = true) : residual t m d n' = true := by
  induction t generalizing m d n n' with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => exact checkLocal_mono 1 m d n n' hN h
    | succ k =>
      simp only [residual, Bool.and_eq_true, List.any_eq_true] at h ⊢
      obtain ⟨hL,e,he,hr⟩ := h
      exact ⟨checkLocal_mono (k+2) m d n n' hN hL,e,he,
        ih (m-d) (e+1) (n-1) (n'-1) (Nat.sub_le_sub_right hN 1) hr⟩

/-- The coarse edge bound holds for any prospective counterexample meeting
    the Cauchy inequality. Thus an ambient scan through 27 is safe. -/
theorem edges_le_26 (m n : Nat) (hsize : n+m ≤ 89) (hCauchy : 81*m ≤ n*(m+8)) :
    m ≤ 26 := by
  have h := Nat.mul_le_mul_right (m+8) hsize
  rw [Nat.add_mul, Nat.mul_add m m 8, Nat.mul_add 89 m 8] at h
  by_cases hh : m ≤ 26
  · exact hh
  · have h27 : 27 ≤ m := by omega
    have := Nat.mul_le_mul h27 h27
    omega

/-- Trace arithmetic in the final scalar cell, conditional only on the
    exact count of erased small blocks. -/
theorem dense_trace_counts (f s₁ s₂ s₃ : Nat) (hf : f ≤ 1)
    (hCount : s₁+s₂+s₃ = 60-f) (hDegree : s₁+2*s₂+3*s₃ = 126)
    (hPairs : s₂+3*s₃ = 91) : s₃ = 25-f ∧ (s₃ = 24 ∨ s₃ = 25) := by
  omega

theorem dense_trace_local (s₁ s₂ s₃ : Nat)
    (hInc : s₁+s₂+s₃ = 9) (hPairs : s₂+2*s₃ = 13) :
    s₃ = s₁+4 := by omega

theorem degree_profile_26_4_63 (a b c : Nat)
    (hCount : a+b+c = 63)
    (hDegree : 2*a+3*b+4*c = 234)
    (hPairs : a+3*b+6*c = 325) : a = 1 ∧ b = 16 ∧ c = 46 := by omega

theorem erase_small_avg (packings removed : Nat) (hP : 1300 ≤ packings)
    (hR : removed ≤ 2472) : removed < 2 * packings := by omega

#print axioms hist_mono
#print axioms residual_mono
#print axioms edges_le_26
#print axioms dense_trace_counts
#print axioms dense_trace_local
#print axioms degree_profile_26_4_63
#print axioms erase_small_avg


/-- The bounded arithmetic conclusion, separated from semantic hypotheses. -/
def FourCellCertificate : Prop :=
  ∀ t m d n : Nat, 2 ≤ t → t ≤ 9 → 2 ≤ d → d ≤ 8 →
    m ≤ 26 → n+m < 10*t → residual t m d n = true → candidate t m d n = true

/-- Explicit model for a finite simple 9-uniform linear intersecting hypergraph.
    Point and edge lists are duplicate free when 'Valid' holds. -/
structure Hypergraph where
  vertices : List Nat
  edges : List (List Nat)

def Hypergraph.Valid (H : Hypergraph) : Prop :=
  H.vertices.Nodup ∧ H.edges.Nodup ∧
  (∀ e ∈ H.edges, e.Nodup ∧ e.length = 9 ∧ e ⊆ H.vertices) ∧
  (∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f →
    (e.filter (fun x => decide (x ∈ f))).length = 1)

def Hypergraph.n (H : Hypergraph) : Nat := H.vertices.length
def Hypergraph.m (H : Hypergraph) : Nat := H.edges.length
def Hypergraph.degree (H : Hypergraph) (x : Nat) : Nat :=
  H.edges.countP (fun e => decide (x ∈ e))
def Hypergraph.maxDegree (H : Hypergraph) : Nat :=
  H.vertices.foldr (fun x acc => max (H.degree x) acc) 0

def Hypergraph.Covers (H : Hypergraph) (T : List Nat) : Prop :=
  T.Nodup ∧ T ⊆ H.vertices ∧
    (∀ e ∈ H.edges, ∃ x, x ∈ T ∧ x ∈ e)

def Hypergraph.Tau (H : Hypergraph) (t : Nat) : Prop :=
  (∃ T, H.Covers T ∧ T.length = t) ∧
    (∀ T, H.Covers T → t ≤ T.length)

theorem an_edge_covers {H : Hypergraph} {e : List Nat}
    (hH : H.Valid) (he : e ∈ H.edges) : H.Covers e := by
  obtain ⟨hND, h9, hSub⟩ := hH.2.2.1 e he
  refine ⟨hND,hSub,?_⟩
  intro f hf
  by_cases h : e=f
  · subst f
    cases e with
    | nil => simp at h9
    | cons x xs => exact ⟨x,by simp,by simp⟩
  · have hLen := hH.2.2.2 e he f hf h
    have hx : ∃ x, x ∈ e.filter (fun x => decide (x ∈ f)) := by
      generalize hL : e.filter (fun x => decide (x ∈ f)) = l at hLen
      cases l with
      | nil => simp at hLen
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := hx
    simpa only [List.mem_filter,decide_eq_true_eq] using (show ∃ x,
      x ∈ e.filter (fun x => decide (x ∈ f)) from ⟨x,hx⟩)

theorem tau_le_nine {H : Hypergraph} {t : Nat} (hH : H.Valid) (hTau : H.Tau t) :
    t ≤ 9 := by
  cases hE : H.edges with
  | nil =>
    have e : H.Covers [] := by simp [Hypergraph.Covers,hE]
    have h0 : t ≤ 0 := hTau.2 [] e
    omega
  | cons edge es =>
    have he : edge ∈ H.edges := by simp [hE]
    have ha := hTau.2 edge (an_edge_covers hH he)
    have hLen := (hH.2.2.1 edge he).2.1
    omega

theorem counterexample_tau_ge_two {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (hTau : H.Tau t) (hBad : H.n+H.m < 10*t) : 2 ≤ t := by
  cases hE : H.edges with
  | nil =>
    have e : H.Covers [] := by simp [Hypergraph.Covers,hE]
    have h0 : t ≤ 0 := hTau.2 [] e
    omega
  | cons edge es =>
    have he : edge ∈ H.edges := by simp [hE]
    have hLen := (hH.2.2.1 edge he).2.1
    have hn := (hH.2.2.1 edge he).1.length_le_of_subset (hH.2.2.1 edge he).2.2
    unfold Hypergraph.n Hypergraph.m at hBad
    simp only [hE, List.length_cons] at hBad
    omega

/-- Named unproven semantic links.  None is installed as a Lean axiom.
    'extract' includes minimum-counterexample geometry, moment/flag checks
    and admissibility after taking successive maximum-degree deletions.
    Cell exclusions may be proved separately, with the dense lemma used
    only in the d=4,m=26 case. -/
structure StructuralInputs : Prop where
  extract : ∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → H.n+H.m < 10*t →
    (∀ (H' : Hypergraph) (t' : Nat), H'.Valid → H'.Tau t' → H'.n < H.n → 10*t' ≤ H'.n+H'.m) →
    2 ≤ H.maxDegree ∧ H.maxDegree ≤ 8 ∧
    81 * H.m ≤ H.n * (H.m+8) ∧ residual t H.m H.maxDegree H.n = true
  exclude25_63 : ∀ (H : Hypergraph), H.Valid → H.Tau 9 → H.n = 63 → H.m = 25 → H.maxDegree = 4 → False
  exclude25_64 : ∀ (H : Hypergraph), H.Valid → H.Tau 9 → H.n = 64 → H.m = 25 → H.maxDegree = 4 → False
  exclude26_4 : ∀ (H : Hypergraph), H.Valid → H.Tau 9 → H.n = 63 → H.m = 26 → H.maxDegree = 4 → False
  exclude26_5 : ∀ (H : Hypergraph), H.Valid → H.Tau 9 → H.n = 63 → H.m = 26 → H.maxDegree = 5 → False

/-- Conditional main statement. Not a formal verification of the full proof:
    the finite certificate and semantic proof obligations are parameters. -/
theorem coefficient_of_inputs (hC : FourCellCertificate) (hS : StructuralInputs)
    (H : Hypergraph) (t : Nat) (hv : H.Valid) (ht : H.Tau t) :
    10*t ≤ H.n+H.m := by
  have aux (n : Nat) : ∀ (K : Hypergraph) u,
      K.n = n → K.Valid → K.Tau u → 10*u ≤ K.n+K.m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K u hN hV hT
      by_cases hh : 10*u ≤ K.n+K.m
      · exact hh
      · have hb : K.n+K.m < 10*u := by omega
        have hhsmall : ∀ (K' : Hypergraph) (u' : Nat), K'.Valid → K'.Tau u' → K'.n < K.n →
            10*u' ≤ K'.n+K'.m := by
          intro K' u' hV' hT' hn'
          exact ih K'.n (by omega) K' u' rfl hV' hT'
        obtain ⟨hd₁,hd₂,hCa,hr⟩ := hS.extract K u hV hT hb hhsmall
        have hU := tau_le_nine hV hT
        have hL := counterexample_tau_ge_two hV hT hb
        have hM := edges_le_26 K.m K.n (by omega) hCa
        have hc := hC u K.m K.maxDegree K.n hL hU hd₁ hd₂ hM hb hr
        simp only [candidate, decide_eq_true_eq] at hc
        obtain ⟨rfl, h25|h26⟩ := hc
        · obtain ⟨hm,hd,hn|hn⟩ := h25
          · exact False.elim (hS.exclude25_63 K hV hT hn hm hd)
          · exact False.elim (hS.exclude25_64 K hV hT hn hm hd)
        · obtain ⟨hm,hn,hd|hd⟩ := h26
          · exact False.elim (hS.exclude26_4 K hV hT hn hm hd)
          · exact False.elim (hS.exclude26_5 K hV hT hn hm hd)
  exact aux H.n H t rfl hv ht


def cap (t m d : Nat) : Nat :=
  let hi := 10*t-1-m
  if candidate t m d hi then 62 else hi

def rowCheck (t d m : Nat) : Bool := !residual t m d (cap t m d)
def sliceCheck (t d : Nat) : Bool := (List.range 27).all (rowCheck t d)

theorem candidate_if_above_cap (t m d n : Nat) (hn : n+m < 10*t)
    (hcap : cap t m d < n) : candidate t m d n = true := by
  by_cases h : candidate t m d (10*t-1-m) = true
  · simp only [cap,h,↓reduceIte] at hcap
    simp only [candidate,decide_eq_true_eq] at h ⊢
    omega
  · have h' : candidate t m d (10*t-1-m) = false := Bool.eq_false_iff.mpr h
    simp only [cap,h',Bool.false_eq_true,↓reduceIte] at hcap
    omega

theorem cellCertificate_of_checks
    (hSlices : ∀ i j : Nat, i < 8 → j < 7 → sliceCheck (i+2) (j+2) = true) :
    FourCellCertificate := by
  intro t m d n ht₁ ht₂ hd₁ hd₂ hm hn hr
  by_cases hcap : cap t m d < n
  · exact candidate_if_above_cap t m d n hn hcap
  · have hr' := residual_mono t m d n (cap t m d) (by omega) hr
    have hs := hSlices (t-2) (d-2) (by omega) (by omega)
    rw [show t-2+2=t by omega,show d-2+2=d by omega] at hs
    have hrow := List.all_eq_true.mp hs m (List.mem_range.mpr (by omega))
    simp only [rowCheck,hr',Bool.not_true, Bool.false_eq_true] at hrow

#print axioms candidate_if_above_cap
#print axioms cellCertificate_of_checks

#print axioms an_edge_covers
#print axioms tau_le_nine
#print axioms counterexample_tau_ge_two
#print axioms coefficient_of_inputs

private theorem minimum_witness (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, p i → n ≤ i := by
  classical
  obtain ⟨u, hu⟩ := h
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hc : ∃ k, k < u ∧ p k
    · obtain ⟨k,hk,hpk⟩ := hc
      exact ih k hk hpk
    · refine ⟨u,hu,?_⟩
      intro i hi
      by_cases hui : u ≤ i
      · exact hui
      · exact False.elim (hc ⟨i,by omega,hi⟩)

theorem exists_tau {H : Hypergraph} (hH : H.Valid) : ∃ t : Nat, H.Tau t := by
  have hc : H.Covers H.vertices := by
    refine ⟨hH.1,fun _ hx => hx,?_⟩
    intro e he
    have ⟨_, hLen, hSub⟩ := hH.2.2.1 e he
    cases e with
    | nil => simp at hLen
    | cons x xs =>
      have hx : x ∈ x :: xs := by simp
      exact ⟨x,hSub hx,hx⟩
  let p := fun n : Nat => ∃ T, H.Covers T ∧ T.length = n
  obtain ⟨t, ht, hMin⟩ := minimum_witness p ⟨H.vertices.length,H.vertices,hc,rfl⟩
  exact ⟨t,ht,fun T hT => hMin T.length ⟨T,hT,rfl⟩⟩

def Hypergraph.delete (H : Hypergraph) (x : Nat) : Hypergraph :=
  ⟨H.vertices.erase x, H.edges.filter (fun e => decide (x ∉ e))⟩

theorem delete_valid {H : Hypergraph} (hH : H.Valid) (x : Nat) :
    (H.delete x).Valid := by
  refine ⟨hH.1.erase _, List.filter_sublist.nodup hH.2.1, ?_, ?_⟩
  · intro e he
    simp only [Hypergraph.delete,List.mem_filter,decide_eq_true_eq] at he
    obtain ⟨hd, hl, hs⟩ := hH.2.2.1 e he.1
    refine ⟨hd,hl,?_⟩
    intro y hy
    apply hH.1.mem_erase_iff.mpr
    exact ⟨fun h => he.2 (h ▸ hy),hs hy⟩
  · intro e he f hf hne
    simp only [Hypergraph.delete,List.mem_filter,decide_eq_true_eq] at he hf
    exact hH.2.2.2 e he.1 f hf.1 hne

theorem delete_sizes (H : Hypergraph) (x : Nat) (hx : x ∈ H.vertices) :
    (H.delete x).n = H.n-1 ∧ (H.delete x).m+H.degree x=H.m := by
  refine ⟨List.length_erase_of_mem hx,?_⟩
  unfold Hypergraph.delete Hypergraph.m Hypergraph.degree
  simp only
  induction H.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [decide_not] at ih
    by_cases h : x ∈ e <;> simp [h] <;> omega

theorem lifts_cover {H : Hypergraph} (hH : H.Valid) {x : Nat}
    (hx : x ∈ H.vertices) {T : List Nat} (hT : (H.delete x).Covers T) :
    H.Covers (x :: T) := by
  have hh : ∀ v ∈ T, v ≠ x ∧ v ∈ H.vertices :=
    fun v hv => hH.1.mem_erase_iff.mp (hT.2.1 hv)
  refine ⟨List.nodup_cons.mpr ⟨fun h => (hh x h).1 rfl,hT.1⟩, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact (hh y hy).2
  · intro e he
    by_cases h : x ∈ e
    · exact ⟨x,by simp,h⟩
    · have hE : e ∈ (H.delete x).edges := by
        simp only [Hypergraph.delete,List.mem_filter,decide_eq_true_eq]
        exact ⟨he,h⟩
      obtain ⟨y,hy,hyE⟩ := hT.2.2 e hE
      exact ⟨y,List.mem_cons_of_mem _ hy,hyE⟩

theorem large_degree_excluded_by_minimality {H : Hypergraph} {t x : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hx : x ∈ H.vertices)
    (hD : 9 ≤ H.degree x) (hb : H.n+H.m < 10*t)
    (ih : ∀ (H' : Hypergraph) (t' : Nat), H'.Valid → H'.Tau t' → H'.n < H.n →
      10*t' ≤ H'.n+H'.m) : False := by
  obtain ⟨u,hu⟩ := exists_tau (delete_valid hH x)
  obtain ⟨hn,hm⟩ := delete_sizes H x hx
  have hp : 0 < H.n := List.length_pos_of_mem hx
  have hs := ih (H.delete x) u (delete_valid hH x) hu (by omega)
  obtain ⟨C,hC,rfl⟩ := hu.1
  have htu := hT.2 (x::C) (lifts_cover hH hx hC)
  simp only [List.length_cons] at htu
  omega

#print axioms exists_tau
#print axioms delete_valid
#print axioms delete_sizes
#print axioms lifts_cover
#print axioms large_degree_excluded_by_minimality


private theorem addPointCover (V : List Nat) (T : List Nat) (x : Nat)
    (hx : x ∈ V) (hd : T.Nodup) (hs : T ⊆ V) :
    ∃ U, U.Nodup ∧ U ⊆ V ∧ U.length ≤ T.length+1 ∧ x ∈ U ∧ T ⊆ U := by
  by_cases hm : x ∈ T
  · exact ⟨T,hd,hs,by omega,hm,fun _ h => h⟩
  · refine ⟨x::T,List.nodup_cons.mpr ⟨hm,hd⟩,?_,by simp,by simp,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hs hy
    · intro y hy
      exact List.mem_cons_of_mem _ hy

private theorem pairedCoverAux (V : List Nat) (es : List (List Nat))
    (hv : ∀ e ∈ es, e ⊆ V)
    (hi : ∀ e ∈ es, ∀ f ∈ es, ∃ x, x ∈ e ∧ x ∈ f) :
    ∃ T, T.Nodup ∧ T ⊆ V ∧ T.length ≤ (es.length+1)/2 ∧
      ∀ e ∈ es, ∃ x, x ∈ T ∧ x ∈ e := by
  have aux (n : Nat) : ∀ (es : List (List Nat)), es.length = n →
      (∀ e ∈ es, e ⊆ V) →
      (∀ e ∈ es, ∀ f ∈ es, ∃ x, x ∈ e ∧ x ∈ f) →
      ∃ T, T.Nodup ∧ T ⊆ V ∧ T.length ≤ (es.length+1)/2 ∧
        ∀ e ∈ es, ∃ x, x ∈ T ∧ x ∈ e := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro es hLen hv hi
      cases es with
      | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
      | cons e es =>
        cases es with
        | nil =>
          have he : e ∈ [e] := by simp
          obtain ⟨x,hxe,_⟩ := hi e he e he
          refine ⟨[x],by simp,?_,by simp,?_⟩
          · intro y hy
            have h : y=x := by simpa using hy
            subst y
            exact hv e he hxe
          · intro f hf
            have h : f=e := by simpa using hf
            subst f
            exact ⟨x,by simp,hxe⟩
        | cons f es =>
          have he : e ∈ e::f::es := by simp
          have hf : f ∈ e::f::es := by simp
          let lift (g : List Nat) (hg : g ∈ es) : g ∈ e::f::es :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
          obtain ⟨x,hxe,hxf⟩ := hi e he f hf
          have htLength : es.length < n := by
            simp only [List.length_cons] at hLen
            omega
          obtain ⟨T,hd,hs,hl,hcov⟩ := ih es.length htLength es rfl
            (fun g hg => hv g (lift g hg)) (fun g hg k hk => hi g (lift g hg) k (lift k hk))
          obtain ⟨U,hUd,hUs,hUl,hUx,hUT⟩ := addPointCover V T x (hv e he hxe) hd hs
          refine ⟨U,hUd,hUs,?_,?_⟩
          · simp only [List.length_cons]
            omega
          · intro g hg
            rcases List.mem_cons.mp hg with rfl|hg
            · exact ⟨x,hUx,hxe⟩
            rcases List.mem_cons.mp hg with rfl|hg
            · exact ⟨x,hUx,hxf⟩
            obtain ⟨y,hyT,hyg⟩ := hcov g hg
            exact ⟨y,hUT hyT,hyg⟩
  exact aux es.length es rfl hv hi

private theorem commonPoint {H : Hypergraph} (hH : H.Valid) {e f : List Nat}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) : ∃ x, x ∈ e ∧ x ∈ f :=
  (an_edge_covers hH he).2.2 f hf

theorem tau_le_pairing {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t) :
    t ≤ (H.m+1)/2 := by
  obtain ⟨T,hd,hs,hl,hc⟩ := pairedCoverAux H.vertices H.edges
    (fun e he => (hH.2.2.1 e he).2.2) (fun _ he _ hf => commonPoint hH he hf)
  exact Nat.le_trans (ht.2 T ⟨hd,hs,hc⟩) hl

theorem tau_le_delete_pairing {H : Hypergraph} {t x : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hx : x ∈ H.vertices) :
    t ≤ 1+(H.m-H.degree x+1)/2 := by
  obtain ⟨u,hu⟩ := exists_tau (delete_valid hH x)
  have hb := tau_le_pairing (delete_valid hH x) hu
  have hs := (delete_sizes H x hx).2
  obtain ⟨T,hC,hLen⟩ := hu.1
  have hUp := ht.2 (x::T) (lifts_cover hH hx hC)
  simp only [List.length_cons,hLen] at hUp
  omega

private theorem degree_ge_of_edges {H : Hypergraph} {x : Nat}
    (xs : List (List Nat)) (hd : xs.Nodup)
    (h : ∀ e ∈ xs, e ∈ H.edges ∧ x ∈ e) : xs.length ≤ H.degree x := by
  rw [Hypergraph.degree, List.countP_eq_length_filter]
  apply hd.length_le_of_subset
  intro e he
  exact List.mem_filter.mpr ⟨(h e he).1,decide_eq_true (h e he).2⟩

/-- More than ten edges force a vertex of degree at least three. For
    the contrapositive, distinct neighbors of one 9-edge use distinct
    intersection points on it. No design-classification results. -/
theorem degree_three_of_more_than_ten {H : Hypergraph} (hH : H.Valid)
    (hM : 10 < H.m) : ∃ x ∈ H.vertices, 3 ≤ H.degree x := by
  classical
  by_cases hex : ∃ x ∈ H.vertices, 3 ≤ H.degree x
  · exact hex
  · exfalso
    have hE : H.edges ≠ [] := by
      intro h
      simp [Hypergraph.m,h] at hM
    obtain ⟨e,he⟩ : ∃ e, e ∈ H.edges := by
      cases h : H.edges with
      | nil => exact False.elim (hE h)
      | cons x xs => exact ⟨x,by simp⟩
    have hen := hH.2.1
    let R := H.edges.erase e
    have r_info : ∀ f ∈ R, f ≠ e ∧ f ∈ H.edges :=
      fun _ hf => hen.mem_erase_iff.mp hf
    have meet : ∀ f ∈ R, ∃ x, x ∈ e ∧ x ∈ f :=
      fun _ hf => commonPoint hH he (r_info _ hf).2
    let pick : List Nat → Nat := fun f =>
      if h : f ∈ R then Classical.choose (meet f h) else 0
    have hPick : ∀ f ∈ R, pick f ∈ e ∧ pick f ∈ f := by
      intro f hf
      simpa only [pick,dite_eq_left hf] using Classical.choose_spec (meet f hf)
    have hND : (R.map pick).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem
        (p := List.nodup_iff_pairwise_ne.mp (hen.erase e))
      intro f g hf hg hn heq
      have hfd := (r_info _ hf).1
      have hgd := (r_info _ hg).1
      have Hxyz : ([e,f,g] : List (List Nat)).Nodup := by
        simp [Ne.symm hfd,Ne.symm hgd,hn]
      have h3 := degree_ge_of_edges [e,f,g] Hxyz (x := pick f) (H := H) (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with h|h|h <;> subst z
        · exact ⟨he,(hPick f hf).1⟩
        · exact ⟨(r_info _ hf).2,(hPick f hf).2⟩
        · exact ⟨(r_info _ hg).2,by rw [heq]; exact (hPick g hg).2⟩)
      exact hex ⟨pick f,(hH.2.2.1 e he).2.2 (hPick f hf).1,h3⟩
    have hSub : R.map pick ⊆ e := by
      intro x hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact (hPick f hf).1
    have hN := hND.length_le_of_subset hSub
    simp only [List.length_map,R,List.length_erase_of_mem he,(hH.2.2.1 e he).2.1] at hN
    unfold Hypergraph.m at hM
    omega

theorem flag11 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m = 11) : t ≤ 5 := by
  obtain ⟨x,hx,hd⟩ := degree_three_of_more_than_ten hH (by omega)
  have := tau_le_delete_pairing hH ht hx
  omega

theorem flag13 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m = 13) : t ≤ 6 := by
  obtain ⟨x,hx,hd⟩ := degree_three_of_more_than_ten hH (by omega)
  have := tau_le_delete_pairing hH ht hx
  omega

#print axioms tau_le_pairing
#print axioms tau_le_delete_pairing
#print axioms degree_three_of_more_than_ten
#print axioms flag11
#print axioms flag13


private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul]
    omega

private theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem indicator_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x = true then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

private theorem transpose {α β : Type} (xs : List α) (ys : List β) (R : α → β → Bool) :
    (xs.map (fun x => ys.countP (R x))).sum =
    (ys.map (fun y => xs.countP (fun x => R x y))).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [sum_map_add,indicator_sum,ih]
    omega

theorem local_degree_excess {H : Hypergraph} (hH : H.Valid)
    {e : List Nat} (he : e ∈ H.edges) :
    (e.map (fun x => H.degree x-1)).sum = H.m-1 := by
  let L := H.edges.erase e
  have hD : ∀ x ∈ e, H.degree x-1 = L.countP (fun f => decide (x ∈ f)) := by
    intro x hx
    unfold Hypergraph.degree
    rw [(List.perm_cons_erase he).countP_eq]
    simp [hx,L]
  have hOne : ∀ f ∈ L, e.countP (fun x => decide (x ∈ f)) = 1 := by
    intro f hf
    obtain ⟨hne, hm⟩ := hH.2.1.mem_erase_iff.mp hf
    rw [List.countP_eq_length_filter]
    exact hH.2.2.2 e he f hm (Ne.symm hne)
  rw [List.map_congr_left hD,transpose e L (fun x f => decide (x ∈ f)),
      List.map_congr_left hOne,sum_map_const,Nat.mul_one]
  exact List.length_erase_of_mem he

theorem local_degree3_lower {H : Hypergraph} (hH : H.Valid)
    (hMax : ∀ x ∈ H.vertices, H.degree x ≤ 3) {e : List Nat} (he : e ∈ H.edges) :
    H.m-10 ≤ e.countP (fun x => decide (H.degree x=3)) := by
  have h := sum_map_le e (fun x => H.degree x-1)
    (fun x => 1+(if decide (H.degree x=3) = true then 1 else 0)) (by
      intro x hx
      have hUp := hMax x ((hH.2.2.1 e he).2.2 hx)
      by_cases h3 : H.degree x=3 <;> simp [h3] <;> omega)
  rw [local_degree_excess hH he,sum_map_add,sum_map_const,Nat.mul_one,indicator_sum,
    (hH.2.2.1 e he).2.1] at h
  omega

#print axioms local_degree_excess
#print axioms local_degree3_lower


def DegreeThreePoint (H : Hypergraph) (x : Nat) : Prop :=
  x ∈ H.vertices ∧ H.degree x=3

def StarsDisjoint (H : Hypergraph) (x y : Nat) : Prop :=
  ∀ e ∈ H.edges, x ∈ e → y ∉ e

private theorem at_most_one_common {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hn : e≠f)
    {y z : Nat} (hye : y ∈ e) (hze : z ∈ e) (hyf : y ∈ f) (hzf : z ∈ f) : y=z := by
  by_cases h : y=z
  · exact h
  · exfalso
    have hn2 : ([y,z] : List Nat).Nodup := by simp [h]
    have hs : ([y,z] : List Nat) ⊆ e.filter (fun x => decide (x∈f)) := by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact List.mem_filter.mpr ⟨hye,decide_eq_true hyf⟩
      · exact List.mem_filter.mpr ⟨hze,decide_eq_true hzf⟩
    have hl := hn2.length_le_of_subset hs
    rw [hH.2.2.2 e he f hf hn] at hl
    exact (by decide : ¬ (2 ≤ 1)) hl

/-- If all degree-three stars pairwise meet, a line missing a degree-three
    point contains at most three degree-three points. -/
theorem at_most_three_from_outside_point {H : Hypergraph} (hH : H.Valid)
    (hMeet : ∀ x, DegreeThreePoint H x → ∀ y, DegreeThreePoint H y →
      ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e)
    {e : List Nat} (he : e ∈ H.edges) {x : Nat}
    (hx : DegreeThreePoint H x) (hxe : x ∉ e) :
    e.countP (fun y => decide (H.degree y=3)) ≤ 3 := by
  classical
  let B := e.filter (fun y => decide (H.degree y=3))
  let A := H.edges.filter (fun f => decide (x ∈ f))
  have propB : ∀ y ∈ B, DegreeThreePoint H y ∧ y∈e := by
    intro y hy
    have h := List.mem_filter.mp hy
    exact ⟨⟨(hH.2.2.1 e he).2.2 h.1,decide_eq_true_eq.mp h.2⟩,h.1⟩
  have hhit : ∀ y ∈ B, ∃ f ∈ A, y ∈ f := by
    intro y hy
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (propB y hy).1
    exact ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true hxf⟩,hyf⟩
  let pick : Nat → List Nat := fun y =>
    if h : y∈B then Classical.choose (hhit y h) else []
  have hPick : ∀ y ∈ B, pick y ∈ A ∧ y ∈ pick y := by
    intro y hy
    simpa only [pick,dite_eq_left hy] using Classical.choose_spec (hhit y hy)
  have hB : B.Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  have hP : (B.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p := List.nodup_iff_pairwise_ne.mp hB)
    intro y z hy hz hn heq
    have hf := List.mem_filter.mp (hPick y hy).1
    have hneq : e ≠ pick y := fun h => hxe (h.symm ▸ decide_eq_true_eq.mp hf.2)
    have hzy : z ∈ pick y := by rw [heq]; exact (hPick z hz).2
    exact hn (at_most_one_common hH he hf.1 hneq
      (propB y hy).2 (propB z hz).2 (hPick y hy).2 hzy)
  have hSub : B.map pick ⊆ A := by
    intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact (hPick y hy).1
  have hL := hP.length_le_of_subset hSub
  have hA : A.length=3 := by
    change (H.edges.filter (fun f => decide (x∈f))).length=3
    rw [← List.countP_eq_length_filter]
    exact hx.2
  simpa only [List.length_map,B,← List.countP_eq_length_filter,hA] using hL

private theorem edge_has_outside_degree3 {H : Hypergraph} (hH : H.Valid)
    (hTwo : ∀ e ∈ H.edges, 2 ≤ e.countP (fun y => decide (H.degree y=3)))
    (hm : 2 ≤ H.m) {e : List Nat} (he : e∈H.edges) :
    ∃ x, DegreeThreePoint H x ∧ x ∉ e := by
  classical
  have hL : 0 < (H.edges.erase e).length := by
    rw [List.length_erase_of_mem he]
    exact (by unfold Hypergraph.m at hm; omega)
  obtain ⟨f,hf⟩ : ∃ f, f∈H.edges.erase e := by
    generalize h : H.edges.erase e = L at hL
    cases L with
    | nil => simp at hL
    | cons f fs => exact ⟨f,by simp⟩
  obtain ⟨hne,hF⟩ := hH.2.1.mem_erase_iff.mp hf
  by_cases hex : ∃ x, DegreeThreePoint H x ∧ x ∉ e
  · exact hex
  · exfalso
    let Q := f.filter (fun x => decide (H.degree x=3))
    have hQ : Q ⊆ f.filter (fun x => decide (x∈e)) := by
      intro x hx
      obtain ⟨hxf,hd⟩ := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨hxf,?_⟩
      apply decide_eq_true
      by_cases hxe : x∈e
      · exact hxe
      · exact False.elim (hex ⟨x,⟨(hH.2.2.1 f hF).2.2 hxf,decide_eq_true_eq.mp hd⟩,hxe⟩)
    have hN : Q.Nodup := List.filter_sublist.nodup (hH.2.2.1 f hF).1
    have hb := hN.length_le_of_subset hQ
    have hl := hH.2.2.2 f hF e he hne
    have hTwo' := hTwo f hF
    change (f.filter (fun x => decide (H.degree x=3))).length ≤ _ at hb
    rw [List.countP_eq_length_filter] at hTwo'
    omega

theorem disjoint_three_if_some_line_has_four {H : Hypergraph} (hH : H.Valid)
    (hTwo : ∀ e ∈ H.edges, 2 ≤ e.countP (fun y => decide (H.degree y=3)))
    (hm : 2 ≤ H.m) {e : List Nat} (he : e∈H.edges)
    (hFour : 4 ≤ e.countP (fun y => decide (H.degree y=3))) :
    ∃ x y, DegreeThreePoint H x ∧ DegreeThreePoint H y ∧ StarsDisjoint H x y := by
  classical
  by_cases hex : ∃ x y, DegreeThreePoint H x ∧ DegreeThreePoint H y ∧ StarsDisjoint H x y
  · exact hex
  · exfalso
    have hMeet : ∀ x, DegreeThreePoint H x → ∀ y, DegreeThreePoint H y →
        ∃ f∈H.edges, x∈f ∧ y∈f := by
      intro x hx y hy
      by_cases hxym : ∃ f∈H.edges, x∈f ∧ y∈f
      · exact hxym
      · exact False.elim (hex ⟨x,y,hx,hy,fun f hf hxf hyf => hxym ⟨f,hf,hxf,hyf⟩⟩)
    obtain ⟨x,hx,hxe⟩ := edge_has_outside_degree3 hH hTwo hm he
    have hThree := at_most_three_from_outside_point hH hMeet he hx hxe
    omega

theorem disjoint_three_at_m_ge_14 {H : Hypergraph} (hH : H.Valid)
    (hMax : ∀ x ∈ H.vertices, H.degree x ≤ 3) (hm : 14 ≤ H.m) :
    ∃ x y, DegreeThreePoint H x ∧ DegreeThreePoint H y ∧ StarsDisjoint H x y := by
  obtain ⟨e,he⟩ : ∃ e, e∈H.edges := by
    cases h : H.edges with
    | nil => simp [Hypergraph.m,h] at hm
    | cons e es => exact ⟨e,by simp⟩
  refine disjoint_three_if_some_line_has_four hH ?_ (by omega) he ?_
  · intro f hf
    have := local_degree3_lower hH hMax hf
    omega
  · have := local_degree3_lower hH hMax he
    omega

theorem disjoint_stars_keep_degree {H : Hypergraph} {x y : Nat}
    (hd : StarsDisjoint H x y) : (H.delete x).degree y = H.degree y := by
  simp only [Hypergraph.degree,Hypergraph.delete,List.countP_filter]
  apply List.countP_congr
  intro e he
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.1,fun hy => ⟨hy,fun hx => hd e he hx hy⟩⟩

theorem tau_lift_minus_one {H : Hypergraph} {t u x : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hu : (H.delete x).Tau u) (hx : x∈H.vertices) :
    t ≤ u+1 := by
  obtain ⟨T,hC,hLen⟩ := hu.1
  have hb := ht.2 (x::T) (lifts_cover hH hx hC)
  simpa only [List.length_cons,hLen] using hb

theorem tau_le_from_two_disjoint_three {H : Hypergraph} {t x y : Nat}
    (hH : H.Valid) (ht : H.Tau t)
    (hx : DegreeThreePoint H x) (hy : DegreeThreePoint H y)
    (hd : StarsDisjoint H x y) : t ≤ 2+(H.m-6+1)/2 := by
  have hxy : y≠x := by
    intro heq
    subst y
    have hp : 0 < H.edges.countP (fun e => decide (x∈ e)) := by
      change 0 < H.degree x
      rw [hx.2]
      decide
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
    exact hd e he (decide_eq_true_eq.mp hxe) (decide_eq_true_eq.mp hxe)
  have hy' : y∈(H.delete x).vertices := hH.1.mem_erase_iff.mpr ⟨hxy,hy.1⟩
  have hv := delete_valid hH x
  obtain ⟨u,hu⟩ := exists_tau hv
  have hT := tau_lift_minus_one hH ht hu hx.1
  have hU := tau_le_delete_pairing hv hu hy'
  have hM := (delete_sizes H x hx.1).2
  rw [disjoint_stars_keep_degree hd,hy.2] at hU
  rw [hx.2] at hM
  omega

theorem flag14 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=14) : t ≤ 6 := by
  classical
  by_cases high : ∃ x∈H.vertices, 4 ≤ H.degree x
  · obtain ⟨x,hx,hd⟩ := high
    have := tau_le_delete_pairing hH ht hx
    omega
  · have hMax : ∀ x∈H.vertices, H.degree x ≤ 3 := by
      intro x hx
      by_cases h : H.degree x ≤ 3
      · exact h
      · exact False.elim (high ⟨x,hx,by omega⟩)
    obtain ⟨x,y,hx,hy,hd⟩ := disjoint_three_at_m_ge_14 hH hMax (by omega)
    have := tau_le_from_two_disjoint_three hH ht hx hy hd
    omega

#print axioms at_most_three_from_outside_point
#print axioms disjoint_three_at_m_ge_14
#print axioms disjoint_stars_keep_degree
#print axioms tau_le_from_two_disjoint_three
#print axioms flag14


private theorem degree3_incidence_symmetric {H : Hypergraph} (hH : H.Valid)
    {e : List Nat} (he : e∈H.edges) :
    (H.vertices.filter (fun x => decide (H.degree x=3))).countP (fun x => decide (x∈e)) =
    e.countP (fun x => decide (H.degree x=3)) := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  let A := (H.vertices.filter (fun x => decide (H.degree x=3))).filter (fun x => decide (x∈e))
  let B := e.filter (fun x => decide (H.degree x=3))
  have hA : A.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.1)
  have hB : B.Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  have hAB : A ⊆ B := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨decide_eq_true_eq.mp hx2,(List.mem_filter.mp hx1).2⟩
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨hxe,hx3⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨(hH.2.2.1 e he).2.2 hxe,hx3⟩,decide_eq_true hxe⟩
  exact Nat.le_antisymm (hA.length_le_of_subset hAB) (hB.length_le_of_subset hBA)

private theorem degree3_count_lower {H : Hypergraph} (hH : H.Valid)
    (hTwo : ∀ e ∈ H.edges, 2 ≤ e.countP (fun y => decide (H.degree y=3))) :
    2*H.m ≤ 3*(H.vertices.filter (fun x => decide (H.degree x=3))).length := by
  let G := H.vertices.filter (fun x => decide (H.degree x=3))
  have hSum := sum_map_le H.edges (fun _ => 2)
    (fun e => G.countP (fun x => decide (x∈e))) (by
      intro e he
      change 2 ≤ (H.vertices.filter (fun x => decide (H.degree x=3))).countP
        (fun x => decide (x∈e))
      rw [degree3_incidence_symmetric hH he]
      exact hTwo e he)
  rw [sum_map_const,transpose H.edges G (fun e x => decide (x∈e))] at hSum
  have h3 : ∀ v∈G, H.edges.countP (fun e => decide (v∈e))=3 :=
    fun _ hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  rw [List.map_congr_left h3,sum_map_const] at hSum
  change 2 * H.m ≤ 3 * G.length
  unfold Hypergraph.m
  omega

private theorem degree3_count_upper_if_meeting {H : Hypergraph} (hH : H.Valid)
    (hTwo : ∀ e ∈ H.edges, 2 ≤ e.countP (fun y => decide (H.degree y=3)))
    (hm : 2 ≤ H.m)
    (hMeet : ∀ x, DegreeThreePoint H x → ∀ y, DegreeThreePoint H y →
      ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e) :
    (H.vertices.filter (fun x => decide (H.degree x=3))).length ≤ 7 := by
  let G := H.vertices.filter (fun x => decide (H.degree x=3))
  have hP : ∀ x∈G, DegreeThreePoint H x := fun _ h =>
    ⟨(List.mem_filter.mp h).1,decide_eq_true_eq.mp (List.mem_filter.mp h).2⟩
  cases hN : G with
  | nil => simp [← show G = H.vertices.filter (fun x => decide (H.degree x=3)) from rfl,hN]
  | cons x xs =>
    have hx : x∈G := by rw [hN]; simp
    let A := H.edges.filter (fun f => decide (x∈f))
    let remove (f : List Nat) := (f.filter (fun y => decide (H.degree y=3))).erase x
    have hA : A.length=3 := by
      change (H.edges.filter (fun f => decide (x∈f))).length=3
      rw [← List.countP_eq_length_filter]
      exact (hP x hx).2
    have hBound : ∀ f∈A, (remove f).length ≤ 2 := by
      intro f hf
      obtain ⟨hF,hxf⟩ := List.mem_filter.mp hf
      obtain ⟨z,hz,hzf⟩ := edge_has_outside_degree3 hH hTwo hm hF
      have h3 := at_most_three_from_outside_point hH hMeet hF hz hzf
      rw [List.countP_eq_length_filter] at h3
      have hxF : x ∈ f.filter (fun y => decide (H.degree y=3)) :=
        List.mem_filter.mpr ⟨decide_eq_true_eq.mp hxf,decide_eq_true (hP x hx).2⟩
      change ((f.filter (fun y => decide (H.degree y=3))).erase x).length ≤ 2
      rw [List.length_erase_of_mem hxF]
      omega
    have hSum := sum_map_le A (fun f => (remove f).length) (fun _ => 2) hBound
    rw [sum_map_const,hA] at hSum
    have hn : (A.flatMap remove).length ≤ 6 := by
      rw [List.length_flatMap]
      exact hSum
    have hSubset : G ⊆ x::A.flatMap remove := by
      intro y hy
      by_cases he : y=x
      · subst y
        simp
      · obtain ⟨f,hf,hxf,hyf⟩ := hMeet x (hP x hx) y (hP y hy)
        have hA' : f∈A := List.mem_filter.mpr ⟨hf,decide_eq_true hxf⟩
        have hy' : y∈remove f := (List.mem_erase_of_ne he).2
          (List.mem_filter.mpr ⟨hyf,decide_eq_true (hP y hy).2⟩)
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hA',hy'⟩)
    have hQ : G.Nodup := List.filter_sublist.nodup hH.1
    have hb := hQ.length_le_of_subset hSubset
    change G.length ≤ 7
    simp only [List.length_cons] at hb
    omega

theorem disjoint_three_at_m_ge_12 {H : Hypergraph} (hH : H.Valid)
    (hMax : ∀ x ∈ H.vertices, H.degree x ≤ 3) (hm : 12 ≤ H.m) :
    ∃ x y, DegreeThreePoint H x ∧ DegreeThreePoint H y ∧ StarsDisjoint H x y := by
  classical
  by_cases hex : ∃ x y, DegreeThreePoint H x ∧ DegreeThreePoint H y ∧ StarsDisjoint H x y
  · exact hex
  · exfalso
    have hMeet : ∀ x, DegreeThreePoint H x → ∀ y, DegreeThreePoint H y →
        ∃ f∈H.edges, x∈f ∧ y∈f := by
      intro x hx y hy
      by_cases hxym : ∃ f∈H.edges, x∈f ∧ y∈f
      · exact hxym
      · exact False.elim (hex ⟨x,y,hx,hy,fun f hf hxf hyf => hxym ⟨f,hf,hxf,hyf⟩⟩)
    have hTwo : ∀ f∈H.edges, 2 ≤ f.countP (fun y => decide (H.degree y=3)) := by
      intro f hf
      have := local_degree3_lower hH hMax hf
      omega
    have hl := degree3_count_lower hH hTwo
    have hu := degree3_count_upper_if_meeting hH hTwo (by omega) hMeet
    omega

theorem flag12 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=12) : t ≤ 5 := by
  classical
  by_cases high : ∃ x∈H.vertices, 4 ≤ H.degree x
  · obtain ⟨x,hx,hd⟩ := high
    have := tau_le_delete_pairing hH ht hx
    omega
  · have hMax : ∀ x∈H.vertices, H.degree x ≤ 3 := by
      intro x hx
      by_cases h : H.degree x ≤ 3
      · exact h
      · exact False.elim (high ⟨x,hx,by omega⟩)
    obtain ⟨x,y,hx,hy,hd⟩ := disjoint_three_at_m_ge_12 hH hMax (by omega)
    have := tau_le_from_two_disjoint_three hH ht hx hy hd
    omega

theorem flag16 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=16) : t ≤ 7 := by
  classical
  by_cases high : ∃ x∈H.vertices, 4 ≤ H.degree x
  · obtain ⟨x,hx,hd⟩ := high
    by_cases h5 : 5 ≤ H.degree x
    · have := tau_le_delete_pairing hH ht hx
      omega
    · obtain ⟨u,hu⟩ := exists_tau (delete_valid hH x)
      have hS := (delete_sizes H x hx).2
      have hU := flag12 (delete_valid hH x) hu (by omega)
      have hT := tau_lift_minus_one hH ht hu hx
      omega
  · have hMax : ∀ x∈H.vertices, H.degree x ≤ 3 := by
      intro x hx
      by_cases h : H.degree x ≤ 3
      · exact h
      · exact False.elim (high ⟨x,hx,by omega⟩)
    obtain ⟨x,y,hx,hy,hd⟩ := disjoint_three_at_m_ge_12 hH hMax (by omega)
    have := tau_le_from_two_disjoint_three hH ht hx hy hd
    omega

theorem flag11_12_true {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : 11 ≤ H.m ∧ H.m ≤ 12) : t ≤ 5 := by
  by_cases h : H.m=11
  · exact flag11 hH ht h
  · exact flag12 hH ht (by omega)

#print axioms disjoint_three_at_m_ge_12
#print axioms flag12
#print axioms flag16
#print axioms flag11_12_true


theorem deletion_degree_le {H : Hypergraph} (x y : Nat) :
    (H.delete x).degree y ≤ H.degree y :=
  List.filter_sublist.countP_le

theorem tau_after_two_disjoint_three {H : Hypergraph} {t x y : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hx : DegreeThreePoint H x)
    (hy : DegreeThreePoint H y) (hd : StarsDisjoint H x y) :
    ∃ (K : Hypergraph) (u : Nat), K.Valid ∧ K.Tau u ∧ K.m+6=H.m ∧ t≤u+2 := by
  have hxy : y≠x := by
    intro heq
    subst y
    have hp : 0 < H.edges.countP (fun e => decide (x∈e)) := by
      change 0 < H.degree x
      rw [hx.2]
      decide
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
    exact hd e he (decide_eq_true_eq.mp hxe) (decide_eq_true_eq.mp hxe)
  let F := H.delete x
  let K := F.delete y
  have hv : F.Valid := delete_valid hH x
  have hK : K.Valid := delete_valid hv y
  have hy' : y∈F.vertices := hH.1.mem_erase_iff.mpr ⟨hxy,hy.1⟩
  obtain ⟨v,hvT⟩ := exists_tau hv
  obtain ⟨u,hu⟩ := exists_tau hK
  have hs1 := (delete_sizes H x hx.1).2
  have hs2 := (delete_sizes F y hy').2
  have hpy : F.degree y=3 := (disjoint_stars_keep_degree hd).trans hy.2
  have ht1 := tau_lift_minus_one hH ht hvT hx.1
  have ht2 := tau_lift_minus_one hv hvT hu hy'
  change F.m+H.degree x=H.m at hs1
  change K.m+F.degree y=F.m at hs2
  rw [hx.2] at hs1
  rw [hpy] at hs2
  exact ⟨K,u,hK,hu,by omega,by omega⟩

private theorem tau_lift_bounded {H : Hypergraph} {t x k : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hx : x∈H.vertices)
    (hBound : ∀ u, (H.delete x).Tau u → u≤k) : t≤k+1 := by
  obtain ⟨u,hu⟩ := exists_tau (delete_valid hH x)
  have h1 := tau_lift_minus_one hH ht hu hx
  have h2 := hBound u hu
  omega

private theorem max_three_of_not_high {H : Hypergraph}
    (h : ¬ ∃ x∈H.vertices, 4≤H.degree x) :
    ∀ x∈H.vertices, H.degree x≤3 := by
  intro x hx
  by_cases hl : H.degree x≤3
  · exact hl
  · exact False.elim (h ⟨x,hx,by omega⟩)

theorem flag15 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=15) : t≤6 := by
  obtain ⟨x,hx,hd⟩ := degree_three_of_more_than_ten hH (by omega)
  have hs := (delete_sizes H x hx).2
  have hv := delete_valid hH x
  by_cases h3 : H.degree x=3
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag12 hv hu (by omega))
  by_cases h4 : H.degree x=4
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag11 hv hu (by omega))
  · have := tau_le_delete_pairing hH ht hx
    omega

theorem flag17 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=17) : t≤7 := by
  classical
  by_cases h : ∃ x∈H.vertices, 4≤H.degree x
  · obtain ⟨x,hx,hd⟩ := h
    have hs := (delete_sizes H x hx).2
    have hv := delete_valid hH x
    by_cases h4 : H.degree x=4
    · exact tau_lift_bounded hH ht hx (fun _ hu => flag13 hv hu (by omega))
    by_cases h5 : H.degree x=5
    · have ht' := tau_lift_bounded hH ht hx (fun _ hu => flag12 hv hu (by omega))
      omega
    · have := tau_le_delete_pairing hH ht hx
      omega
  · obtain ⟨x,y,hx,hy,hd⟩ := disjoint_three_at_m_ge_12 hH (max_three_of_not_high h) (by omega)
    obtain ⟨K,u,hK,hU,hM,hTU⟩ := tau_after_two_disjoint_three hH ht hx hy hd
    have hB := flag11 hK hU (by omega)
    omega

theorem flag18 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=18) : t≤7 := by
  classical
  by_cases h : ∃ x∈H.vertices, 4≤H.degree x
  · obtain ⟨x,hx,hd⟩ := h
    have hs := (delete_sizes H x hx).2
    have hv := delete_valid hH x
    by_cases h4 : H.degree x=4
    · exact tau_lift_bounded hH ht hx (fun _ hu => flag14 hv hu (by omega))
    by_cases h5 : H.degree x=5
    · exact tau_lift_bounded hH ht hx (fun _ hu => flag13 hv hu (by omega))
    by_cases h6 : H.degree x=6
    · have ht' := tau_lift_bounded hH ht hx (fun _ hu => flag12 hv hu (by omega))
      omega
    · have := tau_le_delete_pairing hH ht hx
      omega
  · obtain ⟨x,y,hx,hy,hd⟩ := disjoint_three_at_m_ge_12 hH (max_three_of_not_high h) (by omega)
    obtain ⟨K,u,hK,hU,hM,hTU⟩ := tau_after_two_disjoint_three hH ht hx hy hd
    have hB := flag12 hK hU (by omega)
    omega

theorem flag19_if_high {H : Hypergraph} {t x : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=19) (hx : x∈H.vertices) (hd : 4≤H.degree x) : t≤7 := by
  have hs := (delete_sizes H x hx).2
  have hv := delete_valid hH x
  by_cases h4 : H.degree x=4
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag15 hv hu (by omega))
  by_cases h5 : H.degree x=5
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag14 hv hu (by omega))
  by_cases h6 : H.degree x=6
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag13 hv hu (by omega))
  · have := tau_le_delete_pairing hH ht hx
    omega

theorem flag20_if_high {H : Hypergraph} {t x : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=20) (hx : x∈H.vertices) (hd : 5≤H.degree x) : t≤7 := by
  have hs := (delete_sizes H x hx).2
  have hv := delete_valid hH x
  by_cases h5 : H.degree x=5
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag15 hv hu (by omega))
  by_cases h6 : H.degree x=6
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag14 hv hu (by omega))
  by_cases h7 : H.degree x=7
  · exact tau_lift_bounded hH ht hx (fun _ hu => flag13 hv hu (by omega))
  · have := tau_le_delete_pairing hH ht hx
    omega

theorem flag13_14_15_true {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : 13≤H.m ∧ H.m≤15) : t≤6 := by
  by_cases h : H.m=13
  · exact flag13 hH ht h
  by_cases h : H.m=14
  · exact flag14 hH ht h
  · exact flag15 hH ht (by omega)

theorem flag16_17_18_true {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : 16≤H.m ∧ H.m≤18) : t≤7 := by
  by_cases h : H.m=16
  · exact flag16 hH ht h
  by_cases h : H.m=17
  · exact flag17 hH ht h
  · exact flag18 hH ht (by omega)

#print axioms flag15
#print axioms flag17
#print axioms flag18
#print axioms flag19_if_high
#print axioms flag20_if_high
#print axioms flag13_14_15_true
#print axioms flag16_17_18_true


/-- Delete any family of disjoint equal-size vertex stars, with exact
    edge count and an upper bound on the primal transversal loss. -/
theorem delete_uniform_disjoint_stars (k : Nat) (X : List Nat) (H : Hypergraph) (t : Nat)
    (hH : H.Valid) (ht : H.Tau t) (hN : X.Nodup)
    (hx : ∀ x∈X, x∈H.vertices ∧ H.degree x=k)
    (hD : X.Pairwise (StarsDisjoint H)) :
    ∃ (K : Hypergraph) (u : Nat), K.Valid ∧ K.Tau u ∧ K.m+k*X.length=H.m ∧ t≤u+X.length := by
  induction X generalizing H t with
  | nil => exact ⟨H,t,hH,ht,by simp,by simp⟩
  | cons x X ih =>
    have hxH := hx x (by simp)
    let F := H.delete x
    have hF : F.Valid := delete_valid hH x
    obtain ⟨v,hV⟩ := exists_tau hF
    have hTV := tau_lift_minus_one hH ht hV hxH.1
    have hFS := (delete_sizes H x hxH.1).2
    have hN' := List.nodup_cons.mp hN
    have hD' := List.pairwise_cons.mp hD
    have props : ∀ y∈X, y∈F.vertices ∧ F.degree y=k := by
      intro y hy
      have hyH := hx y (List.mem_cons_of_mem _ hy)
      refine ⟨hH.1.mem_erase_iff.mpr
        ⟨fun h => hN'.1 (h ▸ hy),hyH.1⟩,?_⟩
      exact (disjoint_stars_keep_degree (hD'.1 y hy)).trans hyH.2
    have hPairF : X.Pairwise (StarsDisjoint F) := by
      apply hD'.2.imp
      intro a b h e he
      have heb : e∈H.edges := (List.mem_filter.mp he).1
      exact h e heb
    obtain ⟨K,u,hK,hU,hS,hUV⟩ := ih F v hF hV hN'.2 props hPairF
    refine ⟨K,u,hK,hU,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      change F.m + H.degree x = H.m at hFS
      rw [hxH.2] at hFS
      omega
    · simp only [List.length_cons]
      omega

theorem degree3_at_every_incidence_when_m19 {H : Hypergraph} (hH : H.Valid)
    (hMax : ∀ x∈H.vertices, H.degree x≤3)
    (hm : H.m=19) {e : List Nat} (he : e∈H.edges) {x : Nat} (hx : x∈e) :
    H.degree x=3 := by
  have hl := local_degree3_lower hH hMax he
  have hu : e.countP (fun x => decide (H.degree x=3)) ≤ e.length := List.countP_le_length
  have hLen := (hH.2.2.1 e he).2.1
  have h9 : e.countP (fun x => decide (H.degree x=3)) = e.length := by omega
  exact decide_eq_true_eq.mp (List.countP_eq_length.mp h9 x hx)

/-- Specialization of the published STS(19) five-block packing statement;
    no proof of it is asserted in this module. The formulation indexes
    triple blocks by B. Exact-one pair incidence prevents repeated blocks. -/
def LoFaroSTS19Packing : Prop :=
  ∀ (V : List (List Nat)) (B : List Nat) (R : Nat → List Nat → Bool),
    V.Nodup → V.length=19 → B.Nodup →
    (∀ b∈B, V.countP (R b)=3) →
    (∀ a∈V, ∀ c∈V, a≠c → ∃ b∈B, R b a=true ∧ R b c=true ∧
      ∀ b'∈B, R b' a=true → R b' c=true → b'=b) →
    ∃ S : List Nat, S.Nodup ∧ S.length=5 ∧ S ⊆ B ∧
      S.Pairwise (fun b b' => ∀ a∈V, R b a=true → R b' a=false)

theorem flag19_of_LoFaro (hST : LoFaroSTS19Packing) {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) : t≤7 := by
  classical
  by_cases haben : ∃ x∈H.vertices, 4≤H.degree x
  · obtain ⟨x,hx,hd⟩ := haben
    exact flag19_if_high hH ht hm hx hd
  let B := H.vertices.filter (fun x => decide (H.degree x=3))
  let R : Nat → List Nat → Bool := fun x e => decide (x∈e)
  have hB : B.Nodup := List.filter_sublist.nodup hH.1
  have hD : ∀ b∈B, H.edges.countP (R b)=3 :=
    fun _ hb => decide_eq_true_eq.mp (List.mem_filter.mp hb).2
  have hPair : ∀ a∈H.edges, ∀ c∈H.edges, a≠c →
      ∃ b∈B, R b a=true ∧ R b c=true ∧
      ∀ b'∈B, R b' a=true → R b' c=true → b'=b := by
    intro a ha c hc hn
    obtain ⟨b,hba,hbc⟩ := commonPoint hH ha hc
    have h3 := degree3_at_every_incidence_when_m19 hH (max_three_of_not_high haben) hm ha hba
    have hb : b∈B := List.mem_filter.mpr ⟨(hH.2.2.1 a ha).2.2 hba,decide_eq_true h3⟩
    refine ⟨b,hb,decide_eq_true hba,decide_eq_true hbc,?_⟩
    intro b' _ hba' hbc'
    exact at_most_one_common hH ha hc hn
      (decide_eq_true_eq.mp hba') hba (decide_eq_true_eq.mp hbc') hbc
  obtain ⟨X,hX,h5,hSub,hPX⟩ := hST H.edges B R hH.2.1 hm hB hD hPair
  have hX' : ∀ x∈X, x∈H.vertices ∧ H.degree x=3 := fun x hx =>
    ⟨(List.mem_filter.mp (hSub hx)).1,decide_eq_true_eq.mp (List.mem_filter.mp (hSub hx)).2⟩
  have hDX : X.Pairwise (StarsDisjoint H) := by
    apply hPX.imp
    intro b b' hp e he hb hb'
    have hf := hp e he (decide_eq_true hb)
    have ht' : R b' e=true := decide_eq_true hb'
    rw [hf] at ht'
    contradiction
  obtain ⟨K,u,hK,hU,hM,hTU⟩ := delete_uniform_disjoint_stars 3 X H t hH ht hX hX' hDX
  have hB' := tau_le_pairing hK hU
  omega

/-- At m=20, each line contains a vertex of degree at least four. -/
theorem line_contains_four_when_m20 {H : Hypergraph} (hH : H.Valid)
    (hm : H.m=20) {e : List Nat} (he : e∈H.edges) :
    ∃ x∈e, 4≤H.degree x := by
  classical
  by_cases h : ∃ x∈e, 4≤H.degree x
  · exact h
  · exfalso
    have hLe := sum_map_le e (fun x => H.degree x-1) (fun _ => 2) (by
      intro x hx
      by_cases hh : H.degree x≤3
      · omega
      · exact False.elim (h ⟨x,hx,by omega⟩))
    rw [local_degree_excess hH he,sum_map_const,(hH.2.2.1 e he).2.1] at hLe
    omega

theorem flag20_of_two_disjoint_four {H : Hypergraph} {t x y : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=20)
    (hx : x∈H.vertices) (hy : y∈H.vertices)
    (hxd : H.degree x=4) (hyd : H.degree y=4)
    (hne : x≠y) (hD : StarsDisjoint H x y) : t≤7 := by
  have hn : ([x,y] : List Nat).Nodup := by simp [hne]
  have hv : ∀ z∈([x,y] : List Nat), z∈H.vertices ∧ H.degree z=4 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,hxd⟩
    · exact ⟨hy,hyd⟩
  have hp : ([x,y] : List Nat).Pairwise (StarsDisjoint H) := by
    rw [List.pairwise_cons]
    refine ⟨?_,by simp⟩
    intro z hz
    have heq : z=y := by simpa using hz
    subst z
    exact hD
  obtain ⟨K,u,hK,hU,hM,hTU⟩ := delete_uniform_disjoint_stars 4 [x,y] H t hH ht hn hv hp
  simp only [List.length_cons,List.length_nil] at hM hTU
  have hB := flag12 hK hU (by omega)
  omega

#print axioms delete_uniform_disjoint_stars
#print axioms degree3_at_every_incidence_when_m19
#print axioms flag19_of_LoFaro
#print axioms line_contains_four_when_m20
#print axioms flag20_of_two_disjoint_four

theorem quad_upper_from_outside_point {H : Hypergraph} (hH : H.Valid)
    (hMeet : ∀ x, (fun z => z∈H.vertices ∧ H.degree z=4) x → ∀ y, (fun z => z∈H.vertices ∧ H.degree z=4) y →
      ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e)
    {e : List Nat} (he : e ∈ H.edges) {x : Nat}
    (hx : (fun z => z∈H.vertices ∧ H.degree z=4) x) (hxe : x ∉ e) :
    e.countP (fun y => decide (H.degree y=4)) ≤ 4 := by
  classical
  let B := e.filter (fun y => decide (H.degree y=4))
  let A := H.edges.filter (fun f => decide (x ∈ f))
  have propB : ∀ y ∈ B, (fun z => z∈H.vertices ∧ H.degree z=4) y ∧ y∈e := by
    intro y hy
    have h := List.mem_filter.mp hy
    exact ⟨⟨(hH.2.2.1 e he).2.2 h.1,decide_eq_true_eq.mp h.2⟩,h.1⟩
  have hhit : ∀ y ∈ B, ∃ f ∈ A, y ∈ f := by
    intro y hy
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (propB y hy).1
    exact ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true hxf⟩,hyf⟩
  let pick : Nat → List Nat := fun y =>
    if h : y∈B then Classical.choose (hhit y h) else []
  have hPick : ∀ y ∈ B, pick y ∈ A ∧ y ∈ pick y := by
    intro y hy
    simpa only [pick,dite_eq_left hy] using Classical.choose_spec (hhit y hy)
  have hB : B.Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  have hP : (B.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p := List.nodup_iff_pairwise_ne.mp hB)
    intro y z hy hz hn heq
    have hf := List.mem_filter.mp (hPick y hy).1
    have hneq : e ≠ pick y := fun h => hxe (h.symm ▸ decide_eq_true_eq.mp hf.2)
    have hzy : z ∈ pick y := by rw [heq]; exact (hPick z hz).2
    exact hn (at_most_one_common hH he hf.1 hneq
      (propB y hy).2 (propB z hz).2 (hPick y hy).2 hzy)
  have hSub : B.map pick ⊆ A := by
    intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact (hPick y hy).1
  have hL := hP.length_le_of_subset hSub
  have hA : A.length=4 := by
    change (H.edges.filter (fun f => decide (x∈f))).length=4
    rw [← List.countP_eq_length_filter]
    exact hx.2
  simpa only [List.length_map,B,← List.countP_eq_length_filter,hA] using hL


def quadPoints (H : Hypergraph) : List Nat :=
  H.vertices.filter (fun x => decide (H.degree x=4))

def qdegree (H : Hypergraph) (e : List Nat) : Nat :=
  (quadPoints H).countP (fun x => decide (x∈e))

private theorem quad_mem {H : Hypergraph} {x : Nat} :
    x∈quadPoints H ↔ x∈H.vertices ∧ H.degree x=4 := by
  simp only [quadPoints,List.mem_filter,decide_eq_true_eq]

private theorem qdegree_symmetric {H : Hypergraph} (hH : H.Valid)
    {e : List Nat} (he : e∈H.edges) :
    qdegree H e = e.countP (fun x => decide (H.degree x=4)) := by
  rw [qdegree,List.countP_eq_length_filter,List.countP_eq_length_filter]
  let A := (quadPoints H).filter (fun x => decide (x∈e))
  let B := e.filter (fun x => decide (H.degree x=4))
  have hA : A.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.1)
  have hB : B.Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  have hAB : A ⊆ B := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨decide_eq_true_eq.mp hx2,decide_eq_true (quad_mem.mp hx1).2⟩
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨hxe,hx3⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr
      ⟨quad_mem.mpr ⟨(hH.2.2.1 e he).2.2 hxe,decide_eq_true_eq.mp hx3⟩,decide_eq_true hxe⟩
  exact Nat.le_antisymm (hA.length_le_of_subset hAB) (hB.length_le_of_subset hBA)

theorem qdegree_pos_when_no_high20 {H : Hypergraph} (hH : H.Valid) (hm : H.m=20)
    (hMax : ∀ x∈H.vertices, H.degree x≤4) {e : List Nat} (he : e∈H.edges) :
    1 ≤ qdegree H e := by
  obtain ⟨x,hxe,h4⟩ := line_contains_four_when_m20 hH hm he
  have hx := (hH.2.2.1 e he).2.2 hxe
  have heq : H.degree x=4 := by have := hMax x hx; omega
  exact List.countP_pos_iff.mpr ⟨x,quad_mem.mpr ⟨hx,heq⟩,decide_eq_true hxe⟩

private theorem quad_degrees_sum {H : Hypergraph} :
    (H.edges.map (qdegree H)).sum = 4*(quadPoints H).length := by
  unfold qdegree
  rw [transpose H.edges (quadPoints H) (fun e x => decide (x∈e))]
  have hEq : ∀ x∈quadPoints H, H.edges.countP (fun e => decide (x∈e))=4 :=
    fun _ hx => (quad_mem.mp hx).2
  rw [List.map_congr_left hEq,sum_map_const,Nat.mul_comm]

private theorem quad_concurrent20_impossible {H : Hypergraph} (hH : H.Valid) (hm : H.m=20)
    (hMax : ∀ x∈H.vertices, H.degree x≤4) {e : List Nat} (he : e∈H.edges)
    (hc : ∀ x∈quadPoints H, x∈e) : False := by
  let L := H.edges.erase e
  have hE : qdegree H e=(quadPoints H).length :=
    List.countP_eq_length.mpr (fun x hx => decide_eq_true (hc x hx))
  have hF : ∀ f∈L, qdegree H f=1 := by
    intro f hf
    obtain ⟨hn,hfH⟩ := hH.2.1.mem_erase_iff.mp hf
    have hSub : (quadPoints H).filter (fun x => decide (x∈f)) ⊆
        e.filter (fun x => decide (x∈f)) := by
      intro x hx
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hc x h1,h2⟩
    have hN : ((quadPoints H).filter (fun x => decide (x∈f))).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup hH.1 : (quadPoints H).Nodup)
    have hl := hN.length_le_of_subset hSub
    rw [hH.2.2.2 e he f hfH (Ne.symm hn)] at hl
    have hp := qdegree_pos_when_no_high20 hH hm hMax hfH
    unfold qdegree at hp ⊢
    rw [List.countP_eq_length_filter] at hp ⊢
    omega
  have hsum := quad_degrees_sum (H := H)
  have hp : (H.edges.map (qdegree H)).Perm ((e::L).map (qdegree H)) :=
    (List.perm_cons_erase he).map _
  have hSumPerm {p q : List Nat} (h : p.Perm q) : p.sum=q.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp only [List.sum_cons,ih]
    | swap x y _ => simp only [List.sum_cons]; omega
    | trans _ _ i₁ i₂ => exact i₁.trans i₂
  rw [hSumPerm hp,List.map_cons,List.sum_cons,hE,List.map_congr_left hF,
    sum_map_const,Nat.mul_one,List.length_erase_of_mem he] at hsum
  unfold Hypergraph.m at hm
  omega

private theorem sum_map_mul_left {α : Type} (l : List α) (f : α→Nat) (k : Nat) :
    (l.map (fun x => k*f x)).sum = k*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem mul_indicator_sum {α : Type} (l : List α) (p : α→Bool) (k : Nat) :
    (l.map (fun x => if p x then k else 0)).sum = k*l.countP p := by
  rw [← indicator_sum,← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases p x <;> simp

private theorem weighted_transpose {α β : Type} (xs : List α) (ys : List β)
    (R : α→β→Bool) (w : β→Nat) :
    (xs.map (fun x => ((ys.filter (R x)).map w).sum)).sum =
    (ys.map (fun y => w y * xs.countP (fun x => R x y))).sum := by
  induction ys with
  | nil =>
    simp only [List.filter_nil,List.map_nil,List.sum_nil,sum_map_const,Nat.mul_zero]
  | cons y ys ih =>
    have heq : ∀ x∈xs, ((List.filter (R x) (y::ys)).map w).sum =
        (if R x y then w y else 0)+((List.filter (R x) ys).map w).sum := by
      intro x _
      cases h : R x y <;> simp [h]
    rw [List.map_congr_left heq,sum_map_add,mul_indicator_sum,ih,List.map_cons,List.sum_cons]

private theorem count_eq_for_nodup {α : Type} [DecidableEq α] {L : List α}
    (hN : L.Nodup) {x : α} (hx : x∈L) : L.countP (fun y => decide (y=x))=1 := by
  have hFirst : 1 ≤ L.countP (fun y => decide (y=x)) :=
    List.countP_pos_iff.mpr ⟨x,hx,by simp⟩
  let F := L.filter (fun y => decide (y=x))
  have hF : F.Nodup := List.filter_sublist.nodup hN
  have hSub : F ⊆ [x] := by
    intro y hy
    have he := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    simp [he]
  have hUp := hF.length_le_of_subset hSub
  change (L.filter (fun y => decide (y=x))).length ≤ [x].length at hUp
  rw [← List.countP_eq_length_filter] at hUp
  have hLen : ([x] : List α).length=1 := rfl
  omega

private theorem quad_common_count {H : Hypergraph} (hH : H.Valid) {x y : Nat}
    (hne : x≠y) (hxy : ∃ e∈H.edges, x∈e ∧ y∈e) :
    (H.edges.filter (fun e => decide (x∈e))).countP (fun e => decide (y∈e))=1 := by
  obtain ⟨e,he,hxe,hye⟩ := hxy
  let A := H.edges.filter (fun f => decide (x∈f))
  let F := A.filter (fun f => decide (y∈f))
  have hN : F.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1)
  have hE : e∈F := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨he,decide_eq_true hxe⟩,decide_eq_true hye⟩
  have hSub : F ⊆ [e] := by
    intro f hf
    obtain ⟨hf1,hyf⟩ := List.mem_filter.mp hf
    obtain ⟨hfH,hxf⟩ := List.mem_filter.mp hf1
    have hEq : f=e := by
      by_cases d : f=e
      · exact d
      · exact False.elim (hne (at_most_one_common hH hfH he d
          (decide_eq_true_eq.mp hxf) (decide_eq_true_eq.mp hyf) hxe hye))
    simp [hEq]
  have hUp := hN.length_le_of_subset hSub
  have hLo : 0<F.length := List.length_pos_of_mem hE
  have hLen : ([e] : List (List Nat)).length=1 := rfl
  rw [List.countP_eq_length_filter]
  change F.length=1
  omega

private theorem quad_star_weight_sum {H : Hypergraph} (hH : H.Valid)
    (hMeet : ∀ x∈quadPoints H, ∀ y∈quadPoints H, ∃ e∈H.edges, x∈e ∧ y∈e)
    {x : Nat} (hx : x∈quadPoints H) :
    ((H.edges.filter (fun e => decide (x∈e))).map (qdegree H)).sum =
      (quadPoints H).length+3 := by
  let A := H.edges.filter (fun e => decide (x∈e))
  have hA : A.length=4 := by
    change (H.edges.filter (fun e => decide (x∈e))).length=4
    rw [← List.countP_eq_length_filter]
    exact (quad_mem.mp hx).2
  unfold qdegree
  rw [transpose A (quadPoints H) (fun e y => decide (y∈e))]
  have hN : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  have hCount : ∀ y∈quadPoints H, A.countP (fun e => decide (y∈e)) =
      1+(if decide (y=x) then 3 else 0) := by
    intro y hy
    by_cases he : y=x
    · subst y
      have hEq : A.countP (fun e => decide (x∈e))=A.length :=
        List.countP_eq_length.mpr (fun f hf => (List.mem_filter.mp hf).2)
      simp [hEq,hA]
    · have h1 := quad_common_count hH (Ne.symm he) (hMeet x hx y hy)
      simpa [he,A] using h1
  rw [List.map_congr_left hCount,sum_map_add,sum_map_const,Nat.mul_one,
    mul_indicator_sum,count_eq_for_nodup hN hx]

private theorem quad_squares_when_meeting {H : Hypergraph} (hH : H.Valid)
    (hMeet : ∀ x∈quadPoints H, ∀ y∈quadPoints H, ∃ e∈H.edges, x∈e ∧ y∈e) :
    (H.edges.map (fun e => qdegree H e * qdegree H e)).sum =
      (quadPoints H).length *((quadPoints H).length+3) := by
  have h := weighted_transpose (quadPoints H) H.edges (fun x e => decide (x∈e)) (qdegree H)
  rw [List.map_congr_left (fun _ hx => quad_star_weight_sum hH hMeet hx),
     sum_map_const] at h
  exact h.symm

theorem flag20 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=20) : t≤7 := by
  classical
  by_cases high : ∃ x∈H.vertices, 5≤H.degree x
  · obtain ⟨x,hx,hd⟩ := high
    exact flag20_if_high hH ht hm hx hd
  have hMax : ∀ x∈H.vertices, H.degree x≤4 := by
    intro x hx
    by_cases h : H.degree x≤4
    · exact h
    · exact False.elim (high ⟨x,hx,by omega⟩)
  by_cases hPair : ∃ x∈quadPoints H, ∃ y∈quadPoints H, StarsDisjoint H x y
  · obtain ⟨x,hx,y,hy,hd⟩ := hPair
    have hne : x≠y := by
      intro he
      subst y
      have hpos : 0 < H.edges.countP (fun e => decide (x∈e)) := by
        change 0 < H.degree x
        rw [(quad_mem.mp hx).2]
        decide
      obtain ⟨e,he,hp⟩ := List.countP_pos_iff.mp hpos
      exact hd e he (decide_eq_true_eq.mp hp) (decide_eq_true_eq.mp hp)
    exact flag20_of_two_disjoint_four hH ht hm (quad_mem.mp hx).1 (quad_mem.mp hy).1
      (quad_mem.mp hx).2 (quad_mem.mp hy).2 hne hd
  exfalso
  have hMeet : ∀ x∈quadPoints H, ∀ y∈quadPoints H, ∃ e∈H.edges, x∈e ∧ y∈e := by
    intro x hx y hy
    by_cases h : ∃ e∈H.edges, x∈e ∧ y∈e
    · exact h
    · exact False.elim (hPair ⟨x,hx,y,hy,fun e he hxe hye => h ⟨e,he,hxe,hye⟩⟩)
  have hNoCommon : ∀ e∈H.edges, ∃ x∈quadPoints H, x∉e := by
    intro e he
    by_cases hc : ∃ x∈quadPoints H, x∉e
    · exact hc
    · refine False.elim (quad_concurrent20_impossible hH hm hMax he ?_)
      intro x hx
      by_cases hxe : x∈e
      · exact hxe
      · exact False.elim (hc ⟨x,hx,hxe⟩)
  have hUp : ∀ e∈H.edges, qdegree H e≤4 := by
    intro e he
    obtain ⟨x,hx,hxe⟩ := hNoCommon e he
    rw [qdegree_symmetric hH he]
    exact quad_upper_from_outside_point hH (fun x hx y hy => hMeet x (quad_mem.mpr hx) y
      (quad_mem.mpr hy)) he (quad_mem.mp hx) hxe
  have hLo : ∀ e∈H.edges, 1≤qdegree H e :=
    fun _ he => qdegree_pos_when_no_high20 hH hm hMax he
  let q := (quadPoints H).length
  have hS := quad_degrees_sum (H := H)
  have hW := quad_squares_when_meeting hH hMeet
  change (H.edges.map (qdegree H)).sum=4*q at hS
  change (H.edges.map (fun e => qdegree H e*qdegree H e)).sum=q*(q+3) at hW
  have hlim : q≤13 := by
    have hE : H.edges ≠ [] := by
      intro he
      simp [Hypergraph.m,he] at hm
    obtain ⟨e,he⟩ : ∃ e, e∈H.edges := by
      cases he : H.edges with
      | nil => exact False.elim (hE he)
      | cons e es => exact ⟨e,by simp⟩
    obtain ⟨x,hxe,hd⟩ := line_contains_four_when_m20 hH hm he
    have hxV := (hH.2.2.1 e he).2.2 hxe
    have hd4 : H.degree x=4 := by have := hMax x hxV; omega
    have hx : x∈quadPoints H := quad_mem.mpr ⟨hxV,hd4⟩
    let L := H.edges.filter (fun f => decide (x∈f))
    have hxLen : L.length=4 := by
      change (H.edges.filter (fun f => decide (x∈f))).length=4
      rw [← List.countP_eq_length_filter]
      exact hd4
    have hMass := quad_star_weight_sum hH hMeet hx
    change (L.map (qdegree H)).sum=q+3 at hMass
    have hl := sum_map_le L (qdegree H) (fun _ => 4)
      (fun f hf => hUp f (List.mem_filter.mp hf).1)
    rw [sum_map_const,hxLen,hMass] at hl
    omega
  have small_q : ∀ j:Nat, 1≤j → j≤4 → j*j+4≤5*j := by
    intro j hb ht'
    have h : j=1∨j=2∨j=3∨j=4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have hMoment := sum_map_le H.edges (fun e => qdegree H e*qdegree H e+4)
    (fun e => 5*qdegree H e) (fun e he => small_q _ (hLo e he) (hUp e he))
  rw [sum_map_add,sum_map_const,sum_map_mul_left,hS,hW] at hMoment
  change q*(q+3)+H.m*4 ≤ 5*(4*q) at hMoment
  have hTable : (List.range 14).all (fun z => decide (20*z < z*(z+3)+80))=true := by
    decide +kernel
  have hn := decide_eq_true_eq.mp (List.all_eq_true.mp hTable q (List.mem_range.mpr (by omega)))
  omega

/-- All three arithmetic geometric-flag bands, with only the explicit
    prior STS(19) packing theorem supplied externally. -/
theorem flagOK_semantic_of_LoFaro (hST : LoFaroSTS19Packing) {H : Hypergraph} {t T : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hLower : T≤t) : flagOK T H.m=true := by
  cases hc : flagOK T H.m with
  | true => rfl
  | false =>
    unfold flagOK at hc
    have hcase : (6 ≤ T ∧ 11 ≤ H.m ∧ H.m ≤ 12) ∨
             (7 ≤ T ∧ 13 ≤ H.m ∧ H.m ≤ 15) ∨ (8 ≤ T ∧ 16 ≤ H.m ∧ H.m ≤ 20) := by
      by_cases hC : (6 ≤ T ∧ 11 ≤ H.m ∧ H.m ≤ 12) ∨
          (7 ≤ T ∧ 13 ≤ H.m ∧ H.m ≤ 15) ∨ (8 ≤ T ∧ 16 ≤ H.m ∧ H.m ≤ 20)
      · exact hC
      · rw [decide_eq_false hC] at hc
        contradiction
    rcases hcase with h|h|h
    · have := flag11_12_true hH ht h.2
      omega
    · have := flag13_14_15_true hH ht h.2
      omega
    · by_cases hh : H.m≤18
      · have := flag16_17_18_true hH ht ⟨h.2.1,hh⟩
        omega
      · by_cases h19 : H.m=19
        · have := flag19_of_LoFaro hST hH ht h19
          omega
        · have := flag20 hH ht (by omega)
          omega

#print axioms quad_upper_from_outside_point
#print axioms quad_concurrent20_impossible
#print axioms quad_squares_when_meeting
#print axioms flag20
#print axioms flagOK_semantic_of_LoFaro


private theorem perm_nat_sum {p q : List Nat} (h : p.Perm q) : p.sum=q.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y _ => simp only [List.sum_cons]; omega
  | trans _ _ i₁ i₂ => exact i₁.trans i₂

private theorem vertex_filter_perm_edge {H : Hypergraph} (hv : H.Valid)
    {e : List Nat} (he : e∈H.edges) :
    (H.vertices.filter (fun x => decide (x∈e))).Perm e := by
  have hF : (H.vertices.filter (fun x => decide (x∈e))).Nodup := List.filter_sublist.nodup hv.1
  obtain ⟨heN,_,heS⟩ := hv.2.2.1 e he
  apply (List.perm_ext_iff_of_nodup hF heN).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hx => ⟨heS hx,hx⟩⟩

theorem global_degree_sum {H : Hypergraph} (hH : H.Valid) :
    (H.vertices.map H.degree).sum = 9*H.m := by
  unfold Hypergraph.degree
  rw [transpose H.vertices H.edges (fun x y => decide (x∈y))]
  have hD : ∀ e∈H.edges, H.vertices.countP (fun x => decide (x∈e))=9 := by
    intro e he
    rw [List.countP_eq_length_filter,(vertex_filter_perm_edge hH he).length_eq,
      (hH.2.2.1 e he).2.1]
  rw [List.map_congr_left hD,sum_map_const]
  exact Nat.mul_comm _ _

theorem degree_sum_on_edge {H : Hypergraph} (hH : H.Valid) {e : List Nat}
    (he : e∈H.edges) : (e.map H.degree).sum=H.m+8 := by
  have hd : ∀ x∈e, H.degree x=(H.degree x-1)+1 := by
    intro x hx
    have h0 : 0 < H.degree x :=
      List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    omega
  rw [List.map_congr_left hd,sum_map_add,sum_map_const,Nat.mul_one,local_degree_excess hH he,
    (hH.2.2.1 e he).2.1]
  have hm0 : 0 < H.m := List.length_pos_of_mem he
  omega

theorem global_degree_square_sum {H : Hypergraph} (hH : H.Valid) :
    (H.vertices.map (fun x => H.degree x * H.degree x)).sum = H.m*(H.m+8) := by
  have ht := weighted_transpose H.edges H.vertices (fun e x => decide (x∈e)) H.degree
  have hEq : ∀ e∈H.edges,
      ((H.vertices.filter (fun x => decide (x∈e))).map H.degree).sum = H.m+8 := by
    intro e he
    rw [perm_nat_sum ((vertex_filter_perm_edge hH he).map H.degree),degree_sum_on_edge hH he]
  rw [List.map_congr_left hEq,sum_map_const] at ht
  exact ht.symm

private theorem elementary_square (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  by_cases h : a≤b
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm c a]
    omega
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show b≤a by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm c b]
    omega

theorem natural_cauchy (l : List Nat) :
    l.sum*l.sum ≤ l.length*(l.map (fun x=>x*x)).sum := by
  let S := (l.map (fun x=>x*x)).sum
  have hr : ∀ a, (2*l.sum)*a ≤ l.length*(a*a)+S := by
    intro a
    have hw := sum_map_le l (fun b => (2*a)*b) (fun b => a*a+b*b) (by
      intro b _
      rw [Nat.mul_assoc]
      exact elementary_square a b)
    rw [sum_map_mul_left,sum_map_add,sum_map_const,List.map_id',Nat.mul_assoc,Nat.mul_comm a l.sum] at hw
    rwa [Nat.mul_assoc] 
  have hw := sum_map_le l (fun a => (2*l.sum)*a)
    (fun a => l.length*(a*a)+S) (fun a _ => hr a)
  rw [sum_map_mul_left,sum_map_add,sum_map_mul_left,sum_map_const,List.map_id',Nat.mul_assoc] at hw
  change 2*(l.sum*l.sum) ≤ l.length*S+l.length*S at hw
  change l.sum*l.sum ≤ l.length*S
  omega

theorem geometric_cauchy {H : Hypergraph} (hH : H.Valid) :
    81*H.m ≤ H.n*(H.m+8) := by
  by_cases hm : H.m = 0
  · simp [hm]
  have h := natural_cauchy (H.vertices.map H.degree)
  rw [List.length_map,List.map_map,global_degree_sum hH] at h
  change (9*H.m)*(9*H.m) ≤ H.n*(H.vertices.map (fun x => H.degree x*H.degree x)).sum at h
  rw [global_degree_square_sum hH,Nat.mul_mul_mul_comm,
      show 9*9=81 by decide,← Nat.mul_assoc 81 H.m H.m,
      Nat.mul_comm H.m (H.m+8),← Nat.mul_assoc H.n (H.m+8) H.m] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

#print axioms global_degree_sum
#print axioms global_degree_square_sum
#print axioms geometric_cauchy


def Hypergraph.Active (H : Hypergraph) : Prop := ∀ x∈H.vertices, 0<H.degree x

def SmallerCases (H : Hypergraph) : Prop :=
  ∀ (K : Hypergraph) (u : Nat), K.Valid → K.Tau u → K.n<H.n → 10*u≤K.n+K.m

theorem active_of_minimality {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hb : H.n+H.m<10*t) (ih : SmallerCases H) : H.Active := by
  intro x hx
  by_cases hp : 0<H.degree x
  · exact hp
  · exfalso
    have hz : H.degree x=0 := by omega
    have havoids : ∀ e∈H.edges, x∉e := by
      intro e he hxe
      have hd : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hxe⟩
      omega
    have hSame : (H.delete x).edges=H.edges :=
      List.filter_eq_self.mpr (fun e he => decide_eq_true (havoids e he))
    have hv := delete_valid hH x
    obtain ⟨u,hu⟩ := exists_tau hv
    have ⟨hn,hm⟩ := delete_sizes H x hx
    have hN : 0<H.n := List.length_pos_of_mem hx
    have hI := ih (H.delete x) u hv hu (by omega)
    obtain ⟨T,hT,hLen⟩ := hu.1
    have hTC : H.Covers T := ⟨hT.1,fun _ hz => (hH.1.mem_erase_iff.mp (hT.2.1 hz)).2,
      fun e he => hT.2.2 e (hSame.symm ▸ he)⟩
    have ht' := ht.2 T hTC
    omega

private theorem fold_max_upper {α : Type} (L : List α) (f : α→Nat) (k : Nat)
    (h : ∀ x∈L,f x≤k) : L.foldr (fun x a => max (f x) a) 0 ≤ k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.max_le]
    exact ⟨h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem degree_le_maxDegree (H : Hypergraph) {x : Nat} (hx : x∈H.vertices) :
    H.degree x≤H.maxDegree := by
  have aux (L : List Nat) (h : x∈L) :
      H.degree x≤L.foldr (fun y a => max (H.degree y) a) 0 := by
    induction L with
    | nil => simp at h
    | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with h|h
      · subst y
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact aux H.vertices hx

theorem maxDegree_le_of_minimality {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hb : H.n+H.m<10*t) (ih : SmallerCases H) : H.maxDegree≤8 := by
  apply fold_max_upper
  intro x hx
  by_cases h : H.degree x≤8
  · exact h
  · exact False.elim (large_degree_excluded_by_minimality hH ht hx (by omega) hb ih)

theorem maxDegree_ge_two_of_bad {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hb : H.n+H.m<10*t) : 2≤H.maxDegree := by
  have ht2 := counterexample_tau_ge_two hH ht hb
  have hM := tau_le_pairing hH ht
  have hM' : 3≤H.m := by omega
  obtain ⟨e,he⟩ : ∃ e, e∈H.edges := by
    cases h : H.edges with
    | nil => simp [Hypergraph.m,h] at hM'
    | cons e es => exact ⟨e,by simp⟩
  by_cases h : 2≤H.maxDegree
  · exact h
  · have hSum := sum_map_le e (fun x => H.degree x-1) (fun _ => 0) (by
      intro x hx
      have hd := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx)
      omega)
    rw [sum_map_const,Nat.mul_zero,local_degree_excess hH he] at hSum
    omega

theorem no_degree_one_of_tau_nine {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    {x : Nat} (hd : H.degree x=1) : False := by
  have hp : 0 < H.edges.countP (fun e => decide (x∈e)) := by
    change 0 < H.degree x
    rw [hd]
    decide
  obtain ⟨e,he,hxE⟩ := List.countP_pos_iff.mp hp
  have hxe := decide_eq_true_eq.mp hxE
  obtain ⟨hN,hLen,hSub⟩ := hH.2.2.1 e he
  let T := e.erase x
  have hTC : H.Covers T := by
    refine ⟨hN.erase x,fun _ hy => hSub (hN.mem_erase_iff.mp hy).2,?_⟩
    intro f hf
    by_cases h : f=e
    · subst f
      have hPos : 0 < T.length := by
        change 0 < (e.erase x).length
        rw [List.length_erase_of_mem hxe,hLen]
        decide
      obtain ⟨y,hy⟩ : ∃ y, y∈T := by
        cases hs : T with
        | nil => simp [hs] at hPos
        | cons y ys => exact ⟨y,by simp⟩
      exact ⟨y,hy,(hN.mem_erase_iff.mp hy).2⟩
    · obtain ⟨y,hye,hyf⟩ := commonPoint hH he hf
      have hneq : y≠x := by
        intro hy
        subst y
        have hnd : ([e,f] : List (List Nat)).Nodup := by simp [Ne.symm h]
        have hD := degree_ge_of_edges [e,f] hnd (H := H) (x := x) (by
          intro z hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with h|h <;> subst z
          · exact ⟨he,hxe⟩
          · exact ⟨hf,hyf⟩)
        simp only [List.length_cons,List.length_nil,hd] at hD
        omega
      exact ⟨y,hN.mem_erase_iff.mpr ⟨hneq,hye⟩,hyf⟩
  have hB := ht.2 T hTC
  change 9 ≤ (e.erase x).length at hB
  rw [List.length_erase_of_mem hxe,hLen] at hB
  omega

#print axioms active_of_minimality
#print axioms maxDegree_le_of_minimality
#print axioms maxDegree_ge_two_of_bad
#print axioms no_degree_one_of_tau_nine


/-- Numeric part of original-cell degree profiles. These statements
    concern integer histogram values, not the full cell exclusions. -/
theorem degree_profile_25_4_63 (a b c : Nat)
    (hCount : a+b+c = 63) (hDegree : 2*a+3*b+4*c = 225)
    (hSq : 4*a+9*b+16*c = 825) : a=3 ∧ b=21 ∧ c=39 := by
  omega

theorem degree_profile_25_4_64 (a b c : Nat)
    (hCount : a+b+c = 64) (hDegree : 2*a+3*b+4*c = 225)
    (hSq : 4*a+9*b+16*c = 825) : a=9 ∧ b=13 ∧ c=42 := by
  omega

theorem degree_profile_26_5_63 (a b c d e : Nat)
    (hCount : a+b+c+d+e = 63) (hDegree : a+2*b+3*c+4*d+5*e = 234)
    (hSq : a+4*b+9*c+16*d+25*e = 884) (hMax : 1≤e) :
    a=0 ∧ b=0 ∧ c=19 ∧ d=43 ∧ e=1 := by
  omega

#print axioms degree_profile_25_4_63
#print axioms degree_profile_25_4_64
#print axioms degree_profile_26_5_63


/-- Residual eligibility must hold even when some original vertex slots
    became isolated, and T is only a lower bound on the actual tau. -/
def ResidualAdmissibility : Prop :=
  ∀ (H : Hypergraph) (t T : Nat), H.Valid → H.Tau t → T≤t →
    residual T H.m H.maxDegree H.n = true

/-- Individually checkable ordinary-to-Lean checkpoints.  The active
    hypothesis matches the signed ordinary proofs, which do not count
    isolated point slots. These are premises, not globally declared axioms. -/
structure ActiveCellExclusions : Prop where
  M25D4N63 : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
    H.m=25 → H.maxDegree=4 → H.n=63 → False
  M25D4N64 : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
    H.m=25 → H.maxDegree=4 → H.n=64 → False
  M26D4N63 : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
    H.m=26 → H.maxDegree=4 → H.n=63 → False
  M26D5N63 : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
    H.m=26 → H.maxDegree=5 → H.n=63 → False

/-- The finite scalar certificate is available separately. A final formal
    proof must supply residual eligibility and the four geometric cells. -/
theorem coefficient_of_active_cells (hScalar : FourCellCertificate)
    (hResidual : ResidualAdmissibility) (hCells : ActiveCellExclusions)
    (H : Hypergraph) (t : Nat) (hH : H.Valid) (ht : H.Tau t) :
    10*t≤H.n+H.m := by
  have aux (n : Nat) : ∀ (K : Hypergraph) (u : Nat), K.n=n → K.Valid →
      K.Tau u → 10*u≤K.n+K.m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K u hn hK hu
      by_cases hb : 10*u≤K.n+K.m
      · exact hb
      · have hBad : K.n+K.m<10*u := by omega
        have hSmall : SmallerCases K := by
          intro L v hL hv hN
          exact ih L.n (by omega) L v rfl hL hv
        have hAct := active_of_minimality hK hu hBad hSmall
        have hD₁ := maxDegree_ge_two_of_bad hK hu hBad
        have hD₂ := maxDegree_le_of_minimality hK hu hBad hSmall
        have hu₁ := counterexample_tau_ge_two hK hu hBad
        have hu₂ := tau_le_nine hK hu
        have hM := edges_le_26 K.m K.n (by omega) (geometric_cauchy hK)
        have hCand := hScalar u K.m K.maxDegree K.n hu₁ hu₂ hD₁ hD₂ hM hBad
          (hResidual K u u hK hu (Nat.le_refl _))
        simp only [candidate,decide_eq_true_eq] at hCand
        obtain ⟨rfl,h25|h26⟩ := hCand
        · obtain ⟨hm,hd,hn|hn⟩ := h25
          · exact False.elim (hCells.M25D4N63 K hK hAct hu hm hd hn)
          · exact False.elim (hCells.M25D4N64 K hK hAct hu hm hd hn)
        · obtain ⟨hm,hn,hd|hd⟩ := h26
          · exact False.elim (hCells.M26D4N63 K hK hAct hu hm hd hn)
          · exact False.elim (hCells.M26D5N63 K hK hAct hu hm hd hn)
  exact aux H.n H t rfl hH ht

def oneEdgeExample : Hypergraph := ⟨List.range 9,[List.range 9]⟩

theorem one_edge_valid : oneEdgeExample.Valid := by
  simp [oneEdgeExample,Hypergraph.Valid,List.nodup_range]

theorem one_edge_tau : oneEdgeExample.Tau 1 := by
  refine ⟨⟨[0],?_,rfl⟩,?_⟩
  · refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      have h : x=0 := by simpa using hx
      subst x
      decide
    · intro e he
      have h : e=List.range 9 := by simpa [oneEdgeExample] using he
      subst e
      exact ⟨0,by simp,by decide⟩
  · intro T hT
    obtain ⟨x,hx,_⟩ := hT.2.2 (List.range 9) (by simp [oneEdgeExample])
    exact List.length_pos_of_mem hx

theorem sharp_example : ∃ H : Hypergraph, H.Valid ∧ H.Tau 1 ∧ H.n+H.m=10 :=
  ⟨oneEdgeExample,one_edge_valid,one_edge_tau,by decide⟩

#print axioms coefficient_of_active_cells
#print axioms sharp_example


private theorem twice_pairs (n : Nat) : 2*pairs n=n*(n-1) := by
  unfold pairs
  have h := Nat.mod_add_div (n*(n-1)) 2
  have h0 : n*(n-1)%2=0 := by
    rw [Nat.mul_mod]
    cases n with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one]
      rcases Nat.mod_two_eq_zero_or_one k with he|ho
      · rw [he,Nat.mul_zero]
      · have hk : (k+1)%2=0 := by omega
        change (k+1)%2 * (k%2) %2=0
        rw [hk,Nat.zero_mul]
  omega

private theorem pair_sum_upper (D : Nat) (l : List Nat) (hd : ∀ a∈l, a≤D) :
    2*(l.map pairs).sum ≤ (D-1)*l.sum := by
  have h := sum_map_le l (fun a => 2*pairs a) (fun a => (D-1)*a) (by
    intro a ha
    rw [twice_pairs,Nat.mul_comm a (a-1)]
    apply Nat.mul_le_mul_right
    have h := hd a ha
    omega)
  rwa [sum_map_mul_left,sum_map_mul_left,List.map_id'] at h

private theorem split_degree_sums (d : Nat) (l : List Nat) (f : Nat→Nat)
    (hb : ∀ a∈l, a≤d) :
    (l.map f).sum =
      ((l.filter (fun a => decide (a<d))).map f).sum +
        l.countP (fun a => decide (a=d))*f d := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hA := hb a (by simp)
    have hAs := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    by_cases hEq : a=d
    · subst a
      simp [hAs,Nat.add_mul,Nat.add_assoc,Nat.add_comm]
    · have hLt : a<d := by omega
      simp [hEq,hLt,hAs,Nat.add_assoc]

theorem hist_realizes_list (D n : Nat) (l : List Nat)
    (hb : ∀ a∈l, a≤D) (hn : l.length≤n) :
    hist D n l.sum (l.map pairs).sum = true := by
  induction D generalizing n l with
  | zero =>
    have h1 : ∀ a∈l, a=0 := fun a ha => by have := hb a ha; omega
    have h2 : ∀ a∈l, pairs a=0 := fun a ha => by rw [h1 a ha]; rfl
    have hl : l.sum=0 := by
      have h := congrArg List.sum (List.map_congr_left (l := l) h1)
      simpa only [List.map_id',sum_map_const,Nat.mul_zero] using h
    rw [List.map_congr_left h2,sum_map_const,Nat.mul_zero,hl]
    rfl
  | succ D ih =>
    cases D with
    | zero =>
      have h2 : ∀ a∈l, pairs a=0 := by
        intro a ha
        have h := hb a ha
        have hCases : a=0∨a=1 := by omega
        rcases hCases with rfl|rfl <;> rfl
      have hL := sum_map_le l (fun x=>x) (fun _=>1) hb
      rw [List.map_id',sum_map_const,Nat.mul_one] at hL
      simp only [hist,List.map_congr_left h2,sum_map_const,Nat.mul_zero,decide_eq_true_eq]
      exact ⟨Nat.le_trans hL hn,True.intro⟩
    | succ j =>
      let d := j+2
      let u := l.filter (fun a => decide (a<d))
      let c := l.countP (fun a => decide (a=d))
      have hC : c≤n := Nat.le_trans List.countP_le_length hn
      have hDa := split_degree_sums d l (fun x=>x) hb
      have hDb := split_degree_sums d l pairs hb
      have hDn := split_degree_sums d l (fun _=>1) hb
      rw [List.map_id',List.map_id'] at hDa
      simp only [sum_map_const,Nat.mul_one] at hDn
      change l.sum=u.sum+c*d at hDa
      change (l.map pairs).sum=(u.map pairs).sum+c*pairs d at hDb
      change l.length=u.length+c at hDn
      have hpD : 0<pairs d := by
        have hMul := twice_pairs d
        have hSmall : 0<d*(d-1) := Nat.mul_pos (by omega) (by omega)
        omega
      have hBound : ¬(l.sum>n*d ∨ 2*(l.map pairs).sum>(d-1)*l.sum) := by
        have hL := sum_map_le l (fun x=>x) (fun _=>d) hb
        rw [List.map_id',sum_map_const] at hL
        have hMono := Nat.mul_le_mul_right d hn
        have hP := pair_sum_upper d l hb
        omega
      have hA : c≤l.sum/d := (Nat.le_div_iff_mul_le (show 0<d by omega)).mpr (by omega)
      have hB : c≤(l.map pairs).sum/pairs d := (Nat.le_div_iff_mul_le hpD).mpr (by omega)
      have hu : ∀ a∈u, a≤j+1 := by
        intro a ha
        have h0 : a<d := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
        omega
      have hI := ih (n-c) u hu (by omega)
      simp only [hist,Bool.or_eq_true,decide_eq_true_eq]
      change (if l.sum > n*d ∨ 2*(l.map pairs).sum>(d-1)*l.sum then false else _) = true
      rw [show (if l.sum > n*d ∨ 2*(l.map pairs).sum>(d-1)*l.sum then false else
        (List.range (min n (min (l.sum/d) ((l.map pairs).sum/pairs d))+1)).any
          (fun c => hist (j+1) (n-c) (l.sum-c*d) ((l.map pairs).sum-c*pairs d))) =
        (List.range (min n (min (l.sum/d) ((l.map pairs).sum/pairs d))+1)).any
          (fun c => hist (j+1) (n-c) (l.sum-c*d) ((l.map pairs).sum-c*pairs d)) by simp [hBound]]
      apply List.any_eq_true.mpr
      refine ⟨c,List.mem_range.mpr (by omega),?_⟩
      rw [show l.sum-c*d=u.sum by omega,show (l.map pairs).sum-c*pairs d=(u.map pairs).sum by omega]
      exact hI


#print axioms hist_realizes_list


private theorem square_pairs_plus (n : Nat) : 2*pairs n+n=n*n := by
  rw [twice_pairs,Nat.mul_sub_left_distrib,Nat.mul_one]
  by_cases h : n=0
  · simp [h]
  · have hN := Nat.mul_le_mul_left n (show 1≤n by omega)
    simp only [Nat.mul_one] at hN
    omega

theorem global_pair_moment {H : Hypergraph} (hH : H.Valid) :
    (H.vertices.map (fun x=>pairs (H.degree x))).sum=pairs H.m := by
  have hh : ∀ x∈H.vertices,
      2*pairs (H.degree x)+H.degree x=H.degree x*H.degree x :=
    fun x _ => square_pairs_plus (H.degree x)
  have h := congrArg List.sum (List.map_congr_left (l := H.vertices) hh)
  rw [sum_map_add,sum_map_mul_left,global_degree_sum hH,global_degree_square_sum hH,
    Nat.mul_add] at h
  have hE := square_pairs_plus H.m
  rw [Nat.mul_comm H.m 8] at h
  omega

private theorem maxfold_attained {α : Type} (f : α→Nat) (l : List α)
    (h : 0<l.foldr (fun a z => max (f a) z) 0) :
    ∃ x∈l, f x=l.foldr (fun a z => max (f a) z) 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    let d := xs.foldr (fun a z => max (f a) z) 0
    change 0 < max (f x) d at h
    by_cases hL : d≤f x
    · refine ⟨x,by simp,?_⟩
      change f x = max (f x) d
      rw [Nat.max_eq_left hL]
    · have hd : f x≤d := by omega
      rw [Nat.max_eq_right hd] at h
      obtain ⟨y,hy,hY⟩ := ih h
      refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
      change f y = max (f x) d
      rw [Nat.max_eq_right hd]
      exact hY

theorem max_degree_attained {H : Hypergraph} (h : 0<H.maxDegree) :
    ∃ x∈H.vertices, H.degree x=H.maxDegree := maxfold_attained H.degree H.vertices h

theorem histogram_of_actual_degrees {H : Hypergraph} (hH : H.Valid) (hd : 0<H.maxDegree) :
    hist H.maxDegree (H.n-1) (9*H.m-H.maxDegree)
      (pairs H.m-pairs H.maxDegree) = true := by
  obtain ⟨x,hx,hxD⟩ := max_degree_attained hd
  let V := H.vertices.erase x
  let L := V.map H.degree
  have hL : L.length=H.n-1 := by
    rw [List.length_map,List.length_erase_of_mem hx]
    rfl
  have hMax : ∀ a∈L, a≤H.maxDegree := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact degree_le_maxDegree H (hH.1.mem_erase_iff.mp hy).2
  have hP := (List.perm_cons_erase hx).map H.degree
  have hA := perm_nat_sum hP
  change (H.vertices.map H.degree).sum = H.degree x+L.sum at hA
  rw [global_degree_sum hH,hxD] at hA
  have hP' := (List.perm_cons_erase hx).map (fun x=>pairs (H.degree x))
  have hB := perm_nat_sum hP'
  change (H.vertices.map (fun x=>pairs (H.degree x))).sum =
    pairs (H.degree x)+(V.map (fun x=>pairs (H.degree x))).sum at hB
  rw [global_pair_moment hH,hxD] at hB
  have hEq : (V.map (fun x=>pairs (H.degree x))).sum=(L.map pairs).sum := by
    rw [List.map_map]
    rfl
  rw [hEq] at hB
  have hI := hist_realizes_list H.maxDegree (H.n-1) L hMax (by omega)
  rwa [show 9*H.m-H.maxDegree=L.sum by omega,
    show pairs H.m-pairs H.maxDegree=(L.map pairs).sum by omega]

#print axioms global_pair_moment
#print axioms histogram_of_actual_degrees


theorem integer_convex (q d : Nat) : 2*q*d ≤ 2*pairs d+q*(q+1) := by
  have hp := square_pairs_plus d
  have hd : 2*q*d+d ≤ d*d+q*(q+1) := by
    by_cases h : q≤d
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      have hc : c≤c*c := by
        by_cases h0 : c=0
        · simp [h0]
        · have hh := Nat.mul_le_mul_left c (show 1≤c by omega)
          simpa only [Nat.mul_one] using hh
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm c q]
      omega
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show d≤q by omega)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm c d]
      omega
  omega

theorem geometric_convex {H : Hypergraph} (hH : H.Valid) (q : Nat) :
    18*q*H.m ≤ 2*pairs H.m+H.n*q*(q+1) := by
  have h := sum_map_le H.vertices (fun x => (2*q)*H.degree x)
    (fun x => 2*pairs (H.degree x)+q*(q+1)) (fun x _ => integer_convex q (H.degree x))
  rw [sum_map_mul_left,global_degree_sum hH,sum_map_add,sum_map_mul_left,
    global_pair_moment hH,sum_map_const] at h
  change (2*q)*(9*H.m) ≤ 2*pairs H.m+H.n*(q*(q+1)) at h
  rw [← Nat.mul_assoc H.n q (q+1)] at h
  have ha : (2*q)*(9*H.m)=18*q*H.m := by
    rw [show 18=2*9 by decide]
    ac_rfl
  rwa [ha] at h

private theorem flatMap_nodup_of_disjoint {α β : Type} (L : List α) (f : α→List β)
    (hN : L.Nodup) (hOne : ∀ a∈L, (f a).Nodup)
    (hTwo : ∀ a∈L, ∀ b∈L, a≠b → ∀ x∈f a, x∉f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hn := List.nodup_cons.mp hN
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hOne a (by simp),?_ ,?_⟩
    · exact ih hn.2 (fun b hb => hOne b (List.mem_cons_of_mem _ hb))
        (fun b hb z hz hne => hTwo b (List.mem_cons_of_mem _ hb) z (List.mem_cons_of_mem _ hz) hne)
    · intro x hx y hy heq
      subst y
      obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp hy
      exact hTwo a (by simp) b (List.mem_cons_of_mem _ hb) (fun h => hn.1 (h.symm ▸ hb)) x hx hxb

theorem pencil_vertex_bound {H : Hypergraph} (hH : H.Valid) {x : Nat} (hx : x∈H.vertices) :
    1+8*H.degree x ≤ H.n := by
  let P := H.edges.filter (fun e => decide (x∈e))
  let A := P.flatMap (fun e => e.erase x)
  have hP (e : List Nat) (he : e∈P) : e∈H.edges ∧ x∈e :=
    ⟨(List.mem_filter.mp he).1,decide_eq_true_eq.mp (List.mem_filter.mp he).2⟩
  have hA : A.Nodup := flatMap_nodup_of_disjoint P (fun e => e.erase x)
    (List.filter_sublist.nodup hH.2.1) (fun e he => (hH.2.2.1 e (hP e he).1).1.erase x)
    (by
      intro e he f hf hne y hye hyf
      have ⟨hyx, hE⟩ := (hH.2.2.1 e (hP e he).1).1.mem_erase_iff.mp hye
      have hF := ((hH.2.2.1 f (hP f hf).1).1.mem_erase_iff.mp hyf).2
      exact hyx (at_most_one_common hH (hP e he).1 (hP f hf).1 hne
        hE (hP e he).2 hF (hP f hf).2))
  have hSub : A ⊆ H.vertices.erase x := by
    intro y hy
    obtain ⟨e,he,hye⟩ := List.mem_flatMap.mp hy
    have hd := (hH.2.2.1 e (hP e he).1).1.mem_erase_iff.mp hye
    exact hH.1.mem_erase_iff.mpr ⟨hd.1,(hH.2.2.1 e (hP e he).1).2.2 hd.2⟩
  have hS := hA.length_le_of_subset hSub
  have hE : ∀ e∈P, (e.erase x).length=8 := by
    intro e he
    rw [List.length_erase_of_mem (hP e he).2,(hH.2.2.1 e (hP e he).1).2.1]
  have hD : P.length=H.degree x := List.countP_eq_length_filter.symm
  change (P.flatMap (fun e => e.erase x)).length ≤ _ at hS
  rw [List.length_flatMap,List.map_congr_left hE,sum_map_const,hD,List.length_erase_of_mem hx] at hS
  have hN : 0 < H.n := List.length_pos_of_mem hx
  change H.degree x*8≤H.n-1 at hS
  omega

theorem maxDegree_pos_of_tau_pos {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hpos : 0<t) : 0<H.maxDegree := by
  have hE : H.edges ≠ [] := by
    intro he
    have hZ : H.Covers [] := by simp [Hypergraph.Covers,he]
    have hR : t≤0 := ht.2 [] hZ
    omega
  obtain ⟨e,he⟩ : ∃ e, e∈H.edges := by
    cases h : H.edges with
    | nil => exact False.elim (hE h)
    | cons e es => exact ⟨e,by simp⟩
  have hLen := (hH.2.2.1 e he).2.1
  obtain ⟨x,hx⟩ : ∃ x, x∈e := by
    cases e with
    | nil => simp at hLen
    | cons x xs => exact ⟨x,by simp⟩
  have hD : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
  exact Nat.lt_of_lt_of_le hD (degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx))

theorem maxDegree_le_edges (H : Hypergraph) : H.maxDegree≤H.m := by
  apply fold_max_upper
  intro x _
  exact List.countP_le_length

theorem maxDegree_after_delete_le {H : Hypergraph} (hH : H.Valid) (x : Nat) :
    (H.delete x).maxDegree ≤ H.maxDegree := by
  apply fold_max_upper
  intro y hy
  exact Nat.le_trans (deletion_degree_le x y)
    (degree_le_maxDegree H (hH.1.mem_erase_iff.mp hy).2)

theorem cheap_semantic {H : Hypergraph} {t T : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hLower : T≤t) (hT : 1≤T) :
    cheap T H.m H.maxDegree H.n=true := by
  have hd := maxDegree_pos_of_tau_pos hH ht (by omega : 0<t)
  obtain ⟨x,hx,hxD⟩ := max_degree_attained hd
  have hDeg := maxDegree_le_edges H
  have hCauchy := geometric_cauchy hH
  have hPencil := pencil_vertex_bound hH hx
  rw [hxD] at hPencil
  have hT₁ := tau_le_pairing hH ht
  have hT₂ := tau_le_delete_pairing hH ht hx
  rw [hxD] at hT₂
  have hIncidence := sum_map_le H.vertices H.degree (fun _ => H.maxDegree)
    (fun y hy => degree_le_maxDegree H hy)
  rw [global_degree_sum hH,sum_map_const] at hIncidence
  have hemost : ∃ e, e∈H.edges := by
    cases h : H.edges with
    | nil => simp [Hypergraph.m,h] at hDeg; omega
    | cons e es => exact ⟨e,by simp⟩
  obtain ⟨e,he⟩ := hemost
  have hEdgeBound := sum_map_le e (fun y => H.degree y-1) (fun _ => H.maxDegree-1) (by
    intro y hy
    have h := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hy)
    omega)
  rw [local_degree_excess hH he,sum_map_const,(hH.2.2.1 e he).2.1] at hEdgeBound
  simp only [cheap,Bool.and_eq_true]
  refine ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · exact ⟨hd,hDeg,by omega,by omega,by omega,hPencil,hIncidence,hCauchy⟩
  · intro q _
    exact decide_eq_true (geometric_convex hH (q+1))

theorem checkLocal_semantic_of_LoFaro (hST : LoFaroSTS19Packing) {H : Hypergraph} {t T : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hLower : T≤t) (hT : 1≤T) :
    checkLocal T H.m H.maxDegree H.n=true := by
  unfold checkLocal
  simp only [Bool.and_eq_true]
  exact ⟨⟨cheap_semantic hH ht hLower hT,flagOK_semantic_of_LoFaro hST hH ht hLower⟩,
    histogram_of_actual_degrees hH (maxDegree_pos_of_tau_pos hH ht (by omega : 0<t))⟩

/-- All scalar residual predicates follow from actual linear-intersecting
    9-uniform geometry, with only Lo Faro as an explicit prior premise.
    In particular residuals need not be active and their T may be a lower
    bound rather than the exact transversal number. -/
theorem residual_admissibility_of_LoFaro (hST : LoFaroSTS19Packing) :
    ResidualAdmissibility := by
  intro H t T
  induction T generalizing H t with
  | zero => intro _ _ _; rfl
  | succ T ih =>
    cases T with
    | zero =>
      intro hH ht hLower
      exact checkLocal_semantic_of_LoFaro hST hH ht hLower (Nat.le_refl 1)
    | succ k =>
      intro hH ht hLower
      have hD := maxDegree_pos_of_tau_pos hH ht (by omega : 0<t)
      obtain ⟨x,hx,hEq⟩ := max_degree_attained hD
      let K := H.delete x
      have hK : K.Valid := delete_valid hH x
      obtain ⟨u,hu⟩ := exists_tau hK
      have huB := tau_lift_minus_one hH ht hu hx
      have hs : k+1≤u := by omega
      have hNewD := maxDegree_pos_of_tau_pos hK hu (by omega : 0<u)
      have hDle := maxDegree_after_delete_le hH x
      change K.maxDegree ≤ H.maxDegree at hDle
      obtain ⟨hn,hm⟩ := delete_sizes H x hx
      change K.n=H.n-1 at hn
      change K.m+H.degree x=H.m at hm
      rw [hEq] at hm
      have hm' : K.m=H.m-H.maxDegree := by omega
      simp only [residual,Bool.and_eq_true,List.any_eq_true]
      refine ⟨checkLocal_semantic_of_LoFaro hST hH ht hLower (by omega),
        K.maxDegree-1,List.mem_range.mpr (by omega),?_⟩
      have r := ih K u hK hu hs
      rwa [hm',hn,show K.maxDegree=K.maxDegree-1+1 by omega] at r

theorem coefficient_of_LoFaro_and_active_cells (hScalar : FourCellCertificate)
    (hST : LoFaroSTS19Packing) (hCells : ActiveCellExclusions)
    (H : Hypergraph) (t : Nat) (hH : H.Valid) (ht : H.Tau t) :
    10*t≤H.n+H.m :=
  coefficient_of_active_cells hScalar (residual_admissibility_of_LoFaro hST) hCells H t hH ht

#print axioms geometric_convex
#print axioms pencil_vertex_bound
#print axioms cheap_semantic
#print axioms checkLocal_semantic_of_LoFaro
#print axioms residual_admissibility_of_LoFaro
#print axioms coefficient_of_LoFaro_and_active_cells


def degreeCountOn (H : Hypergraph) (L : List Nat) (j : Nat) : Nat :=
  L.countP (fun x => decide (H.degree x=j))

private theorem degree_weight_1_to_5
    (H : Hypergraph) (L : List Nat) (f : Nat→Nat)
    (hb : ∀ x∈L, 1≤H.degree x ∧ H.degree x≤5) :
    (L.map (fun x=>f (H.degree x))).sum =
      f 1*degreeCountOn H L 1+f 2*degreeCountOn H L 2+f 3*degreeCountOn H L 3+
      f 4*degreeCountOn H L 4+f 5*degreeCountOn H L 5 := by
  have hEq (x : Nat) (hx : x∈L) :
      f (H.degree x) =
        (if decide (H.degree x=1) then f 1 else 0)+
        (if decide (H.degree x=2) then f 2 else 0)+
        (if decide (H.degree x=3) then f 3 else 0)+
        (if decide (H.degree x=4) then f 4 else 0)+
        (if decide (H.degree x=5) then f 5 else 0) := by
    obtain ⟨hL,hU⟩ := hb x hx
    have hCases : H.degree x=1 ∨ H.degree x=2 ∨ H.degree x=3 ∨
        H.degree x=4 ∨ H.degree x=5 := by omega
    rcases hCases with h|h|h|h|h <;> simp [h]
  rw [List.map_congr_left hEq]
  simp only [sum_map_add,mul_indicator_sum,degreeCountOn]

theorem cell26_5_63_actual_profile {H : Hypergraph} (hH : H.Valid) (hA : H.Active)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63) :
    degreeCountOn H H.vertices 1=0 ∧ degreeCountOn H H.vertices 2=0 ∧
    degreeCountOn H H.vertices 3=19 ∧ degreeCountOn H H.vertices 4=43 ∧
    degreeCountOn H H.vertices 5=1 := by
  have hB : ∀ x∈H.vertices, 1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    have hl := hA x hx
    have hu := degree_le_maxDegree H hx
    omega
  have h₁ := degree_weight_1_to_5 H H.vertices (fun _ => 1) hB
  have h₂ := degree_weight_1_to_5 H H.vertices (fun d=>d) hB
  have h₃ := degree_weight_1_to_5 H H.vertices (fun d=>d*d) hB
  rw [sum_map_const,Nat.mul_one] at h₁
  change H.n = _ at h₁
  rw [hn] at h₁
  rw [global_degree_sum hH,hm] at h₂
  rw [global_degree_square_sum hH,hm] at h₃
  obtain ⟨x,hx,hxD⟩ := max_degree_attained (H := H) (by omega)
  have h₄ : 1≤degreeCountOn H H.vertices 5 :=
    List.countP_pos_iff.mpr ⟨x,hx,decide_eq_true (by omega : H.degree x=5)⟩
  apply degree_profile_26_5_63 _ _ _ _ _ _ _ _ h₄ <;> omega

theorem cell26_5_63_unique_five_point {H : Hypergraph} (hH : H.Valid) (hA : H.Active)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63) :
    ∃ x∈H.vertices, H.degree x=5 ∧
      ∀ y∈H.vertices, H.degree y=5 → y=x := by
  have hP := (cell26_5_63_actual_profile hH hA hm hd hn).2.2.2.2
  let F := H.vertices.filter (fun x=>decide (H.degree x=5))
  have hL : F.length=1 := by
    change (H.vertices.filter (fun x=>decide (H.degree x=5))).length=1
    rw [← List.countP_eq_length_filter]
    exact hP
  cases hF : F with
  | nil => simp [hF] at hL
  | cons x xs =>
    have hxs : xs=[] := by
      apply List.length_eq_zero_iff.mp
      simp only [hF,List.length_cons] at hL
      omega
    have hx : x∈F := by simp [hF]
    refine ⟨x,(List.mem_filter.mp hx).1,decide_eq_true_eq.mp (List.mem_filter.mp hx).2,?_⟩
    intro y hy hyD
    have hy' : y∈F := List.mem_filter.mpr ⟨hy,decide_eq_true hyD⟩
    simpa [hF,hxs] using hy'

theorem cell26_5_63_local_34_profile {H : Hypergraph} (hH : H.Valid) (hA : H.Active)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5)
    {e : List Nat} (he : e∈H.edges) :
    (x∈e → degreeCountOn H e 3=3 ∧ degreeCountOn H e 4=5) ∧
    (x∉e → degreeCountOn H e 3=2 ∧ degreeCountOn H e 4=7) := by
  obtain ⟨hz1,hz2,_,_,hone5⟩ := cell26_5_63_actual_profile hH hA hm hd hn
  have local_zero (d : Nat) (hz : degreeCountOn H H.vertices d=0) :
      degreeCountOn H e d=0 := by
    by_cases h : degreeCountOn H e d=0
    · exact h
    · have hP : 0<degreeCountOn H e d := by omega
      obtain ⟨z,hze,hD⟩ := List.countP_pos_iff.mp hP
      have hV := (hH.2.2.1 e he).2.2 hze
      have hh : 0<degreeCountOn H H.vertices d := List.countP_pos_iff.mpr ⟨z,hV,hD⟩
      omega
  have hd₁ := local_zero 1 hz1
  have hd₂ := local_zero 2 hz2
  have hB : ∀ y∈e, 1≤H.degree y ∧ H.degree y≤5 := by
    intro y hy
    have hy' := (hH.2.2.1 e he).2.2 hy
    have hl := hA y hy'
    have hu := degree_le_maxDegree H hy'
    omega
  have h₁ := degree_weight_1_to_5 H e (fun _=>1) hB
  have h₂ := degree_weight_1_to_5 H e (fun d=>d) hB
  rw [sum_map_const,Nat.mul_one,(hH.2.2.1 e he).2.1] at h₁
  rw [degree_sum_on_edge hH he,hm] at h₂
  obtain ⟨z,hz,hzD,hu⟩ := cell26_5_63_unique_five_point hH hA hm hd hn
  have hEq : z=x := (hu x hx hxD).symm
  subst z
  have h5eq : degreeCountOn H e 5=e.countP (fun y=>decide (y=x)) := by
    apply List.countP_congr
    intro y hy
    simp only [decide_eq_true_eq]
    exact ⟨hu y ((hH.2.2.1 e he).2.2 hy),fun h=>h.symm ▸ hxD⟩
  refine ⟨?_,?_⟩
  · intro hIn
    have hCount := count_eq_for_nodup (hH.2.2.1 e he).1 hIn
    omega
  · intro hOut
    have hCount : e.countP (fun y=>decide (y=x))=0 := by
      by_cases h0 : e.countP (fun y=>decide (y=x))=0
      · exact h0
      · have hP : 0<e.countP (fun y=>decide (y=x)) := by omega
        obtain ⟨y,hy,hY⟩ := List.countP_pos_iff.mp hP
        exact False.elim (hOut ((decide_eq_true_eq.mp hY) ▸ hy))
    omega

/-- Integer averaging in the 21-label mixed block model; this does not
    prove the geometric incidence bound below its hypotheses. -/
theorem delta5_small_crossing_average (ps : List Nat) (hL : 57≤ps.length)
    (hSum : ps.sum≤165) : ∃ p∈ps, p≤2 := by
  classical
  by_cases h : ∃ p∈ps, p≤2
  · exact h
  · exfalso
    have hS := sum_map_le ps (fun _=>3) (fun p=>p)
      (fun p hp => by
        by_cases hh : 3≤p
        · exact hh
        · exact False.elim (h ⟨p,hp,by omega⟩))
    rw [sum_map_const,List.map_id'] at hS
    omega

theorem delta5_residual_trace_moment (p a b c d : Nat) (hp : p≤2)
    (hCount : a+b+c+d=60-p) (hInc : a+2*b+3*c+4*d=117)
    (hPair : b+3*c+6*d=78) : c+3*d=21-p ∧ 19≤c+3*d := by
  omega

theorem double_fano_no_central_lift (l r p q : Nat) (hCap : p+q≤1)
    (hBalance : 3*l+2*p=3*r+2*q) : p=0 ∧ q=0 := by
  omega

#print axioms cell26_5_63_actual_profile
#print axioms cell26_5_63_unique_five_point
#print axioms cell26_5_63_local_34_profile
#print axioms delta5_small_crossing_average
#print axioms delta5_residual_trace_moment
#print axioms double_fano_no_central_lift


def Hypergraph.uncovered (H : Hypergraph) (S : List Nat) : List (List Nat) :=
  H.edges.filter (fun e=> !(S.any (fun x=>decide (x∈e))))

private theorem list_cover_union (V L R : List Nat) (hL : L ⊆ V)
    (hR : R.Nodup) (hRS : R ⊆ V) :
    ∃ U, U.Nodup ∧ U ⊆ V ∧ U.length ≤ L.length+R.length ∧ L ⊆ U ∧ R ⊆ U := by
  induction L with
  | nil => exact ⟨R,hR,hRS,by simp,by simp,fun _ hx=>hx⟩
  | cons x xs ih =>
    obtain ⟨T,hT,hTV,hLen,hX,hRT⟩ := ih (fun y hy=>hL (List.mem_cons_of_mem _ hy))
    have hx := hL (show x∈x::xs by simp)
    obtain ⟨U,hU,hUV,hUT,hxU,hSub⟩ := addPointCover V T x hx hT hTV
    refine ⟨U,hU,hUV,?_,?_,fun y hy=>hSub (hRT hy)⟩
    · simp only [List.length_cons]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hxU
      · exact hSub (hX hy)

/-- Complete any prescribed set of primal points by pairing uncovered
    edge labels. This is useful for all four residual-cell transfers. -/
theorem tau_le_selected_plus_uncovered_pairs {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (ht : H.Tau t) (S : List Nat) (hS : S ⊆ H.vertices) :
    t ≤ S.length+((H.uncovered S).length+1)/2 := by
  classical
  let E := H.uncovered S
  have hE : ∀ e∈E, e∈H.edges := fun _ h=> (List.mem_filter.mp h).1
  obtain ⟨T,hT,hTV,hLen,hHit⟩ := pairedCoverAux H.vertices E
    (fun e he=>(hH.2.2.1 e (hE e he)).2.2)
    (fun e he f hf=>commonPoint hH (hE e he) (hE f hf))
  obtain ⟨U,hU,hUV,hULen,hSU,hTU⟩ := list_cover_union H.vertices S T hS hT hTV
  have hu : H.Covers U := by
    refine ⟨hU,hUV,?_⟩
    intro e he
    by_cases h : ∃ x∈S, x∈e
    · obtain ⟨x,hx,hxe⟩ := h
      exact ⟨x,hSU hx,hxe⟩
    · have hA : S.any (fun x=>decide (x∈e))=false := by
        cases hA : S.any (fun x=>decide (x∈e)) with
        | false => rfl
        | true =>
          obtain ⟨x,hx,hxe⟩ := List.any_eq_true.mp hA
          exact False.elim (h ⟨x,hx,decide_eq_true_eq.mp hxe⟩)
      have hE' : e∈E := List.mem_filter.mpr ⟨he,by simp [hA]⟩
      obtain ⟨x,hx,hxe⟩ := hHit e hE'
      exact ⟨x,hTU hx,hxe⟩
  have hB := ht.2 U hu
  change t≤S.length+(E.length+1)/2
  omega

theorem tau_le_eight_with_six_points_and_four_uncovered {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (ht : H.Tau t) (S : List Nat) (hS : S ⊆ H.vertices)
    (hLen : S.length≤6) (hRest : (H.uncovered S).length≤4) : t≤8 := by
  have := tau_le_selected_plus_uncovered_pairs hH ht S hS
  omega

theorem tau_le_eight_with_seven_points_and_two_uncovered {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (ht : H.Tau t) (S : List Nat) (hS : S ⊆ H.vertices)
    (hLen : S.length≤7) (hRest : (H.uncovered S).length≤2) : t≤8 := by
  have := tau_le_selected_plus_uncovered_pairs hH ht S hS
  omega

#print axioms tau_le_selected_plus_uncovered_pairs
#print axioms tau_le_eight_with_six_points_and_four_uncovered
#print axioms tau_le_eight_with_seven_points_and_two_uncovered


/-- The dual block indexed by point x, represented by its original edge labels. -/
def Hypergraph.star (H : Hypergraph) (x : Nat) : List (List Nat) :=
  H.edges.filter (fun e=>decide (x∈e))

def Hypergraph.mixedPoint (H : Hypergraph) (x y : Nat) : Bool :=
  (H.star x).any (fun e=>decide (y∈e))

private theorem incidence_degree_filter_equal {H : Hypergraph} (hH : H.Valid)
    {e : List Nat} (he : e∈H.edges) (j : Nat) :
    (H.vertices.filter (fun x=>decide (H.degree x=j))).countP (fun x=>decide (x∈e))=
      degreeCountOn H e j := by
  rw [degreeCountOn,List.countP_eq_length_filter,List.countP_eq_length_filter]
  let A := (H.vertices.filter (fun x=>decide (H.degree x=j))).filter (fun x=>decide (x∈e))
  let B := e.filter (fun x=>decide (H.degree x=j))
  have hA : A.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.1)
  have hB : B.Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  have hAB : A ⊆ B := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨decide_eq_true_eq.mp hx2,(List.mem_filter.mp hx1).2⟩
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨hxe,hxj⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨(hH.2.2.1 e he).2.2 hxe,hxj⟩,decide_eq_true hxe⟩
  exact Nat.le_antisymm (hA.length_le_of_subset hAB) (hB.length_le_of_subset hBA)

private theorem star_incidence_once {H : Hypergraph} (hH : H.Valid)
    {x y : Nat} (hne : x≠y) :
    (H.star x).countP (fun e=>decide (y∈e)) =
      if H.mixedPoint x y then 1 else 0 := by
  classical
  cases h : H.mixedPoint x y with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    by_cases hp : (H.star x).countP (fun e=>decide (y∈e))=0
    · exact hp
    · have hpos : 0<(H.star x).countP (fun e=>decide (y∈e)) := by omega
      obtain ⟨e,he,hye⟩ := List.countP_pos_iff.mp hpos
      have hTrue : H.mixedPoint x y=true := List.any_eq_true.mpr ⟨e,he,hye⟩
      rw [h] at hTrue
      contradiction
  | true =>
    simp only [↓reduceIte]
    obtain ⟨e,he,hye⟩ := List.any_eq_true.mp h
    have he' := List.mem_filter.mp he
    exact quad_common_count hH hne ⟨e,he'.1,decide_eq_true_eq.mp he'.2,decide_eq_true_eq.mp hye⟩

/-- Number of degree-j original points touching at least one line of the
    distinguished star equals the sum of their incidences over its lines,
    provided the center does not itself have degree j. -/
theorem mixed_point_count_by_incidence {H : Hypergraph} (hH : H.Valid)
    (x j : Nat) (hxj : H.degree x≠j) :
    (H.vertices.filter (fun y=>decide (H.degree y=j))).countP (H.mixedPoint x)=
      ((H.star x).map (fun e=>degreeCountOn H e j)).sum := by
  let Q := H.vertices.filter (fun y=>decide (H.degree y=j))
  have hRow : ∀ e∈H.star x, Q.countP (fun y=>decide (y∈e))=degreeCountOn H e j := by
    intro e he
    exact incidence_degree_filter_equal hH (List.mem_filter.mp he).1 j
  have h := transpose (H.star x) Q (fun e y=>decide (y∈e))
  rw [List.map_congr_left hRow] at h
  have hCol : ∀ y∈Q, (H.star x).countP (fun e=>decide (y∈e)) =
      if H.mixedPoint x y then 1 else 0 := by
    intro y hy
    have hY := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    apply star_incidence_once hH
    intro heq
    subst y
    exact hxj hY
  rw [List.map_congr_left hCol,indicator_sum] at h
  exact h.symm

theorem cell26_5_63_mixed_counts {H : Hypergraph} (hH : H.Valid) (hA : H.Active)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5) :
    (H.vertices.filter (fun y=>decide (H.degree y=3))).countP (H.mixedPoint x)=15 ∧
    (H.vertices.filter (fun y=>decide (H.degree y=4))).countP (H.mixedPoint x)=25 := by
  have hLocal (e : List Nat) (he : e∈H.star x) :
      degreeCountOn H e 3=3 ∧ degreeCountOn H e 4=5 := by
    obtain ⟨he,hex⟩ := List.mem_filter.mp he
    exact (cell26_5_63_local_34_profile hH hA hm hd hn hx hxD he).1
      (decide_eq_true_eq.mp hex)
  have hLen : (H.star x).length=5 := by
    unfold Hypergraph.star
    rw [← List.countP_eq_length_filter]
    exact hxD
  constructor
  · rw [mixed_point_count_by_incidence hH x 3 (by omega),
      List.map_congr_left (fun e he=>(hLocal e he).1),sum_map_const,hLen]
  · rw [mixed_point_count_by_incidence hH x 4 (by omega),
      List.map_congr_left (fun e he=>(hLocal e he).2),sum_map_const,hLen]

#print axioms star_incidence_once
#print axioms mixed_point_count_by_incidence
#print axioms cell26_5_63_mixed_counts


theorem degree_split_at_delete (H : Hypergraph) (x y : Nat) :
    H.degree y=(H.star x).countP (fun f=>decide (y∈f))+(H.delete x).degree y := by
  simpa only [Hypergraph.degree,Hypergraph.star,Hypergraph.delete,decide_not]
    using List.countP_eq_countP_filter_add H.edges (fun f=>decide (y∈f)) (fun f=>decide (x∈f))

private theorem countP_erase_irrelevant {α : Type} [BEq α] [LawfulBEq α]
    (p : α→Bool) {l : List α} {x : α} (hx : x∈l) (hpx : p x=false) :
    (l.erase x).countP p=l.countP p := by
  have h := (List.perm_cons_erase hx).countP_eq p
  simp only [List.countP_cons,hpx,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at h
  exact h.symm

private theorem countP_disjoint_or {α : Type} (l : List α) (p q : α→Bool)
    (h : ∀ a∈l, p a=true → q a=false) :
    l.countP (fun a=>p a || q a)=l.countP p+l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (by simp)
    cases hp : p a <;> cases hq : q a
    · simp [hp,hq,hs]
    · simp [hp,hq,hs,Nat.add_assoc]
    · simp [hp,hq,hs,Nat.add_assoc]
      omega
    · have hf := ha hp
      rw [hq] at hf
      contradiction

theorem cell26_5_63_shortened_exact_degree_counts {H : Hypergraph} (hH : H.Valid) (hA : H.Active)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5) :
    let K := H.delete x
    K.n=62 ∧ K.m=21 ∧ K.Active ∧
      degreeCountOn K K.vertices 2=15 ∧ degreeCountOn K K.vertices 3=29 ∧
      degreeCountOn K K.vertices 4=18 := by
  classical
  let K := H.delete x
  obtain ⟨h0₁,h0₂,h19,h43,hOne⟩ := cell26_5_63_actual_profile hH hA hm hd hn
  obtain ⟨h15,h25⟩ := cell26_5_63_mixed_counts hH hA hm hd hn hx hxD
  obtain ⟨z,hzV,hzD,huni⟩ := cell26_5_63_unique_five_point hH hA hm hd hn
  have hz : z=x := (huni x hx hxD).symm
  subst z
  have noDeg (k : Nat) (hz : degreeCountOn H H.vertices k=0) :
      ∀ y∈H.vertices, H.degree y≠k := by
    intro y hy hr
    exact (List.countP_eq_zero.mp hz y hy) (decide_eq_true hr)
  have horig : ∀ y∈K.vertices, H.degree y=3 ∨ H.degree y=4 := by
    intro y hy
    obtain ⟨hyx,hyV⟩ := hH.1.mem_erase_iff.mp hy
    have hb := hA y hyV
    have hu := degree_le_maxDegree H hyV
    have hN₁ := noDeg 1 h0₁ y hyV
    have hN₂ := noDeg 2 h0₂ y hyV
    have hN₅ : H.degree y≠5 := fun h => hyx (huni y hyV h)
    omega
  have hsplit : ∀ y∈K.vertices,
      H.degree y = (if H.mixedPoint x y then 1 else 0)+K.degree y := by
    intro y hy
    have hn := (hH.1.mem_erase_iff.mp hy).1
    have hl := degree_split_at_delete H x y
    rw [star_incidence_once hH (Ne.symm hn)] at hl
    exact hl
  have hActive : K.Active := by
    intro y hy
    have h₁ := hsplit y hy
    have h₂ := horig y hy
    split at h₁ <;> omega
  let mixed (j : Nat) (y : Nat) := decide (H.degree y=j) && H.mixedPoint x y
  let inner (j : Nat) (y : Nat) := decide (H.degree y=j) && !(H.mixedPoint x y)
  have hMixed (j : Nat) (hj : j≠5) :
      K.vertices.countP (mixed j) =
        (H.vertices.filter (fun y=>decide (H.degree y=j))).countP (H.mixedPoint x) := by
    have hpx : mixed j x=false := by
      have hh : ¬H.degree x=j := by omega
      simp [mixed,hh]
    change (H.vertices.erase x).countP (mixed j) = _
    rw [countP_erase_irrelevant (mixed j) hx hpx,List.countP_filter]
    apply List.countP_congr
    intro y _
    simp [mixed,Bool.and_comm]
  have hInner (j : Nat) (hj : j≠5) :
      K.vertices.countP (inner j) =
        degreeCountOn H H.vertices j-K.vertices.countP (mixed j) := by
    have hpx : inner j x=false := by
      have hh : ¬H.degree x=j := by omega
      simp [inner,hh]
    have hSum := List.countP_eq_countP_filter_add H.vertices (fun y=>decide (H.degree y=j))
      (H.mixedPoint x)
    rw [List.countP_filter,List.countP_filter] at hSum
    change degreeCountOn H H.vertices j = H.vertices.countP (mixed j)+
      H.vertices.countP (inner j) at hSum
    have hmP : mixed j x=false := by
      have hh : ¬H.degree x=j := by omega
      simp [mixed,hh]
    change (H.vertices.erase x).countP (inner j) =
      degreeCountOn H H.vertices j - (H.vertices.erase x).countP (mixed j)
    rw [countP_erase_irrelevant (inner j) hx hpx,countP_erase_irrelevant (mixed j) hx hmP]
    omega
  have hc2 : degreeCountOn K K.vertices 2=K.vertices.countP (mixed 3) := by
    apply List.countP_congr
    intro y hy
    have hS := hsplit y hy
    have hB := horig y hy
    cases hM : H.mixedPoint x y <;> simp [mixed,hM] at hS ⊢ <;> omega
  have hc3 : degreeCountOn K K.vertices 3 =
      K.vertices.countP (inner 3)+K.vertices.countP (mixed 4) := by
    rw [← countP_disjoint_or K.vertices (inner 3) (mixed 4)]
    · apply List.countP_congr
      intro y hy
      have hS := hsplit y hy
      have hB := horig y hy
      cases hM : H.mixedPoint x y <;> simp [inner,mixed,hM] at hS ⊢ <;> omega
    · intro y _ hi
      have hh : H.degree y=3 := by
        simpa only [inner,Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hi).1
      simp [mixed,hh]
  have hc4 : degreeCountOn K K.vertices 4=K.vertices.countP (inner 4) := by
    apply List.countP_congr
    intro y hy
    have hS := hsplit y hy
    have hB := horig y hy
    cases hM : H.mixedPoint x y <;> simp [inner,hM] at hS ⊢ <;> omega
  have ⟨hN,hM⟩ := delete_sizes H x hx
  change K.n=H.n-1 at hN
  change K.m+H.degree x=H.m at hM
  change K.n=62 ∧ K.m=21 ∧ K.Active ∧ degreeCountOn K K.vertices 2=15 ∧
    degreeCountOn K K.vertices 3=29 ∧ degreeCountOn K K.vertices 4=18
  refine ⟨by omega,by omega,hActive,?_,?_,?_⟩
  · rwa [hc2,hMixed 3 (by decide)]
  · rw [hc3,hInner 3 (by decide),hMixed 3 (by decide),hMixed 4 (by decide),h19,h15,h25]
  · rw [hc4,hInner 4 (by decide),hMixed 4 (by decide),h43,h25]

#print axioms degree_split_at_delete
#print axioms cell26_5_63_shortened_exact_degree_counts


private theorem cell26_5_63_shortening_pointwise {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hxD : H.degree x=5)
    {y : Nat} (hy : y∈(H.delete x).vertices) :
    (H.degree y=3 ∨ H.degree y=4) ∧
      H.degree y=(if H.mixedPoint x y then 1 else 0)+(H.delete x).degree y := by
  obtain ⟨h0₁,h0₂,_,_,_⟩ := cell26_5_63_actual_profile hH hA hm hd hn
  obtain ⟨z,hzV,hzD,huni⟩ := cell26_5_63_unique_five_point hH hA hm hd hn
  obtain ⟨hyx,hyV⟩ := hH.1.mem_erase_iff.mp hy
  have h1 : H.degree y≠1 := fun h => (List.countP_eq_zero.mp h0₁ y hyV) (decide_eq_true h)
  have h2 : H.degree y≠2 := fun h => (List.countP_eq_zero.mp h0₂ y hyV) (decide_eq_true h)
  have h5 : H.degree y≠5 := fun h => hyx ((huni y hyV h).trans (huni x
    (by
      have hp : 0<H.degree x := by omega
      obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
      exact (hH.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)) hxD).symm)
  have hL := hA y hyV
  have hU := degree_le_maxDegree H hyV
  have hS := degree_split_at_delete H x y
  rw [star_incidence_once hH (Ne.symm hyx)] at hS
  exact ⟨by omega,hS⟩

theorem cell26_5_63_shortened_line_quad_count_bounds {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5)
    {e : List Nat} (he : e∈(H.delete x).edges) :
    2≤qdegree (H.delete x) e ∧ qdegree (H.delete x) e≤4 := by
  let K := H.delete x
  have hK := delete_valid hH x
  have hKe : e∈K.edges := he
  obtain ⟨heH,hxe⟩ := List.mem_filter.mp he
  have hmK : K.m=21 := (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).2.1
  have hB : ∀ y∈e, 1≤K.degree y ∧ K.degree y≤5 := by
    intro y hy
    obtain ⟨hOrig,hS⟩ := cell26_5_63_shortening_pointwise hH hA hm hd hn hxD
      ((hK.2.2.1 e hKe).2.2 hy)
    change H.degree y=(if H.mixedPoint x y then 1 else 0)+K.degree y at hS
    split at hS <;> omega
  have hN₁ : degreeCountOn K e 1=0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    obtain ⟨hOrig,hS⟩ := cell26_5_63_shortening_pointwise hH hA hm hd hn hxD
      ((hK.2.2.1 e hKe).2.2 hy)
    simp only [decide_eq_true_eq]
    change H.degree y=(if H.mixedPoint x y then 1 else 0)+K.degree y at hS
    split at hS <;> omega
  have hN₅ : degreeCountOn K e 5=0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    obtain ⟨hOrig,hS⟩ := cell26_5_63_shortening_pointwise hH hA hm hd hn hxD
      ((hK.2.2.1 e hKe).2.2 hy)
    simp only [decide_eq_true_eq]
    change H.degree y=(if H.mixedPoint x y then 1 else 0)+K.degree y at hS
    split at hS <;> omega
  have hUp : degreeCountOn K e 2 ≤ degreeCountOn H e 3 := by
    rw [degreeCountOn,degreeCountOn,List.countP_eq_length_filter,List.countP_eq_length_filter]
    apply (List.filter_sublist.nodup (hK.2.2.1 e hKe).1 :
      (e.filter (fun y=>decide (K.degree y=2))).Nodup).length_le_of_subset
    intro y hy
    obtain ⟨hye,hy2⟩ := List.mem_filter.mp hy
    obtain ⟨hOrig,hS⟩ := cell26_5_63_shortening_pointwise hH hA hm hd hn hxD
      ((hK.2.2.1 e hKe).2.2 hye)
    change H.degree y=(if H.mixedPoint x y then 1 else 0)+K.degree y at hS
    have h2 := decide_eq_true_eq.mp hy2
    have h3 : H.degree y=3 := by split at hS <;> omega
    exact List.mem_filter.mpr ⟨hye,decide_eq_true h3⟩
  have hQ := (cell26_5_63_local_34_profile hH hA hm hd hn hx hxD heH).2
    (decide_eq_true_eq.mp hxe)
  have he₂ := hQ.1
  have hOne := degree_weight_1_to_5 K e (fun _=>1) hB
  have hTwo := degree_weight_1_to_5 K e (fun d=>d) hB
  rw [sum_map_const,Nat.mul_one,(hK.2.2.1 e hKe).2.1,hN₁,hN₅] at hOne
  rw [degree_sum_on_edge hK hKe,hmK,hN₁,hN₅] at hTwo
  rw [qdegree_symmetric hK hKe]
  change 2≤degreeCountOn K e 4 ∧ degreeCountOn K e 4≤4
  omega

theorem cell26_5_63_shortened_quad_pair_moment {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5) :
    let K := H.delete x
    (K.edges.map (fun e=>pairs (qdegree K e))).sum≤96 := by
  let K := H.delete x
  have hP := cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD
  have hmK : K.m=21 := hP.2.1
  have hQs : (quadPoints K).length=18 := by
    unfold quadPoints
    rw [← List.countP_eq_length_filter]
    exact hP.2.2.2.2.2
  have hQ := quad_degrees_sum (H := K)
  rw [hQs] at hQ
  have hI : ∀ j, 2≤j → j≤4 → 2*pairs j+8≤5*j := by
    intro j hL hU
    have h : j=2∨j=3∨j=4 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  have hS := sum_map_le K.edges (fun e=>2*pairs (qdegree K e)+8)
    (fun e=>5*qdegree K e) (by
      intro e he
      obtain ⟨hl,hu⟩ := cell26_5_63_shortened_line_quad_count_bounds hH hA hm hd hn hx hxD he
      exact hI _ hl hu)
  rw [sum_map_add,sum_map_mul_left,sum_map_const,sum_map_mul_left,hQ] at hS
  change 2*(K.edges.map (fun e=>pairs (qdegree K e))).sum+K.m*8≤5*(4*18) at hS
  change (K.edges.map (fun e=>pairs (qdegree K e))).sum≤96
  omega

#print axioms cell26_5_63_shortened_line_quad_count_bounds
#print axioms cell26_5_63_shortened_quad_pair_moment


def orderedUnequal (L : List Nat) : List (Nat×Nat) :=
  L.flatMap (fun a=>(L.erase a).map (fun b=>(a,b)))

private theorem mem_orderedUnequal {L : List Nat} (hn : L.Nodup) {x y : Nat} :
    (x,y)∈orderedUnequal L ↔ x∈L ∧ y∈L ∧ x≠y := by
  unfold orderedUnequal
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,hax,hby⟩
    subst a
    subst b
    obtain ⟨hn,hy⟩ := hn.mem_erase_iff.mp hb
    exact ⟨ha,hy,Ne.symm hn⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨x,hx,y,hn.mem_erase_iff.mpr ⟨Ne.symm hxy,hy⟩,rfl,rfl⟩

private theorem orderedUnequal_nodup {L : List Nat} (hn : L.Nodup) :
    (orderedUnequal L).Nodup := by
  unfold orderedUnequal
  apply flatMap_nodup_of_disjoint L _ hn
  · intro a _
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (hn.erase a)).imp
      (fun h hEq => h (congrArg Prod.snd hEq))
  · intro a ha b hb hab p hp hg
    obtain ⟨x,hx,hEq⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,hEq'⟩ := List.mem_map.mp hg
    have hB := congrArg Prod.fst (hEq.trans hEq'.symm)
    exact hab hB

private theorem orderedUnequal_length (L : List Nat) :
    (orderedUnequal L).length=L.length*(L.length-1) := by
  rw [orderedUnequal,List.length_flatMap]
  have hLen : ∀ a∈L, ((L.erase a).map (fun b=>(a,b))).length = L.length-1 := by
    intro a ha
    rw [List.length_map,List.length_erase_of_mem ha]
  rw [List.map_congr_left hLen,sum_map_const]

def lineQuadPoints (H : Hypergraph) (e : List Nat) : List Nat :=
  (quadPoints H).filter (fun x=>decide (x∈e))

private theorem quad_in_line_iff {H : Hypergraph} {e : List Nat} {x : Nat} :
    x∈lineQuadPoints H e ↔ x∈quadPoints H ∧ x∈e := by
  simp only [lineQuadPoints,List.mem_filter,decide_eq_true_eq]

private theorem line_quad_points_nodup {H : Hypergraph} (hH : H.Valid) (e : List Nat) :
    (lineQuadPoints H e).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.1)

def meetingOrderedQuads (H : Hypergraph) : List (Nat×Nat) :=
  H.edges.flatMap (fun e=>orderedUnequal (lineQuadPoints H e))

private theorem mem_meetingOrderedQuads_iff {H : Hypergraph} (hH : H.Valid) {x y : Nat} :
    (x,y)∈meetingOrderedQuads H ↔
      x≠y ∧ x∈quadPoints H ∧ y∈quadPoints H ∧ ∃ e∈H.edges, x∈e ∧ y∈e := by
  rw [meetingOrderedQuads,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,hm⟩
    obtain ⟨hx,hy,hn⟩ := (mem_orderedUnequal (line_quad_points_nodup hH e)).mp hm
    obtain ⟨hxQ,hxe⟩ := quad_in_line_iff.mp hx
    obtain ⟨hyQ,hye⟩ := quad_in_line_iff.mp hy
    exact ⟨hn,hxQ,hyQ,e,he,hxe,hye⟩
  · rintro ⟨hn,hx,hy,e,he,hxe,hye⟩
    exact ⟨e,he,(mem_orderedUnequal (line_quad_points_nodup hH e)).mpr
      ⟨quad_in_line_iff.mpr ⟨hx,hxe⟩,quad_in_line_iff.mpr ⟨hy,hye⟩,hn⟩⟩

theorem meetingOrderedQuads_nodup {H : Hypergraph} (hH : H.Valid) :
    (meetingOrderedQuads H).Nodup := by
  apply flatMap_nodup_of_disjoint H.edges _ hH.2.1
    (fun e _=>orderedUnequal_nodup (line_quad_points_nodup hH e))
  intro e he f hf heq p hep hfp
  obtain ⟨x,y⟩ := p
  obtain ⟨hxE,hyE,hn⟩ := (mem_orderedUnequal (line_quad_points_nodup hH e)).mp hep
  obtain ⟨hxF,hyF,_⟩ := (mem_orderedUnequal (line_quad_points_nodup hH f)).mp hfp
  exact hn (at_most_one_common hH he hf heq
    (quad_in_line_iff.mp hxE).2 (quad_in_line_iff.mp hyE).2
    (quad_in_line_iff.mp hxF).2 (quad_in_line_iff.mp hyF).2)

theorem meetingOrderedQuads_card (H : Hypergraph) :
    (meetingOrderedQuads H).length = 2*(H.edges.map (fun e=>pairs (qdegree H e))).sum := by
  rw [meetingOrderedQuads,List.length_flatMap,← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [orderedUnequal_length,twice_pairs]
  change (lineQuadPoints H e).length*((lineQuadPoints H e).length-1)=
    (quadPoints H).countP (fun x=>decide (x∈e))*((quadPoints H).countP (fun x=>decide (x∈e))-1)
  rw [List.countP_eq_length_filter]
  rfl

def disjointOrderedQuads (H : Hypergraph) : List (Nat×Nat) :=
  (orderedUnequal (quadPoints H)).filter (fun p=>decide (p∉meetingOrderedQuads H))

theorem mem_disjointOrderedQuads {H : Hypergraph} (hH : H.Valid) {x y : Nat} :
    (x,y)∈disjointOrderedQuads H ↔ x∈quadPoints H ∧ y∈quadPoints H ∧
      x≠y ∧ StarsDisjoint H x y := by
  have hN : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  unfold disjointOrderedQuads
  simp only [List.mem_filter,decide_eq_true_eq,mem_orderedUnequal hN,mem_meetingOrderedQuads_iff hH]
  constructor
  · rintro ⟨⟨hx,hy,hn⟩,hnom⟩
    exact ⟨hx,hy,hn,fun e he hxe hye=> hnom ⟨hn,hx,hy,e,he,hxe,hye⟩⟩
  · rintro ⟨hx,hy,hn,hD⟩
    exact ⟨⟨hx,hy,hn⟩,fun ⟨_,_,_,e,he,hxe,hye⟩=>hD e he hxe hye⟩

private theorem countP_of_all_false (L : List (Nat×Nat)) :
    L.countP (fun _ => true)=L.length := List.countP_eq_length.mpr (fun _ _=>rfl)

private theorem partition_pair_length {H : Hypergraph} (hH : H.Valid) :
    (orderedUnequal (quadPoints H)).length =
    (meetingOrderedQuads H).length+(disjointOrderedQuads H).length := by
  let All := orderedUnequal (quadPoints H)
  let Meet := meetingOrderedQuads H
  let Fin := All.filter (fun p=>decide (p∈Meet))
  have hAllN : All.Nodup := orderedUnequal_nodup (List.filter_sublist.nodup hH.1)
  have hFinN : Fin.Nodup := List.filter_sublist.nodup hAllN
  have hmNodup := meetingOrderedQuads_nodup hH
  have hMatch : Fin.Perm Meet := by
    apply (List.perm_ext_iff_of_nodup hFinN hmNodup).mpr
    intro p
    constructor
    · intro hp
      exact decide_eq_true_eq.mp (List.mem_filter.mp hp).2
    · intro hp
      obtain ⟨x,y⟩ := p
      obtain ⟨hne,hx,hy,_⟩ := (mem_meetingOrderedQuads_iff hH).mp hp
      exact List.mem_filter.mpr ⟨(mem_orderedUnequal (List.filter_sublist.nodup hH.1)).mpr
        ⟨hx,hy,hne⟩,decide_eq_true hp⟩
  have hPart := List.countP_eq_countP_filter_add All (fun _=>true)
    (fun p=>decide (p∈Meet))
  simp only [countP_of_all_false] at hPart
  rw [hMatch.length_eq] at hPart
  exact hPart

theorem cell26_5_63_shortened_disjoint_ordered_count {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5) :
    114≤(disjointOrderedQuads (H.delete x)).length := by
  let K := H.delete x
  have hK := delete_valid hH x
  have hmQ := cell26_5_63_shortened_quad_pair_moment hH hA hm hd hn hx hxD
  have h18 : (quadPoints K).length=18 := by
    unfold quadPoints
    rw [← List.countP_eq_length_filter]
    exact (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).2.2.2.2.2
  have hBig := partition_pair_length hK
  rw [orderedUnequal_length,h18,meetingOrderedQuads_card] at hBig
  change (K.edges.map (fun e=>pairs (qdegree K e))).sum≤96 at hmQ
  change 114≤(disjointOrderedQuads K).length
  have arith (a b : Nat) (ha:a≤96) (hb:306=2*a+b) : 114≤b := by omega
  exact arith _ _ hmQ hBig

#print axioms meetingOrderedQuads_nodup
#print axioms meetingOrderedQuads_card
#print axioms cell26_5_63_shortened_disjoint_ordered_count


/-- Outside labels met by the degree-four blocks through e, counted once. -/
def quadPencilSupport (H : Hypergraph) (e : List Nat) : List (List Nat) :=
  (lineQuadPoints H e).flatMap (fun x=>(H.star x).erase e)

private theorem pencil_support_nodup {H : Hypergraph} (hH : H.Valid)
    {e : List Nat} (he : e∈H.edges) : (quadPencilSupport H e).Nodup := by
  unfold quadPencilSupport
  apply flatMap_nodup_of_disjoint (lineQuadPoints H e) _
    (line_quad_points_nodup hH e)
  · intro x _
    exact (List.filter_sublist.nodup hH.2.1 :
      (H.star x).Nodup).erase e
  · intro x hx y hy hne f hf hg
    obtain ⟨hneFE,hfS⟩ := (List.filter_sublist.nodup hH.2.1 :
      (H.star x).Nodup).mem_erase_iff.mp hf
    have hgS := ((List.filter_sublist.nodup hH.2.1 :
      (H.star y).Nodup).mem_erase_iff.mp hg).2
    have hfD := List.mem_filter.mp hfS
    have hgD := List.mem_filter.mp hgS
    exact hne (at_most_one_common hH he hfD.1 (Ne.symm hneFE)
      (quad_in_line_iff.mp hx).2 (quad_in_line_iff.mp hy).2
      (decide_eq_true_eq.mp hfD.2) (decide_eq_true_eq.mp hgD.2))

private theorem pencil_support_len {H : Hypergraph} {e : List Nat} (he : e∈H.edges) :
    (quadPencilSupport H e).length = 3*qdegree H e := by
  rw [quadPencilSupport,List.length_flatMap]
  have hRow : ∀ x∈lineQuadPoints H e, ((H.star x).erase e).length=3 := by
    intro x hx
    obtain ⟨hxQ,hxe⟩ := quad_in_line_iff.mp hx
    have hStar : (H.star x).length=4 := by
      unfold Hypergraph.star
      rw [← List.countP_eq_length_filter]
      exact (quad_mem.mp hxQ).2
    have heS : e∈H.star x := List.mem_filter.mpr ⟨he,decide_eq_true hxe⟩
    rw [List.length_erase_of_mem heS,hStar]
  rw [List.map_congr_left hRow,sum_map_const,Nat.mul_comm,qdegree,List.countP_eq_length_filter]
  rfl

private theorem pencil_support_owner {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (hf : f∈quadPencilSupport H e) :
    ∃ x∈lineQuadPoints H e, f∈H.edges ∧ f≠e ∧ x∈f := by
  obtain ⟨x,hx,hf'⟩ := List.mem_flatMap.mp hf
  obtain ⟨hn,hfS⟩ := (List.filter_sublist.nodup hH.2.1 :
    (H.star x).Nodup).mem_erase_iff.mp hf'
  obtain ⟨hfH,hxf⟩ := List.mem_filter.mp hfS
  exact ⟨x,hx,hfH,hn,decide_eq_true_eq.mp hxf⟩

/-- Distinct original lines e,f sharing a degree-two point cannot share
    any degree-four point; this is the only required endpoint hypothesis. -/
def NoCommonQuad (H : Hypergraph) (e f : List Nat) : Prop :=
  ∀ x∈lineQuadPoints H e, x∉lineQuadPoints H f

private theorem no_common_quad_symm {H : Hypergraph} {e f : List Nat}
    (h : NoCommonQuad H e f) : NoCommonQuad H f e :=
  fun x hf he=>h x he hf

private theorem no_common_quad_of_degree_two {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hne : e≠f)
    {z : Nat} (hz : H.degree z=2) (hze : z∈e) (hzf : z∈f) :
    NoCommonQuad H e f := by
  intro x hxE hxF
  obtain ⟨hxQ,hxe⟩ := quad_in_line_iff.mp hxE
  obtain ⟨_,hxf⟩ := quad_in_line_iff.mp hxF
  have hEq := at_most_one_common hH he hf hne hxe hze hxf hzf
  subst x
  have h4 := (quad_mem.mp hxQ).2
  omega

private theorem pencil_support_avoids_both {H : Hypergraph} (hH : H.Valid)
    {e f g : List Nat} (hNo : NoCommonQuad H e f) (hg : g∈quadPencilSupport H e) :
    g∈H.edges ∧ g≠e ∧ g≠f := by
  obtain ⟨x,hx,hgH,hgE,hxG⟩ := pencil_support_owner hH hg
  have hgf : g≠f := by
    intro h
    subst g
    exact hNo x hx (quad_in_line_iff.mpr ⟨(quad_in_line_iff.mp hx).1,hxG⟩)
  exact ⟨hgH,hgE,hgf⟩

def commonPencilSupport (H : Hypergraph) (e f : List Nat) : List (List Nat) :=
  (quadPencilSupport H e).filter (fun g=>decide (g∈quadPencilSupport H f))

private theorem common_pencil_lower {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hne : e≠f) (hNo : NoCommonQuad H e f) :
    3*(qdegree H e)+3*(qdegree H f) ≤ H.m-2+(commonPencilSupport H e f).length := by
  let A := quadPencilSupport H e
  let B := quadPencilSupport H f
  let I := commonPencilSupport H e f
  let J := B.filter (fun z=>decide (z∈A))
  let P := B.filter (fun z=>decide (z∉A))
  have hAN := pencil_support_nodup hH he
  have hBN := pencil_support_nodup hH hf
  have hIN : I.Nodup := List.filter_sublist.nodup hAN
  have hJN : J.Nodup := List.filter_sublist.nodup hBN
  have hPerm : I.Perm J := by
    apply (List.perm_ext_iff_of_nodup hIN hJN).mpr
    intro g
    simp only [I,J,commonPencilSupport,A,B,List.mem_filter,decide_eq_true_eq, and_comm]
  have hSplit := List.countP_eq_countP_filter_add B (fun _=>true) (fun z=>decide (z∈A))
  -- 'countP true' as a length equality, with the actual label type.
  have hTrue (L : List (List Nat)) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  change B.countP (fun _=>true) = J.countP (fun _=>true)+P.countP (fun _=>true) at hSplit
  rw [hTrue,hTrue,hTrue,← hPerm.length_eq] at hSplit
  have hP : (A++P).Nodup := by
    rw [List.nodup_append]
    refine ⟨hAN,List.filter_sublist.nodup hBN,?_⟩
    intro a ha b hb hEq
    subst b
    exact (decide_eq_true_eq.mp (List.mem_filter.mp hb).2) ha
  let V := (H.edges.erase e).erase f
  have hs : A++P ⊆ V := by
    intro g hg
    rcases List.mem_append.mp hg with hga|hgb
    · obtain ⟨hgH,hge,hgf⟩ := pencil_support_avoids_both hH hNo hga
      exact (List.mem_erase_of_ne hgf).mpr ((List.mem_erase_of_ne hge).mpr hgH)
    · obtain ⟨hgH,hgf,hge⟩ := pencil_support_avoids_both hH (no_common_quad_symm hNo)
        (List.mem_filter.mp hgb).1
      exact (List.mem_erase_of_ne hgf).mpr ((List.mem_erase_of_ne hge).mpr hgH)
  have hV : V.length=H.m-2 := by
    change ((H.edges.erase e).erase f).length=H.m-2
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hne)).mpr hf),
      List.length_erase_of_mem he]
    unfold Hypergraph.m
    omega
  have hLen := hP.length_le_of_subset hs
  rw [hV,List.length_append] at hLen
  have hLa : A.length=3*qdegree H e := pencil_support_len he
  have hLb : B.length=3*qdegree H f := pencil_support_len hf
  change 3*qdegree H e+3*qdegree H f≤H.m-2+I.length
  omega

#print axioms pencil_support_nodup
#print axioms no_common_quad_of_degree_two
#print axioms common_pencil_lower


def quadCrossChoices (H : Hypergraph) (e f : List Nat) : List (Nat×Nat) :=
  (lineQuadPoints H e).flatMap (fun a=>(lineQuadPoints H f).map (fun b=>(a,b)))

private theorem quad_cross_mem {H : Hypergraph} {e f : List Nat} {a b : Nat} :
    (a,b)∈quadCrossChoices H e f ↔ a∈lineQuadPoints H e ∧ b∈lineQuadPoints H f := by
  simp only [quadCrossChoices,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,hxa,hyb⟩
    subst x
    subst y
    exact ⟨hx,hy⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,ha,b,hb,rfl,rfl⟩

private theorem quad_cross_nodup {H : Hypergraph} (hH : H.Valid) (e f : List Nat) :
    (quadCrossChoices H e f).Nodup := by
  unfold quadCrossChoices
  apply flatMap_nodup_of_disjoint (lineQuadPoints H e) _ (line_quad_points_nodup hH e)
  · intro a _
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (line_quad_points_nodup hH f)).imp
      (fun h hEq => h (congrArg Prod.snd hEq))
  · intro a ha b hb hab p hp hg
    obtain ⟨x,hx,hEq⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,hEq'⟩ := List.mem_map.mp hg
    have hB := congrArg Prod.fst (hEq.trans hEq'.symm)
    exact hab hB

private theorem quad_cross_length (H : Hypergraph) (e f : List Nat) :
    (quadCrossChoices H e f).length=qdegree H e*qdegree H f := by
  rw [quadCrossChoices,List.length_flatMap]
  simp only [List.length_map,sum_map_const]
  simp only [lineQuadPoints,qdegree,List.countP_eq_length_filter]

def crossDirection (_H : Hypergraph) (e f : List Nat) (p : Nat×Nat) : Bool :=
  decide (p.1∈e ∧ p.2∈f)


theorem cross_direction_capacity {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) (hNo : NoCommonQuad H e f) :
    (disjointOrderedQuads H).countP (crossDirection H e f)+
      (commonPencilSupport H e f).length ≤ qdegree H e*qdegree H f := by
  classical
  let I := commonPencilSupport H e f
  let C := quadCrossChoices H e f
  let Meet := meetingOrderedQuads H
  let M := C.filter (fun p=>decide (p∈Meet))
  let D := C.filter (fun p=>decide (p∉Meet))
  let Good := (disjointOrderedQuads H).filter (crossDirection H e f)
  have hI : I.Nodup := List.filter_sublist.nodup (pencil_support_nodup hH he)
  have hOwners : ∀ g∈I, ∃ p : Nat×Nat, p∈M ∧ p.1∈g ∧ p.2∈g := by
    intro g hg
    obtain ⟨hgA,hgB⟩ := List.mem_filter.mp hg
    obtain ⟨a,ha,hgH,_,hag⟩ := pencil_support_owner hH hgA
    obtain ⟨b,hb,_,_,hbg⟩ := pencil_support_owner hH (decide_eq_true_eq.mp hgB)
    have hne : a≠b := fun hab=> hNo a ha (hab.symm ▸ hb)
    have hC : (a,b)∈C := quad_cross_mem.mpr ⟨ha,hb⟩
    have hMeet : (a,b)∈Meet := (mem_meetingOrderedQuads_iff hH).mpr
      ⟨hne,(quad_in_line_iff.mp ha).1,(quad_in_line_iff.mp hb).1,g,hgH,hag,hbg⟩
    exact ⟨(a,b),List.mem_filter.mpr ⟨hC,decide_eq_true hMeet⟩,hag,hbg⟩
  let pick : List Nat → Nat×Nat := fun g =>
    if h:g∈I then Classical.choose (hOwners g h) else (0,0)
  have hPick : ∀ g∈I, pick g∈M ∧ (pick g).1∈g ∧ (pick g).2∈g := by
    intro g hg
    simpa only [pick,dite_eq_left hg] using Classical.choose_spec (hOwners g hg)
  have hPickN : (I.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hI)
    intro g k hg hk hne hEq
    obtain ⟨_,_,hgH,_,_⟩ := pencil_support_owner hH (List.mem_filter.mp hg).1
    obtain ⟨_,_,hkH,_,_⟩ := pencil_support_owner hH (List.mem_filter.mp hk).1
    have h1 : (pick g).1∈k := by rw [hEq]; exact (hPick k hk).2.1
    have h2 : (pick g).2∈k := by rw [hEq]; exact (hPick k hk).2.2
    have hEq' := at_most_one_common hH hgH hkH hne (hPick g hg).2.1 (hPick g hg).2.2 h1 h2
    have hM := (List.mem_filter.mp (hPick g hg).1).2
    have hMem : ((pick g).1,(pick g).2)∈meetingOrderedQuads H := decide_eq_true_eq.mp hM
    exact ((mem_meetingOrderedQuads_iff hH).mp hMem).1 hEq'
  have hSub : I.map pick ⊆ M := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
    exact (hPick g hg).1
  have hL₁ := hPickN.length_le_of_subset hSub
  rw [List.length_map] at hL₁
  have hGoodN : Good.Nodup := List.filter_sublist.nodup
    (List.filter_sublist.nodup (orderedUnequal_nodup (List.filter_sublist.nodup hH.1)))
  have hSD : Good ⊆ D := by
    intro p hp
    obtain ⟨x,y⟩ := p
    obtain ⟨hpD,hxy⟩ := List.mem_filter.mp hp
    have hNot := (List.mem_filter.mp hpD).2
    obtain ⟨hx,hy,_,_⟩ := (mem_disjointOrderedQuads hH).mp hpD
    obtain ⟨hxe,hyf⟩ := decide_eq_true_eq.mp hxy
    exact List.mem_filter.mpr ⟨quad_cross_mem.mpr
      ⟨quad_in_line_iff.mpr ⟨hx,hxe⟩,quad_in_line_iff.mpr ⟨hy,hyf⟩⟩,hNot⟩
  have hL₂ := hGoodN.length_le_of_subset hSD
  have hPart := List.countP_eq_countP_filter_add C (fun _=>true) (fun p=>decide (p∈Meet))
  change C.countP (fun _=>true)=M.countP (fun _=>true)+D.countP (fun _=>true) at hPart
  rw [countP_of_all_false,countP_of_all_false,countP_of_all_false] at hPart
  have hC := quad_cross_length H e f
  change C.length = qdegree H e*qdegree H f at hC
  rw [List.countP_eq_length_filter]
  change Good.length+I.length≤qdegree H e*qdegree H f
  omega

private theorem delta5_cross_arithmetic (a b c w : Nat)
    (ha : 2≤a ∧ a≤4) (hb : 2≤b ∧ b≤4)
    (hUnion : 3*a+3*b≤19+c) (hCap : w+c≤a*b) : w≤11 := by
  have hA : a=2∨a=3∨a=4 := by omega
  have hB : b=2∨b=3∨b=4 := by omega
  rcases hA with rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl <;> omega

theorem shortened_direction_le_eleven {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5)
    {e f : List Nat} (he : e∈(H.delete x).edges) (hf : f∈(H.delete x).edges) (hne : e≠f)
    {z : Nat} (hz2 : (H.delete x).degree z=2) (hze : z∈e) (hzf : z∈f) :
    (disjointOrderedQuads (H.delete x)).countP (crossDirection (H.delete x) e f)≤11 := by
  let K := H.delete x
  have hK := delete_valid hH x
  have hmK : K.m=21 := (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).2.1
  have hNo := no_common_quad_of_degree_two hK he hf hne hz2 hze hzf
  have hCap := cross_direction_capacity hK he hNo
  have hUnion := common_pencil_lower hK he hf hne hNo
  change 3*qdegree K e+3*qdegree K f≤K.m-2+(commonPencilSupport K e f).length at hUnion
  rw [hmK] at hUnion
  exact delta5_cross_arithmetic _ _ _ _
    (cell26_5_63_shortened_line_quad_count_bounds hH hA hm hd hn hx hxD he)
    (cell26_5_63_shortened_line_quad_count_bounds hH hA hm hd hn hx hxD hf) hUnion hCap

#print axioms cross_direction_capacity
#print axioms shortened_direction_le_eleven


def pairPoints (H : Hypergraph) : List Nat :=
  H.vertices.filter (fun z=>decide (H.degree z=2))

def crossesPairPoint (H : Hypergraph) (p : Nat×Nat) (z : Nat) : Bool :=
  (H.star z).any (fun e=>decide (p.1∈e)) && (H.star z).any (fun e=>decide (p.2∈e))

private theorem star_of_degree_two {H : Hypergraph} (hH : H.Valid) {z : Nat}
    (hz : H.degree z=2) :
    ∃ (e f : List Nat), H.star z=[e,f] ∧ e∈H.edges ∧ f∈H.edges ∧ e≠f ∧ z∈e ∧ z∈f := by
  have hLen : (H.star z).length=2 := List.countP_eq_length_filter.symm.trans hz
  have hND : (H.star z).Nodup := List.filter_sublist.nodup hH.2.1
  cases h : H.star z with
  | nil => simp [h] at hLen
  | cons e es =>
    cases h' : es with
    | nil => simp [h,h'] at hLen
    | cons f fs =>
      have h0 : fs=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [h,h',List.length_cons] at hLen
        omega
      subst fs
      have hEf : H.star z=[e,f] := h.trans (by simp [h'])
      have he : e∈H.star z := by simp [hEf]
      have hf : f∈H.star z := by simp [hEf]
      have ⟨heH,hze⟩ := List.mem_filter.mp he
      have ⟨hfH,hzf⟩ := List.mem_filter.mp hf
      have hne : e≠f := by simpa [hEf] using hND
      exact ⟨e,f,rfl,heH,hfH,hne,decide_eq_true_eq.mp hze,decide_eq_true_eq.mp hzf⟩

private theorem crossed_equiv_of_two {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} {z : Nat} {p : Nat×Nat}
    (he : e∈H.edges) (hf : f∈H.edges) (hz : H.star z=[e,f])
    (hp : p∈disjointOrderedQuads H) :
    crossesPairPoint H p z = (crossDirection H e f p || crossDirection H f e p) := by
  obtain ⟨a,b⟩ := p
  have hD := (mem_disjointOrderedQuads hH).mp hp
  apply Bool.eq_iff_iff.mpr
  simp only [crossesPairPoint,hz,List.any_cons,List.any_nil,Bool.or_false,
    Bool.and_eq_true,Bool.or_eq_true,crossDirection,decide_eq_true_eq]
  constructor
  · rintro ⟨ha|ha,hb|hb⟩
    · exact False.elim (hD.2.2.2 e he ha hb)
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact False.elim (hD.2.2.2 f hf ha hb)
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨Or.inl ha,Or.inr hb⟩
    · exact ⟨Or.inr ha,Or.inl hb⟩

private theorem opposite_cross_directions_disjoint {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) {p : Nat×Nat}
    (hp : p∈disjointOrderedQuads H) (h₁ : crossDirection H e f p=true) :
    crossDirection H f e p=false := by
  have hD := (mem_disjointOrderedQuads hH (x:=p.1) (y:=p.2)).mp hp
  have h₁' : p.1∈e ∧ p.2∈f := decide_eq_true_eq.mp h₁
  apply Bool.eq_false_iff.mpr
  intro h₂
  exact hD.2.2.2 e he h₁'.1 (decide_eq_true_eq.mp h₂).2

theorem shortened_one_pair_crosses_at_most_twenty_two {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5)
    {z : Nat} (hz : z∈pairPoints (H.delete x)) :
    (disjointOrderedQuads (H.delete x)).countP (fun p=>crossesPairPoint (H.delete x) p z)≤22 := by
  let K := H.delete x
  have hK := delete_valid hH x
  have hz2 : K.degree z=2 := decide_eq_true_eq.mp (List.mem_filter.mp hz).2
  obtain ⟨e,f,hzF,he,hf,hne,hze,hzf⟩ := star_of_degree_two hK hz2
  have hUF := shortened_direction_le_eleven hH hA hm hd hn hx hxD he hf hne hz2 hze hzf
  have hUB := shortened_direction_le_eleven hH hA hm hd hn hx hxD hf he (Ne.symm hne)
    hz2 hzf hze
  let L := disjointOrderedQuads K
  have hEq : L.countP (fun p=>crossesPairPoint K p z) =
      L.countP (fun p=>crossDirection K e f p || crossDirection K f e p) := by
    apply List.countP_congr
    intro p hp
    rw [crossed_equiv_of_two hK he hf hzF hp]
  rw [countP_disjoint_or L (crossDirection K e f) (crossDirection K f e)
    (fun p hp hP=>opposite_cross_directions_disjoint hK he hp hP)] at hEq
  change L.countP (fun p=>crossesPairPoint K p z)≤22
  change L.countP (crossDirection K e f)≤11 at hUF
  change L.countP (crossDirection K f e)≤11 at hUB
  omega

theorem delta5_choose_two_quads_with_at_most_two_crossing_pairs {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63)
    {x : Nat} (hx : x∈H.vertices) (hxD : H.degree x=5) :
    let K := H.delete x
    ∃ a b, a∈quadPoints K ∧ b∈quadPoints K ∧ a≠b ∧ StarsDisjoint K a b ∧
      (pairPoints K).countP (crossesPairPoint K (a,b))≤2 := by
  classical
  let K := H.delete x
  let L := disjointOrderedQuads K
  let U := pairPoints K
  have hN : 114≤L.length :=
    cell26_5_63_shortened_disjoint_ordered_count hH hA hm hd hn hx hxD
  have hU : U.length=15 := by
    change ((H.delete x).vertices.filter (fun z=>decide ((H.delete x).degree z=2))).length=15
    rw [← List.countP_eq_length_filter]
    exact (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).2.2.2.1
  have hl := sum_map_le U (fun z=>L.countP (fun p=>crossesPairPoint K p z))
    (fun _=>22) (fun _ hz=>shortened_one_pair_crosses_at_most_twenty_two hH hA hm hd hn hx hxD hz)
  rw [sum_map_const,hU,transpose U L (fun z p=>crossesPairPoint K p z)] at hl
  change (L.map (fun p=>U.countP (crossesPairPoint K p))).sum≤22*15 at hl
  have hex : ∃ p∈L, U.countP (crossesPairPoint K p)≤2 := by
    by_cases h : ∃ p∈L, U.countP (crossesPairPoint K p)≤2
    · exact h
    · exfalso
      have hh := sum_map_le L (fun _=>3) (fun p=>U.countP (crossesPairPoint K p)) (by
        intro p hp
        by_cases hB : 3≤U.countP (crossesPairPoint K p)
        · exact hB
        · exact False.elim (h ⟨p,hp,by omega⟩))
      rw [sum_map_const] at hh
      omega
  obtain ⟨⟨a,b⟩,hM,hL⟩ := hex
  obtain ⟨ha,hb,hne,hD⟩ := (mem_disjointOrderedQuads (delete_valid hH x)).mp hM
  exact ⟨a,b,ha,hb,hne,hD,hL⟩

#print axioms shortened_one_pair_crosses_at_most_twenty_two
#print axioms delta5_choose_two_quads_with_at_most_two_crossing_pairs


theorem star_preserved_by_disjoint_delete {H : Hypergraph} {a b : Nat}
    (hD : StarsDisjoint H a b) : (H.delete a).star b=H.star b := by
  unfold Hypergraph.star Hypergraph.delete
  simp only [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hB : b∈e
  · have hA : a∉e := fun ha=>hD e he ha hB
    simp [hB,hA]
  · simp [hB]

private theorem mixedPoint_has_common {H : Hypergraph} {x y : Nat} :
    H.mixedPoint x y=true ↔ ∃ e∈H.edges, x∈e ∧ y∈e := by
  unfold Hypergraph.mixedPoint
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,he,hy⟩
    obtain ⟨hf,hx⟩ := List.mem_filter.mp he
    exact ⟨e,hf,decide_eq_true_eq.mp hx,decide_eq_true_eq.mp hy⟩
  · rintro ⟨e,he,hx,hy⟩
    exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hx⟩,decide_eq_true hy⟩

private theorem mixed_symm (H : Hypergraph) (x y : Nat) :
    H.mixedPoint x y=H.mixedPoint y x := by
  apply Bool.eq_iff_iff.mpr
  rw [mixedPoint_has_common,mixedPoint_has_common]
  constructor <;> rintro ⟨e,he,ha,hb⟩ <;> exact ⟨e,he,hb,ha⟩

private theorem dual_pair_cross_mixed (H : Hypergraph) (a b y : Nat) :
    crossesPairPoint H (a,b) y = (H.mixedPoint a y && H.mixedPoint b y) := by
  change (H.mixedPoint y a && H.mixedPoint y b)=_
  rw [mixed_symm H y a,mixed_symm H y b]

private theorem mix_preserved_by_disjoint_delete {H : Hypergraph} {a b : Nat}
    (hD : StarsDisjoint H a b) (y : Nat) :
    (H.delete a).mixedPoint b y = H.mixedPoint b y := by
  unfold Hypergraph.mixedPoint
  rw [star_preserved_by_disjoint_delete hD]

private theorem twice_deleted_degree_eq {H : Hypergraph} (hH : H.Valid)
    {a b y : Nat} (_ha : a∈H.vertices) (_hb : b∈H.vertices) (_hne : a≠b)
    (hD : StarsDisjoint H a b) (hy : y∈((H.delete a).delete b).vertices) :
    H.degree y = (if H.mixedPoint a y then 1 else 0)+
      (if H.mixedPoint b y then 1 else 0)+((H.delete a).delete b).degree y := by
  have hV := delete_valid hH a
  have ⟨hyB,hyV⟩ := hV.1.mem_erase_iff.mp hy
  have hyA := (hH.1.mem_erase_iff.mp hyV).1
  have h1 := degree_split_at_delete H a y
  have h2 := degree_split_at_delete (H.delete a) b y
  rw [star_incidence_once hH (Ne.symm hyA)] at h1
  rw [star_incidence_once hV (Ne.symm hyB),mix_preserved_by_disjoint_delete hD] at h2
  omega

def activeOrder (H : Hypergraph) : Nat :=
  H.vertices.countP (fun x=>decide (0<H.degree x))

private theorem active_order_add_zero (H : Hypergraph) :
    activeOrder H + H.vertices.countP (fun x=>decide (H.degree x=0)) = H.n := by
  have h := List.countP_eq_countP_filter_add H.vertices (fun _=>true) (fun x=>decide (0<H.degree x))
  have hTrue (L : List Nat) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue,← List.countP_eq_length_filter,← List.countP_eq_length_filter] at h
  have hP : H.vertices.countP (fun x=>!decide (0<H.degree x)) =
      H.vertices.countP (fun x=>decide (H.degree x=0)) := by
    apply List.countP_congr
    intro x _
    by_cases hd : H.degree x=0
    · simp [hd]
    · have hp : 0<H.degree x := by omega
      simp [hp,hd]
  rw [hP] at h
  exact h.symm

private theorem relevant_residual_moment {H : Hypergraph} (hH : H.Valid)
    (hMax : ∀ x∈H.vertices, H.degree x≤4) :
    pairs H.m+activeOrder H =
      9*H.m+degreeCountOn H H.vertices 3+3*degreeCountOn H H.vertices 4 := by
  have hPoint : ∀ x∈H.vertices,
      pairs (H.degree x)+(if decide (0<H.degree x) then 1 else 0) =
      H.degree x+(if decide (H.degree x=3) then 1 else 0)+
        (if decide (H.degree x=4) then 3 else 0) := by
    intro x hx
    have h := hMax x hx
    have hCases : H.degree x=0 ∨ H.degree x=1 ∨ H.degree x=2 ∨ H.degree x=3 ∨ H.degree x=4 := by
      omega
    rcases hCases with e|e|e|e|e <;> rw [e] <;> decide
  have h := congrArg List.sum (List.map_congr_left (l:=H.vertices) hPoint)
  rw [sum_map_add,sum_map_add,sum_map_add,global_pair_moment hH,global_degree_sum hH,
    indicator_sum,indicator_sum,mul_indicator_sum] at h
  exact h

theorem delta5_reduced_13_label_profile {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (hT : H.Tau 9) (hm : H.m=26)
    (hd : H.maxDegree=5) (hn : H.n=63) :
    ∃ (K : Hypergraph) (u : Nat), K.Valid ∧ K.Tau u ∧ K.m=13 ∧ 6≤u ∧
      (∀ x∈K.vertices, K.degree x≤4) ∧
      19≤degreeCountOn K K.vertices 3+3*degreeCountOn K K.vertices 4 := by
  obtain ⟨x,hx,hxD,_⟩ := cell26_5_63_unique_five_point hH hA hm hd hn
  let F := H.delete x
  have hF : F.Valid := delete_valid hH x
  obtain ⟨a,b,haQ,hbQ,hne,hD,hCross⟩ :=
    delta5_choose_two_quads_with_at_most_two_crossing_pairs hH hA hm hd hn hx hxD
  have ⟨ha,haD⟩ := quad_mem.mp haQ
  have ⟨hb,hbD⟩ := quad_mem.mp hbQ
  let G := F.delete a
  let K := G.delete b
  have hG : G.Valid := delete_valid hF a
  have hK : K.Valid := delete_valid hG b
  have hbG : b∈G.vertices := hF.1.mem_erase_iff.mpr ⟨Ne.symm hne,hb⟩
  have hbDG : G.degree b=4 := (disjoint_stars_keep_degree hD).trans hbD
  have hnF : F.n=62 := (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).1
  have hmF : F.m=21 := (cell26_5_63_shortened_exact_degree_counts hH hA hm hd hn hx hxD).2.1
  have ⟨hnG,hmG⟩ := delete_sizes F a ha
  have ⟨hnK,hmK⟩ := delete_sizes G b hbG
  change G.n=F.n-1 at hnG
  change K.n=G.n-1 at hnK
  change G.m+F.degree a=F.m at hmG
  change K.m+G.degree b=G.m at hmK
  rw [show F.degree a=4 from haD] at hmG
  rw [hbDG] at hmK
  have hNL : K.n=60 := by omega
  have hML : K.m=13 := by omega
  obtain ⟨r,hr⟩ := exists_tau hF
  obtain ⟨v,hv⟩ := exists_tau hG
  obtain ⟨u,hu⟩ := exists_tau hK
  have hl1 := tau_lift_minus_one hH hT hr hx
  have hl2 := tau_lift_minus_one hF hr hv ha
  have hl3 := tau_lift_minus_one hG hv hu hbG
  have hFdeg : ∀ y∈F.vertices, 2≤F.degree y ∧ F.degree y≤4 := by
    intro y hy
    obtain ⟨hh,hs⟩ := cell26_5_63_shortening_pointwise hH hA hm hd hn hxD hy
    change H.degree y=(if H.mixedPoint x y then 1 else 0)+F.degree y at hs
    split at hs <;> omega
  have hKdeg : ∀ y∈K.vertices, K.degree y≤4 := by
    intro y hy
    have hyF := (hF.1.mem_erase_iff.mp (hG.1.mem_erase_iff.mp hy).2).2
    have hc := hFdeg y hyF
    have hp := twice_deleted_degree_eq hF ha hb hne hD hy
    change F.degree y = _ + K.degree y at hp
    omega
  let p := (pairPoints F).countP (crossesPairPoint F (a,b))
  have hp : p≤2 := hCross
  let pred := fun y => crossesPairPoint F (a,b) y && decide (F.degree y=2)
  have hEraseA : pred a=false := by
    change (crossesPairPoint F (a,b) a && decide (F.degree a=2)) = false
    rw [haD]
    simp
  have hEraseB : pred b=false := by
    change (crossesPairPoint F (a,b) b && decide (F.degree b=2)) = false
    rw [hbD]
    simp
  have hZero : K.vertices.countP (fun y=>decide (K.degree y=0))=p := by
    have hEq : K.vertices.countP (fun y=>decide (K.degree y=0))=K.vertices.countP pred := by
      apply List.countP_congr
      intro y hy
      have hyF := (hF.1.mem_erase_iff.mp (hG.1.mem_erase_iff.mp hy).2).2
      have hc := hFdeg y hyF
      have hp := twice_deleted_degree_eq hF ha hb hne hD hy
      change F.degree y = _ + K.degree y at hp
      simp only [pred,dual_pair_cross_mixed,Bool.and_eq_true,decide_eq_true_eq]
      cases ha' : F.mixedPoint a y <;> cases hb' : F.mixedPoint b y <;>
        simp [ha',hb'] at hp ⊢ <;> omega
    rw [hEq]
    have hCmp : K.vertices.countP pred=F.vertices.countP pred := by
      change ((F.vertices.erase a).erase b).countP pred=F.vertices.countP pred
      have hbEr : b∈F.vertices.erase a := hF.1.mem_erase_iff.mpr ⟨Ne.symm hne,hb⟩
      rw [countP_erase_irrelevant pred hbEr hEraseB,
        countP_erase_irrelevant pred ha hEraseA]
    rw [hCmp]
    change F.vertices.countP pred = (F.vertices.filter (fun z=>decide (F.degree z=2))).countP
      (crossesPairPoint F (a,b))
    rw [List.countP_filter]
  have hActiveCount := active_order_add_zero K
  rw [hZero,hNL] at hActiveCount
  have hMoment := relevant_residual_moment hK hKdeg
  rw [hML,show pairs 13=78 by decide] at hMoment
  exact ⟨K,u,hK,hu,hML,by omega,hKdeg,by omega⟩

#print axioms star_preserved_by_disjoint_delete
#print axioms twice_deleted_degree_eq
#print axioms relevant_residual_moment
#print axioms delta5_reduced_13_label_profile


private def selectedIn (S e : List Nat) : List Nat :=
  S.filter (fun x=>decide (x∈e))

private theorem selectedIn_len_eq (S e : List Nat) :
    (selectedIn S e).length=S.countP (fun x=>decide (x∈e)) :=
  List.countP_eq_length_filter.symm

private def selectedMeetingPairs (H : Hypergraph) (S : List Nat) : List (Nat×Nat) :=
  H.edges.flatMap (fun e=>orderedUnequal (selectedIn S e))

private theorem selectedMeetingPairs_nodup {H : Hypergraph} (hH : H.Valid)
    {S : List Nat} (hS : S.Nodup) : (selectedMeetingPairs H S).Nodup := by
  unfold selectedMeetingPairs
  have hon (e : List Nat) : (selectedIn S e).Nodup := List.filter_sublist.nodup hS
  apply flatMap_nodup_of_disjoint H.edges _ hH.2.1 (fun e _=>orderedUnequal_nodup (hon e))
  intro e he f hf hne p hpE hpF
  obtain ⟨a,b⟩ := p
  obtain ⟨haE,hbE,hn⟩ := (mem_orderedUnequal (hon e)).mp hpE
  obtain ⟨haF,hbF,_⟩ := (mem_orderedUnequal (hon f)).mp hpF
  exact hn (at_most_one_common hH he hf hne
    (decide_eq_true_eq.mp (List.mem_filter.mp haE).2)
    (decide_eq_true_eq.mp (List.mem_filter.mp hbE).2)
    (decide_eq_true_eq.mp (List.mem_filter.mp haF).2)
    (decide_eq_true_eq.mp (List.mem_filter.mp hbF).2))

private theorem selectedMeetingPairs_sub {H : Hypergraph} {S : List Nat} (hS : S.Nodup) :
    selectedMeetingPairs H S ⊆ orderedUnequal S := by
  intro p hp
  obtain ⟨a,b⟩ := p
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
  obtain ⟨haE,hbE,hn⟩ :=
    (mem_orderedUnequal (List.filter_sublist.nodup hS : (selectedIn S e).Nodup)).mp he
  exact (mem_orderedUnequal hS).mpr ⟨(List.mem_filter.mp haE).1,(List.mem_filter.mp hbE).1,hn⟩

private theorem selectedMeetingPairs_length (H : Hypergraph) (S : List Nat) :
    (selectedMeetingPairs H S).length =
      2*(H.edges.map (fun e=>pairs ((selectedIn S e).length))).sum := by
  rw [selectedMeetingPairs,List.length_flatMap,← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [orderedUnequal_length,twice_pairs]

private theorem selected_hits_indicator (S e : List Nat) :
    (if S.any (fun x=>decide (x∈e)) then 1 else 0) =
      if 0<(selectedIn S e).length then 1 else 0 := by
  have hEq : S.any (fun x=>decide (x∈e))=true ↔ 0<(selectedIn S e).length := by
    rw [selectedIn_len_eq,List.any_eq_true,List.countP_pos_iff]
  simp only [hEq]

private theorem hit_length_partition (H : Hypergraph) (S : List Nat) :
    H.m = H.edges.countP (fun e=>S.any (fun x=>decide (x∈e)))+(H.uncovered S).length := by
  let Q : List Nat → Bool := fun e=>S.any (fun x=>decide (x∈e))
  have hh := List.countP_eq_countP_filter_add H.edges (fun _=>true) Q
  have hTrue (L : List (List Nat)) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue,← List.countP_eq_length_filter] at hh
  exact hh

theorem three_quad_points_cover_at_least_nine_edges {H : Hypergraph}
    (hH : H.Valid) {S : List Nat} (hN : S.Nodup) (hS : S.length=3)
    (h4 : ∀ x∈S,H.degree x=4) :
    9≤H.edges.countP (fun e=>S.any (fun x=>decide (x∈e))) := by
  let G := fun e : List Nat => (selectedIn S e).length
  have hF := transpose H.edges S (fun e x=>decide (x∈e))
  have hLeft : ∀ e∈H.edges, S.countP (fun x=>decide (x∈e))=G e :=
    fun e _=> (selectedIn_len_eq S e).symm
  have hRight : ∀ x∈S, H.edges.countP (fun e=>decide (x∈e))=4 := h4
  rw [List.map_congr_left hLeft,List.map_congr_left hRight,sum_map_const,hS] at hF
  have hM := (selectedMeetingPairs_nodup hH hN).length_le_of_subset
    (selectedMeetingPairs_sub (H := H) hN)
  rw [selectedMeetingPairs_length,orderedUnequal_length,hS] at hM
  change 2*(H.edges.map (fun e=>pairs (G e))).sum≤3*(3-1) at hM
  have hVal : ∀ d : Nat, d≤3 → d≤pairs d+(if 0<d then 1 else 0) := by
    intro d h
    have hh : d=0∨d=1∨d=2∨d=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide
  have hU := sum_map_le H.edges G (fun e=>pairs (G e)+
      if S.any (fun x=>decide (x∈e)) then 1 else 0) (by
    intro e _
    rw [selected_hits_indicator]
    have hu : G e≤3 := by
      change (S.filter (fun x=>decide (x∈e))).length≤3
      rw [← hS]
      exact List.length_filter_le _ _
    exact hVal _ hu)
  rw [sum_map_add,indicator_sum,hF] at hU
  omega

theorem tau_le_five_if_three_quads {H : Hypergraph} {t : Nat} (hH : H.Valid)
    (hT : H.Tau t) (hm : H.m=13) (hQ : 3≤(quadPoints H).length) : t≤5 := by
  let S := (quadPoints H).take 3
  have hS : S.length = 3 := by
    rw [List.length_take]
    omega
  have hN : S.Nodup := (List.take_sublist 3 _).nodup (List.filter_sublist.nodup hH.1)
  have hSub : S ⊆ quadPoints H := List.take_subset 3 _
  have h4 : ∀ x∈S, H.degree x=4 := fun x hx=> (quad_mem.mp (hSub hx)).2
  have hV : S ⊆ H.vertices := fun x hx=> (quad_mem.mp (hSub hx)).1
  have hHit := three_quad_points_cover_at_least_nine_edges hH hN hS h4
  have hP := hit_length_partition H S
  have hB := tau_le_selected_plus_uncovered_pairs hH hT S hV
  omega

theorem tau_le_five_if_two_disjoint_total_seven {H : Hypergraph} {t x y : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13) (hx : x∈H.vertices)
    (hy : y∈H.vertices) (hne : x≠y) (hD : StarsDisjoint H x y)
    (hSeven : 7≤H.degree x+H.degree y) : t≤5 := by
  let K := H.delete x
  let L := K.delete y
  have hK : K.Valid := delete_valid hH x
  have hL : L.Valid := delete_valid hK y
  have hyK : y∈K.vertices := hH.1.mem_erase_iff.mpr ⟨Ne.symm hne,hy⟩
  obtain ⟨u,hu⟩ := exists_tau hK
  obtain ⟨v,hv⟩ := exists_tau hL
  have hT₁ := tau_lift_minus_one hH hT hu hx
  have hT₂ := tau_lift_minus_one hK hu hv hyK
  have h₁ := (delete_sizes H x hx).2
  have h₂ := (delete_sizes K y hyK).2
  change K.m+H.degree x=H.m at h₁
  change L.m+K.degree y=K.m at h₂
  have hDY : K.degree y=H.degree y := disjoint_stars_keep_degree hD
  have hV := tau_le_pairing hL hv
  omega

#print axioms three_quad_points_cover_at_least_nine_edges
#print axioms tau_le_five_if_three_quads
#print axioms tau_le_five_if_two_disjoint_total_seven


private theorem common_edge_unique {H : Hypergraph} (hH : H.Valid) {a b : Nat}
    (hne : a≠b) {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges)
    (hae : a∈e) (hbe : b∈e) (haf : a∈f) (hbf : b∈f) : f=e := by
  by_cases h : f=e
  · exact h
  · exact False.elim (hne (at_most_one_common hH he hf (Ne.symm h) hae hbe haf hbf))

private theorem not_disjoint_has_common_edge {H : Hypergraph} {a b : Nat}
    (h : ¬StarsDisjoint H a b) : ∃ e∈H.edges, a∈e ∧ b∈e := by
  classical
  by_cases hh : ∃ e∈H.edges, a∈e ∧ b∈e
  · exact hh
  · exact False.elim (h (fun e he ha hb=>hh ⟨e,he,ha,hb⟩))

private theorem star_wing_info {H : Hypergraph} (hH : H.Valid) {x : Nat}
    {e f : List Nat} (hf : f∈(H.star x).erase e) :
    f∈H.edges ∧ f≠e ∧ x∈f := by
  have hN : (H.star x).Nodup := List.filter_sublist.nodup hH.2.1
  obtain ⟨hn,hfS⟩ := hN.mem_erase_iff.mp hf
  obtain ⟨hfH,hxf⟩ := List.mem_filter.mp hfS
  exact ⟨hfH,hn,decide_eq_true_eq.mp hxf⟩

private theorem uncovered_two_quads_le_six {H : Hypergraph} (hH : H.Valid)
    (hm : H.m=13) {a b : Nat} (hne : a≠b) (haD : H.degree a=4) (hbD : H.degree b=4)
    {e₀ : List Nat} (he : e₀∈H.edges) (hae : a∈e₀) (hbe : b∈e₀) :
    (H.uncovered [a,b]).length≤6 := by
  let A := (H.star a).erase e₀
  let B := (H.star b).erase e₀
  let U := H.uncovered [a,b]
  let W := e₀ :: (A++B)
  have hAN : A.Nodup := (List.filter_sublist.nodup hH.2.1 :
    (H.star a).Nodup).erase e₀
  have hBN : B.Nodup := (List.filter_sublist.nodup hH.2.1 :
    (H.star b).Nodup).erase e₀
  have hW : W.Nodup := by
    rw [show W=e₀::(A++B) from rfl,List.nodup_cons,List.nodup_append]
    refine ⟨?_,hAN,hBN,?_⟩
    · intro h
      rcases List.mem_append.mp h with h|h
      · exact (star_wing_info hH h).2.1 rfl
      · exact (star_wing_info hH h).2.1 rfl
    · intro f hf g hg hEq
      subst g
      obtain ⟨hfH,hfN,haf⟩ := star_wing_info hH hf
      obtain ⟨_,_,hbf⟩ := star_wing_info hH hg
      exact hfN (common_edge_unique hH hne he hfH hae hbe haf hbf)
  have hUN : U.Nodup := List.filter_sublist.nodup hH.2.1
  have hUi : ∀ f∈U, f∈H.edges ∧ a∉f ∧ b∉f := by
    intro f hf
    obtain ⟨hfH,hfU⟩ := List.mem_filter.mp hf
    refine ⟨hfH,?_,?_⟩
    · intro ha
      have hyes : ([a,b] : List Nat).any (fun x=>decide (x∈f))=true :=
        List.any_eq_true.mpr ⟨a,by simp,decide_eq_true ha⟩
      change (!([a,b] : List Nat).any (fun x=>decide (x∈f)))=true at hfU
      rw [hyes] at hfU
      contradiction
    · intro hb
      have hyes : ([a,b] : List Nat).any (fun x=>decide (x∈f))=true :=
        List.any_eq_true.mpr ⟨b,by simp,decide_eq_true hb⟩
      change (!([a,b] : List Nat).any (fun x=>decide (x∈f)))=true at hfU
      rw [hyes] at hfU
      contradiction
  have hWi : ∀ f∈W, f∈H.edges ∧ (a∈f ∨ b∈f) := by
    intro f hf
    change f∈e₀::(A++B) at hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨he,Or.inl hae⟩
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨hfH,_,haf⟩ := star_wing_info hH hf
      exact ⟨hfH,Or.inl haf⟩
    · obtain ⟨hfH,_,hbf⟩ := star_wing_info hH hf
      exact ⟨hfH,Or.inr hbf⟩
  have hTot : (W++U).Nodup := by
    rw [List.nodup_append]
    refine ⟨hW,hUN,?_⟩
    intro f hf g hg hEq
    subst g
    rcases (hWi f hf).2 with h|h
    · exact (hUi f hg).2.1 h
    · exact (hUi f hg).2.2 h
  have hSubset : W++U ⊆ H.edges := by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact (hWi f hf).1
    · exact (hUi f hf).1
  have hAL : A.length=3 := by
    have heA : e₀∈H.star a := List.mem_filter.mpr ⟨he,decide_eq_true hae⟩
    change ((H.star a).erase e₀).length=3
    rw [List.length_erase_of_mem heA]
    rw [show (H.star a).length=4 from List.countP_eq_length_filter.symm.trans haD]
  have hBL : B.length=3 := by
    have heB : e₀∈H.star b := List.mem_filter.mpr ⟨he,decide_eq_true hbe⟩
    change ((H.star b).erase e₀).length=3
    rw [List.length_erase_of_mem heB]
    rw [show (H.star b).length=4 from List.countP_eq_length_filter.symm.trans hbD]
  have hB := hTot.length_le_of_subset hSubset
  rw [List.length_append] at hB
  change (e₀::(A++B)).length+U.length ≤ H.m at hB
  simp only [List.length_cons,List.length_append,hAL,hBL,hm] at hB
  exact (show U.length≤6 by omega)

private theorem at_most_three_triples_at_common_quad_line {H : Hypergraph}
    (hH : H.Valid) (hm : H.m=13) {a b : Nat} (hne : a≠b)
    (haD : H.degree a=4) (hbD : H.degree b=4)
    {e₀ : List Nat} (he : e₀∈H.edges) (hae : a∈e₀) (hbe : b∈e₀) :
    (e₀.filter (fun x=>decide (H.degree x=3))).length≤3 := by
  let S := e₀.filter (fun x=>decide (H.degree x=3))
  let f := fun x=>(H.star x).erase e₀
  let L := S.flatMap f
  let U := H.uncovered [a,b]
  have hS : S.Nodup := List.filter_sublist.nodup (hH.2.2.1 e₀ he).1
  have hL : L.Nodup := by
    apply flatMap_nodup_of_disjoint S f hS
    · intro x _
      exact (List.filter_sublist.nodup hH.2.1 : (H.star x).Nodup).erase e₀
    · intro x hx y hy hne f' hf hg
      obtain ⟨hfH,hfne,hxf⟩ := star_wing_info hH hf
      obtain ⟨_,_,hyf⟩ := star_wing_info hH hg
      exact hne (at_most_one_common hH he hfH (Ne.symm hfne)
        (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 hxf hyf)
  have hSub : L ⊆ U := by
    intro e hf
    obtain ⟨x,hx,hfe⟩ := List.mem_flatMap.mp hf
    obtain ⟨hfH,hfne,hxf⟩ := star_wing_info hH hfe
    obtain ⟨hxE,hxD⟩ := List.mem_filter.mp hx
    have hx3 : H.degree x=3 := decide_eq_true_eq.mp hxD
    have hxna : x≠a := by intro hh; subst x; omega
    have hxnb : x≠b := by intro hh; subst x; omega
    have haN : a∉e := fun hae' => hxna
      (at_most_one_common hH he hfH (Ne.symm hfne) hxE hae hxf hae')
    have hbN : b∉e := fun hbe' => hxnb
      (at_most_one_common hH he hfH (Ne.symm hfne) hxE hbe hxf hbe')
    exact List.mem_filter.mpr ⟨hfH,by simp [haN,hbN]⟩
  have hLen (x : Nat) (hx : x∈S) : (f x).length=2 := by
    obtain ⟨hxE,hxD⟩ := List.mem_filter.mp hx
    have heStar : e₀∈H.star x := List.mem_filter.mpr ⟨he,decide_eq_true hxE⟩
    change ((H.star x).erase e₀).length=2
    rw [List.length_erase_of_mem heStar]
    rw [show (H.star x).length=3 from List.countP_eq_length_filter.symm.trans (decide_eq_true_eq.mp hxD)]
  have hL' := hL.length_le_of_subset hSub
  rw [show L.length=(S.map (fun x=>(f x).length)).sum from List.length_flatMap,
    List.map_congr_left hLen,sum_map_const] at hL'
  have hU := uncovered_two_quads_le_six hH hm hne haD hbD he hae hbe
  change U.length≤6 at hU
  change S.length≤3
  omega

private theorem at_most_nine_triples_off_common_quad_line {H : Hypergraph}
    (hH : H.Valid) {a b : Nat} (hne : a≠b) (haD : H.degree a=4) (hbD : H.degree b=4)
    {e₀ : List Nat} (he : e₀∈H.edges) (hae : a∈e₀) (hbe : b∈e₀)
    (hMeet : ∀ x∈H.vertices, H.degree x=3 → ¬StarsDisjoint H a x ∧ ¬StarsDisjoint H b x) :
    (H.vertices.filter (fun x=>decide (H.degree x=3 ∧ x∉e₀))).length≤9 := by
  classical
  let S := H.vertices.filter (fun x=>decide (H.degree x=3 ∧ x∉e₀))
  let A := (H.star a).erase e₀
  let B := (H.star b).erase e₀
  let L := A.flatMap (fun x=>B.map (fun y=>(x,y)))
  have hs : ∀ x∈S, x∈H.vertices ∧ H.degree x=3 ∧ x∉e₀ :=
    fun x hx=>⟨(List.mem_filter.mp hx).1,decide_eq_true_eq.mp (List.mem_filter.mp hx).2⟩
  have choosePair : ∀ x∈S, ∃ p : List Nat×List Nat, p.1∈A ∧ p.2∈B ∧ x∈p.1 ∧ x∈p.2 := by
    intro x hx
    obtain ⟨hxV,hxD,hxE⟩ := hs x hx
    obtain ⟨hf,hg⟩ := hMeet x hxV hxD
    obtain ⟨f,hfH,haf,hxf⟩ := not_disjoint_has_common_edge hf
    obtain ⟨g,hgH,hbg,hxg⟩ := not_disjoint_has_common_edge hg
    have hfe : f≠e₀ := fun h=>hxE (h ▸ hxf)
    have hge : g≠e₀ := fun h=>hxE (h ▸ hxg)
    exact ⟨(f,g),(List.mem_erase_of_ne hfe).mpr (List.mem_filter.mpr ⟨hfH,decide_eq_true haf⟩),
    (List.mem_erase_of_ne hge).mpr (List.mem_filter.mpr ⟨hgH,decide_eq_true hbg⟩),hxf,hxg⟩
  let pick : Nat→List Nat×List Nat := fun x => if h:x∈S then Classical.choose (choosePair x h) else ([],[])
  have hPick : ∀ x∈S, (pick x).1∈A ∧ (pick x).2∈B ∧ x∈(pick x).1 ∧ x∈(pick x).2 := by
    intro x hx
    simpa only [pick,dite_eq_left hx] using Classical.choose_spec (choosePair x hx)
  have hn : S.Nodup := List.filter_sublist.nodup hH.1
  have hMap : (S.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hn)
    intro x y hx hy hNe hEq
    obtain ⟨hA,hB,hxA,hxB⟩ := hPick x hx
    obtain ⟨hfH,hfN,haf⟩ := star_wing_info hH hA
    obtain ⟨hgH,hgN,hbg⟩ := star_wing_info hH hB
    have hne' : (pick x).1≠(pick x).2 := by
      intro hfg
      exact hfN (common_edge_unique hH hne he hfH hae hbe haf (hfg.symm ▸ hbg))
    have hyA : y∈(pick x).1 := by rw [hEq]; exact (hPick y hy).2.2.1
    have hyB : y∈(pick x).2 := by rw [hEq]; exact (hPick y hy).2.2.2
    exact hNe (at_most_one_common hH hfH hgH hne' hxA hyA hxB hyB)
  have hSub : S.map pick ⊆ L := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb,_,_⟩ := hPick x hx
    exact List.mem_flatMap.mpr
      ⟨(pick x).1,ha,List.mem_map.mpr ⟨(pick x).2,hb,by cases pick x; rfl⟩⟩
  have hAL : A.length=3 := by
    have heA : e₀∈H.star a := List.mem_filter.mpr ⟨he,decide_eq_true hae⟩
    change ((H.star a).erase e₀).length=3
    rw [List.length_erase_of_mem heA]
    rw [show (H.star a).length=4 from List.countP_eq_length_filter.symm.trans haD]
  have hBL : B.length=3 := by
    have heB : e₀∈H.star b := List.mem_filter.mpr ⟨he,decide_eq_true hbe⟩
    change ((H.star b).erase e₀).length=3
    rw [List.length_erase_of_mem heB]
    rw [show (H.star b).length=4 from List.countP_eq_length_filter.symm.trans hbD]
  have hL : L.length=9 := by
    change (A.flatMap (fun f=>B.map (fun g=>(f,g)))).length=9
    rw [List.length_flatMap]
    simp only [List.length_map,sum_map_const,hAL,hBL]
  have hLen := hMap.length_le_of_subset hSub
  rw [List.length_map,hL] at hLen
  exact hLen

theorem delta5_small_residual_if_two_quads {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13)
    (ha : (quadPoints H).length=2)
    (hMixed : 19≤degreeCountOn H H.vertices 3+3*(quadPoints H).length) : t≤5 := by
  classical
  by_cases hh : t≤5
  · exact hh
  · exfalso
    let Q := quadPoints H
    have ⟨a,b,haQ,hbQ,hne⟩ : ∃ a b, a∈Q ∧ b∈Q ∧ a≠b := by
      have hQ : Q.length=2 := ha
      have hN : Q.Nodup := List.filter_sublist.nodup hH.1
      cases h : Q with
      | nil => simp [h] at hQ
      | cons a xs =>
        cases h' : xs with
        | nil => simp [h,h'] at hQ
        | cons b ys =>
          have hne : a≠b := by
            intro hEq
            subst b
            simp [h,h'] at hN
          exact ⟨a,b,by simp,by simp,hne⟩
    obtain ⟨haV,haD⟩ := quad_mem.mp haQ
    obtain ⟨hbV,hbD⟩ := quad_mem.mp hbQ
    have hAB : ¬StarsDisjoint H a b := fun hD=>
      hh (tau_le_five_if_two_disjoint_total_seven hH hT hm haV hbV hne hD (by omega))
    obtain ⟨e₀,he,hae,hbe⟩ := not_disjoint_has_common_edge hAB
    have hMeet : ∀ x∈H.vertices, H.degree x=3 → ¬StarsDisjoint H a x ∧ ¬StarsDisjoint H b x := by
      intro x hx hxD
      exact ⟨fun hD=>hh (tau_le_five_if_two_disjoint_total_seven hH hT hm
        haV hx (by intro h; subst x; omega) hD (by omega)),
        fun hD=>hh (tau_le_five_if_two_disjoint_total_seven hH hT hm
          hbV hx (by intro h; subst x; omega) hD (by omega))⟩
    have h3 := at_most_three_triples_at_common_quad_line hH hm hne haD hbD he hae hbe
    have h9 := at_most_nine_triples_off_common_quad_line hH hne haD hbD he hae hbe hMeet
    have hI : H.vertices.countP (fun x=>decide (H.degree x=3) && decide (x∈e₀)) =
        (e₀.filter (fun x=>decide (H.degree x=3))).length := by
      have heq : (fun x:Nat => decide (H.degree x=3) && decide (x∈e₀)) =
          (fun x:Nat => decide (x∈e₀) && decide (H.degree x=3)) := by
        funext x
        rw [Bool.and_comm]
      rw [heq,← List.countP_filter,incidence_degree_filter_equal hH he 3,
        degreeCountOn,List.countP_eq_length_filter]
    have hO : H.vertices.countP (fun x=>decide (H.degree x=3) && !decide (x∈e₀)) =
        (H.vertices.filter (fun x=>decide (H.degree x=3 ∧ x∉e₀))).length := by
      rw [← List.countP_eq_length_filter]
      apply List.countP_congr
      intro x _
      by_cases h₁ : H.degree x=3 <;> by_cases h₂ : x∈e₀ <;> simp [h₁,h₂]
    have hCount : degreeCountOn H H.vertices 3 =
        (e₀.filter (fun x=>decide (H.degree x=3))).length+
          (H.vertices.filter (fun x=>decide (H.degree x=3 ∧ x∉e₀))).length := by
      unfold degreeCountOn
      have h0 := List.countP_eq_countP_filter_add H.vertices
        (fun x=>decide (H.degree x=3)) (fun x=>decide (x∈e₀))
      rw [List.countP_filter,List.countP_filter,hI,hO] at h0
      exact h0
    omega

theorem delta5_small_residual_if_at_least_two_quads {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13)
    (ha : 2≤(quadPoints H).length)
    (hMixed : 19≤degreeCountOn H H.vertices 3+3*(quadPoints H).length) : t≤5 := by
  by_cases hh : (quadPoints H).length=2
  · exact delta5_small_residual_if_two_quads hH hT hm hh hMixed
  · exact tau_le_five_if_three_quads hH hT hm (by omega)

#print axioms uncovered_two_quads_le_six
#print axioms at_most_three_triples_at_common_quad_line
#print axioms at_most_nine_triples_off_common_quad_line
#print axioms delta5_small_residual_if_at_least_two_quads


/-- Exact finite matcher interface (proof is in separate A0 work, not
    assumed globally). Here each of 13 possible dual labels is a Fin 13. -/
def FiniteThirteenMatcher : Prop :=
  ∀ (F : List (List (Fin 13))), F.Nodup →
    (∀ t∈F, t.length=3 ∧ t.Nodup) →
    (∀ s∈F, ∀ t∈F, s≠t → ∀ a b, a∈s → a∈t → b∈s → b∈t → a=b) →
    19≤F.length →
    ∃ s∈F, ∃ t∈F, ∃ u∈F,
      (∀ a, a∈s → a∈t → False) ∧ (∀ a, a∈s → a∈u → False) ∧
      (∀ a, a∈t → a∈u → False)

private def Hypergraph.label13 (H : Hypergraph) (e : List Nat) : Fin 13 :=
  ⟨H.edges.idxOf e % 13,Nat.mod_lt _ (by decide)⟩

private theorem label13_injective {H : Hypergraph} (hm : H.m=13)
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges)
    (h : H.label13 e=H.label13 f) : e=f := by
  have hI := congrArg Fin.val h
  have he' := List.idxOf_lt_length_iff.mpr he
  have hf' := List.idxOf_lt_length_iff.mpr hf
  change H.edges.idxOf e % 13=H.edges.idxOf f % 13 at hI
  have he13 : H.edges.idxOf e<13 := by
    change H.edges.idxOf e < H.m at he'
    omega
  have hf13 : H.edges.idxOf f<13 := by
    change H.edges.idxOf f < H.m at hf'
    omega
  rw [Nat.mod_eq_of_lt he13,Nat.mod_eq_of_lt hf13] at hI
  apply Option.some.inj
  calc
    some e = H.edges[H.edges.idxOf e]? :=
      (List.getElem?_eq_some_iff.mpr ⟨he',List.getElem_idxOf he'⟩).symm
    _ = H.edges[H.edges.idxOf f]? := congrArg (fun k=>H.edges[k]?) hI
    _ = some f := List.getElem?_eq_some_iff.mpr ⟨hf',List.getElem_idxOf hf'⟩

private def Hypergraph.encodedStar (H : Hypergraph) (x : Nat) : List (Fin 13) :=
  (H.star x).map H.label13

private theorem encodedStar_nodup {H : Hypergraph} (hH : H.Valid) (hm : H.m=13) (x : Nat) :
    (H.encodedStar x).Nodup := by
  unfold Hypergraph.encodedStar
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp
    (List.filter_sublist.nodup hH.2.1 : (H.star x).Nodup))
  intro e f he hf hn heq
  exact hn (label13_injective hm (List.mem_filter.mp he).1 (List.mem_filter.mp hf).1 heq)

private theorem encodedStars_nodup {H : Hypergraph} (hH : H.Valid) (hm : H.m=13)
    {P : List Nat} (hP : P.Nodup) (h3 : ∀ x∈P, H.degree x=3) :
    (P.map H.encodedStar).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hP)
  intro x y hx hy hne hEq
  have hLen : (H.star x).length=3 := List.countP_eq_length_filter.symm.trans (h3 x hx)
  have hN : (H.star x).Nodup := List.filter_sublist.nodup hH.2.1
  obtain ⟨e,f,he,hf,hn⟩ : ∃ e f, e∈H.star x ∧ f∈H.star x ∧ e≠f := by
    cases hs : H.star x with
    | nil => simp [hs] at hLen
    | cons e es =>
      cases hs' : es with
      | nil => simp [hs,hs'] at hLen
      | cons f fs =>
        have hn : e≠f := by
          intro heq
          subst f
          simp [hs,hs'] at hN
        exact ⟨e,f,by simp,by simp,hn⟩
  have both (g : List Nat) (hg : g∈H.star x) : y∈g := by
    have hG : H.label13 g∈H.encodedStar x := List.mem_map.mpr ⟨g,hg,rfl⟩
    rw [hEq] at hG
    obtain ⟨h,hh,hhEq⟩ := List.mem_map.mp hG
    have hgeq := label13_injective hm (List.mem_filter.mp hh).1 (List.mem_filter.mp hg).1 hhEq
    subst h
    exact decide_eq_true_eq.mp (List.mem_filter.mp hh).2
  exact hn (common_edge_unique hH hne (List.mem_filter.mp hf).1 (List.mem_filter.mp he).1
    (decide_eq_true_eq.mp (List.mem_filter.mp hf).2) (both f hf)
    (decide_eq_true_eq.mp (List.mem_filter.mp he).2) (both e he))

private theorem shared_encoded_label {H : Hypergraph} (hm : H.m=13) {x y : Nat} {a : Fin 13}
    (hxa : a∈H.encodedStar x) (hya : a∈H.encodedStar y) :
    ∃ e∈H.edges, H.label13 e=a ∧ x∈e ∧ y∈e := by
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hxa
  obtain ⟨f,hf,hfq⟩ := List.mem_map.mp hya
  obtain ⟨heH,hxe⟩ := List.mem_filter.mp he
  obtain ⟨hfH,hyf⟩ := List.mem_filter.mp hf
  have hEq := label13_injective hm heH hfH (heq.trans hfq.symm)
  subst f
  exact ⟨e,heH,heq,decide_eq_true_eq.mp hxe,decide_eq_true_eq.mp hyf⟩

theorem tau_le_five_from_fin13_matcher
    (hMatcher : FiniteThirteenMatcher) {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13)
    (hMany : 19≤degreeCountOn H H.vertices 3) : t≤5 := by
  let P := H.vertices.filter (fun x=>decide (H.degree x=3))
  let F := P.map H.encodedStar
  have hP : P.Nodup := List.filter_sublist.nodup hH.1
  have hPX : ∀ x∈P, x∈H.vertices ∧ H.degree x=3 :=
    fun _ hx=>⟨(List.mem_filter.mp hx).1,decide_eq_true_eq.mp (List.mem_filter.mp hx).2⟩
  have hF : F.Nodup := encodedStars_nodup hH hm hP (fun x hx=>(hPX x hx).2)
  have hLen : 19≤F.length := by
    change 19≤(P.map H.encodedStar).length
    rw [List.length_map]
    change 19≤(H.vertices.filter (fun x=>decide (H.degree x=3))).length
    rw [← List.countP_eq_length_filter]
    exact hMany
  have h₃ : ∀ s∈F, s.length=3 ∧ s.Nodup := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    have hS : (H.star x).length=3 := List.countP_eq_length_filter.symm.trans (hPX x hx).2
    exact ⟨by simp only [Hypergraph.encodedStar,List.length_map,hS], encodedStar_nodup hH hm x⟩
  have hLin : ∀ s∈F, ∀ t∈F, s≠t → ∀ a b, a∈s → a∈t → b∈s → b∈t → a=b := by
    intro s hs t ht hne a b hAs hAt hBs hBt
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have hxy : x≠y := fun h=>hne (congrArg H.encodedStar h)
    obtain ⟨e,he,ha,hxe,hye⟩ := shared_encoded_label hm hAs hAt
    obtain ⟨f,hf,hb,hxf,hyf⟩ := shared_encoded_label hm hBs hBt
    have hEq := common_edge_unique hH hxy he hf hxe hye hxf hyf
    subst f
    exact ha.symm.trans hb
  obtain ⟨u,hu,v,hv,w,hw,hUv,hUw,hVw⟩ := hMatcher F hF h₃ hLin hLen
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  have bridge (x y : Nat) (hs : ∀ a, a∈H.encodedStar x → a∈H.encodedStar y → False) :
      StarsDisjoint H x y := by
    intro e he hxe hye
    have hmap (z : Nat) (hz : z∈e) : H.label13 e∈H.encodedStar z :=
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hz⟩,rfl⟩
    exact hs (H.label13 e) (hmap x hxe) (hmap y hye)
  have ab := bridge a b hUv
  have ac := bridge a c hUw
  have bc := bridge b c hVw
  have neq {x y : Nat} (h : StarsDisjoint H x y) (h3 : H.degree x=3) : x≠y := by
    intro heq
    subst y
    have hp : 0<H.edges.countP (fun e=>decide (x∈e)) := by
      change 0<H.degree x
      rw [h3]
      decide
    obtain ⟨e,he,hx⟩ := List.countP_pos_iff.mp hp
    exact h e he (decide_eq_true_eq.mp hx) (decide_eq_true_eq.mp hx)
  have hN : ([a,b,c] : List Nat).Nodup := by
    simp [neq ab (hPX a ha).2,neq ac (hPX a ha).2,neq bc (hPX b hb).2]
  have hX : ∀ x∈([a,b,c] : List Nat), x∈H.vertices ∧ H.degree x=3 := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h <;> subst x
    · exact hPX a ha
    · exact hPX b hb
    · exact hPX c hc
  have hDis : ([a,b,c] : List Nat).Pairwise (StarsDisjoint H) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨ab,ac⟩,bc,by simp⟩
  obtain ⟨K,z,hK,hZ,hM,hT₁⟩ := delete_uniform_disjoint_stars 3 [a,b,c] H t hH hT hN hX hDis
  simp only [List.length_cons,List.length_nil] at hM hT₁
  have hZ₁ := tau_le_pairing hK hZ
  omega

#print axioms tau_le_five_from_fin13_matcher


/-- Pending final small case: exactly one point of degree four in a
    valid thirteen-line residual with at least sixteen degree-three
    points and maximum degree at most four. No assertion of a proof. -/
def B49OneQuadResidual : Prop :=
  ∀ (K : Hypergraph) (u : Nat), K.Valid → K.Tau u → K.m=13 →
    (∀ x∈K.vertices, K.degree x≤4) → (quadPoints K).length=1 →
    16≤degreeCountOn K K.vertices 3 → u≤5

/-- Entire original Δ=5 cell, conditional only on the two remaining
    small-range proof obligations. The geometric 13-label reduction
    and every branch a≥2 are checked. -/
theorem b49_cell_of_finite_and_rainbow (hMatcher : FiniteThirteenMatcher)
    (hRainbow : B49OneQuadResidual) (H : Hypergraph)
    (hH : H.Valid) (hA : H.Active) (hT : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63) : False := by
  obtain ⟨K,u,hK,hu,hmK,hu6,hD,hMoment⟩ :=
    delta5_reduced_13_label_profile hH hA hT hm hd hn
  have hCount : degreeCountOn K K.vertices 4=(quadPoints K).length := List.countP_eq_length_filter
  rw [hCount] at hMoment
  by_cases h2 : 2≤(quadPoints K).length
  · have := delta5_small_residual_if_at_least_two_quads hK hu hmK h2 hMoment
    omega
  by_cases h1 : (quadPoints K).length=1
  · have := hRainbow K u hK hu hmK hD h1 (by omega)
    omega
  · have := tau_le_five_from_fin13_matcher hMatcher hK hu hmK (by omega)
    omega

#print axioms b49_cell_of_finite_and_rainbow


namespace RainbowB49

variable {α : Type}

def Disjoint (a b : List α) : Prop := ∀ x∈a, x∉b

theorem Disjoint.symm {a b : List α} (h : Disjoint a b) : Disjoint b a :=
  fun x hb ha=>h x ha hb

structure Matching (α : Type) where
  blocks : List (List α)
  nodup : blocks.Nodup
  pair : ∀ e∈blocks, e.length=2 ∧ e.Nodup
  apart : ∀ e∈blocks, ∀ f∈blocks, e≠f → Disjoint e f

def Matching.support (M : Matching α) : List α := M.blocks.flatMap id

theorem Matching.support_nodup (M : Matching α) : M.support.Nodup :=
  flatMap_nodup_of_disjoint M.blocks id M.nodup (fun e he=>(M.pair e he).2)
    M.apart

theorem Matching.support_length (M : Matching α) : M.support.length=2*M.blocks.length := by
  rw [Matching.support,List.length_flatMap]
  have H : ∀ e∈M.blocks, (id e).length=2 := fun e he=>(M.pair e he).1
  rw [List.map_congr_left H,sum_map_const,Nat.mul_comm]

variable [DecidableEq α]

def hit (s f : List α) : Bool := s.any (fun x=>decide (x∈f))

theorem hit_iff {s f : List α} : hit s f=true ↔ ∃ x∈s, x∈f := by
  unfold hit
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]

theorem hit_false_iff {s f : List α} : hit s f=false ↔ Disjoint s f := by
  rw [Bool.eq_false_iff]
  constructor
  · intro h x hx hf
    exact h (hit_iff.mpr ⟨x,hx,hf⟩)
  · intro h h'
    obtain ⟨x,hx,hf⟩ := hit_iff.mp h'
    exact h x hx hf

def Matching.avoiding (M : Matching α) (s : List α) : Matching α where
  blocks := M.blocks.filter (fun f=> !(hit s f))
  nodup := List.filter_sublist.nodup M.nodup
  pair := fun _ hf=> M.pair _ (List.mem_filter.mp hf).1
  apart := fun _ he _ hf hn=> M.apart _ (List.mem_filter.mp he).1 _ (List.mem_filter.mp hf).1 hn

theorem Matching.mem_avoiding {M : Matching α} {s f : List α} :
    f∈(M.avoiding s).blocks ↔ f∈M.blocks ∧ Disjoint s f := by
  rw [Matching.avoiding,List.mem_filter,← hit_false_iff]
  cases hit s f <;> simp

def EdgeSeparate (A B : Matching α) : Prop :=
  ∀ e∈A.blocks, ∀ f∈B.blocks, ∀ x y : α, x∈e → y∈e → x∈f → y∈f → x=y

omit [DecidableEq α] in
theorem EdgeSeparate.symm {A B : Matching α} (h : EdgeSeparate A B) : EdgeSeparate B A :=
  fun f hf e he x y hxf hyf hxe hye=>h e he f hf x y hxe hye hxf hyf

def NoRainbow (A B C : Matching α) : Prop :=
  ∀ e∈A.blocks, ∀ f∈B.blocks, ∀ g∈C.blocks,
    Disjoint e f → Disjoint e g → Disjoint f g → False

omit [DecidableEq α] in
theorem NoRainbow.swap_tail {A B C : Matching α} (h : NoRainbow A B C) : NoRainbow A C B :=
  fun e he g hg f hf heg hef hgf=>h e he f hf g hg hef heg hgf.symm

omit [DecidableEq α] in
private theorem support_mem {M : Matching α} {x : α} :
    x∈M.support ↔ ∃ e∈M.blocks, x∈e := List.mem_flatMap

omit [DecidableEq α] in
private theorem member_block_unique {M : Matching α} {e f : List α}
    (he : e∈M.blocks) (hf : f∈M.blocks) {x : α} (hxe : x∈e) (hxf : x∈f) : e=f := by
  classical
  by_cases h : e=f
  · exact h
  · exact False.elim (M.apart e he f hf h x hxe hxf)

private theorem hit_count_le_size (M : Matching α) (q : List α) :
    (M.blocks.filter (fun f=>hit q f)).length≤q.length := by
  classical
  let L := M.blocks.filter (fun f=>hit q f)
  have hHit : ∀ f∈L, ∃ x∈q, x∈f := fun _ hf=>hit_iff.mp (List.mem_filter.mp hf).2
  cases hq : q with
  | nil => simp [hit]
  | cons d ds =>
    let pick (f : List α) : α :=
      if h:f∈L then Classical.choose (hHit f h) else d
    have hPr : ∀ f∈L, pick f∈q ∧ pick f∈f := by
      intro f hf
      simpa only [pick,dite_eq_left hf] using Classical.choose_spec (hHit f hf)
    have hL : L.Nodup := List.filter_sublist.nodup M.nodup
    have hN : (L.map pick).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hL)
      intro e f he hf hne heq
      have heM := (List.mem_filter.mp he).1
      have hfM := (List.mem_filter.mp hf).1
      exact hne (member_block_unique heM hfM (hPr e he).2 (heq.symm ▸ (hPr f hf).2))
    have hSub : L.map pick ⊆ q := by
      intro x hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact (hPr f hf).1
    have hLen := hN.length_le_of_subset hSub
    rw [List.length_map,hq] at hLen
    simpa only [L,hq] using hLen

private theorem force_support (M : Matching α) (q : List α) (hl : q.length≤M.blocks.length)
    (h : ∀ f∈M.blocks, hit q f=true) : q ⊆ M.support := by
  classical
  intro x hx
  by_cases hxM : x∈M.support
  · exact hxM
  · exfalso
    let L := M.blocks.flatMap (fun f=>f.filter (fun y=>decide (y∈q)))
    have hN : L.Nodup := flatMap_nodup_of_disjoint M.blocks _ M.nodup
      (fun f hf=>List.filter_sublist.nodup (M.pair f hf).2)
      (fun e he f hf hn _ ha hb=>M.apart e he f hf hn _ (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
    have hSub : L ⊆ q.erase x := by
      intro y hy
      obtain ⟨f,hf,hyF⟩ := List.mem_flatMap.mp hy
      obtain ⟨hyf,hyq⟩ := List.mem_filter.mp hyF
      have hne : y≠x := fun hh=>hxM (support_mem.mpr ⟨f,hf,hh ▸ hyf⟩)
      exact (List.mem_erase_of_ne hne).mpr (decide_eq_true_eq.mp hyq)
    have hB := hN.length_le_of_subset hSub
    rw [List.length_erase_of_mem hx] at hB
    have hW := sum_map_le M.blocks (fun _=>1) (fun f=>(f.filter (fun y=>decide (y∈q))).length) (by
      intro f hf
      obtain ⟨y,hyq,hyf⟩ := hit_iff.mp (h f hf)
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hyf,decide_eq_true hyq⟩))
    rw [sum_map_const,Nat.mul_one,← List.length_flatMap] at hW
    change M.blocks.length≤L.length at hW
    have hq : 0<q.length := List.length_pos_of_mem hx
    omega

private theorem avoiding_exists (M : Matching α) {q : List α}
    (hShort : q.length<M.blocks.length) : ∃ f∈M.blocks, Disjoint q f := by
  classical
  by_cases hYes : ∃ f∈M.blocks, Disjoint q f
  · exact hYes
  · exfalso
    have hE : ∀ f∈M.blocks, hit q f=true := by
      intro f hf
      cases h : hit q f with
      | false => exact False.elim (hYes ⟨f,hf,hit_false_iff.mp h⟩)
      | true => rfl
    have hSq : M.blocks.filter (fun f=>hit q f)=M.blocks := List.filter_eq_self.mpr hE
    have hB := hit_count_le_size M q
    rw [hSq] at hB
    omega

private theorem support_subset_of_noRainbow {A B C : Matching α} (h : NoRainbow A B C)
    (hB : B.blocks.length=4) (hC : C.blocks.length=4) :
    A.support ⊆ C.support := by
  classical
  intro x hx
  obtain ⟨e,he,hxe⟩ := support_mem.mp hx
  have hE := (A.pair e he).1
  obtain ⟨f,hf,hEF⟩ := avoiding_exists B (by omega : e.length<B.blocks.length)
  have hF := (B.pair f hf).1
  have hAll : ∀ g∈C.blocks, hit (e++f) g=true := by
    intro g hg
    cases hh : hit (e++f) g with
    | true => rfl
    | false =>
      have hD := hit_false_iff.mp hh
      have heG : Disjoint e g := fun a ha => hD a (List.mem_append.mpr (Or.inl ha))
      have hfG : Disjoint f g := fun a ha => hD a (List.mem_append.mpr (Or.inr ha))
      exact False.elim (h e he f hf g hg hEF heG hfG)
  exact force_support C (e++f) (by simp [hE,hF,hC]) hAll
    (List.mem_append.mpr (Or.inl hxe))

private theorem reverse_subset_same_length {l r : List α} (hn : l.Nodup)
    (hs : l ⊆ r) (hl : l.length=r.length) : r ⊆ l := by
  classical
  intro x hx
  by_cases hxL : x ∈ l
  · exact hxL
  · exfalso
    have hsub' : l ⊆ r.erase x := by
      intro y hy
      have hne : y≠x := fun h=>hxL (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hs hy)
    have hlen := hn.length_le_of_subset hsub'
    rw [List.length_erase_of_mem hx] at hlen
    have hpos : 0<r.length := List.length_pos_of_mem hx
    omega


omit [DecidableEq α] in
private theorem pair_endpoints {e : List α} (hL : e.length=2) (hN : e.Nodup) :
    ∃ x y, x≠y ∧ e=[x,y] := by
  cases e with
  | nil => simp at hL
  | cons x R =>
    cases R with
    | nil => simp at hL
    | cons y S =>
      have hS : S=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hL
        omega
      subst S
      exact ⟨x,y,by simpa using hN,rfl⟩

private theorem avoiding_of_edge_length_two {A B : Matching α} (hSep : EdgeSeparate A B)
    {e : List α} (he : e∈A.blocks) (hSupp : A.support ⊆ B.support)
    (hB : B.blocks.length=4) : (B.avoiding e).blocks.length=2 := by
  let H := B.blocks.filter (fun f=>hit e f)
  have hE := (A.pair e he).1
  have hUpper : H.length≤2 := by
    have h := hit_count_le_size B e
    rw [hE] at h
    exact h
  obtain ⟨x,y,hne,hxy⟩ := pair_endpoints hE (A.pair e he).2
  have hx : x∈e := by simp [hxy]
  have hy : y∈e := by simp [hxy]
  obtain ⟨f,hf,hxf⟩ := support_mem.mp (hSupp (support_mem.mpr ⟨e,he,hx⟩))
  obtain ⟨g,hg,hyg⟩ := support_mem.mp (hSupp (support_mem.mpr ⟨e,he,hy⟩))
  have hfg : f≠g := fun hfG=>hne (hSep e he f hf x y hx hy hxf (hfG.symm ▸ hyg))
  have hfH : f∈H := List.mem_filter.mpr ⟨hf,hit_iff.mpr ⟨x,hx,hxf⟩⟩
  have hgH : g∈H := List.mem_filter.mpr ⟨hg,hit_iff.mpr ⟨y,hy,hyg⟩⟩
  have hN : ([f,g] : List (List α)).Nodup := by simp [hfg]
  have hSub : ([f,g] : List (List α)) ⊆ H := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact hfH
    · exact hgH
  have hLower := hN.length_le_of_subset hSub
  have hPart := List.countP_eq_countP_filter_add B.blocks (fun _=>true) (hit e)
  have hTrue (L : List (List α)) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue] at hPart
  change B.blocks.length=H.length+(B.avoiding e).blocks.length at hPart
  simp only [List.length_cons,List.length_nil] at hLower
  omega

private theorem avoiding_support_subset {A B C : Matching α} (h : NoRainbow A B C)
    {e : List α} (he : e∈A.blocks) (hC : (C.avoiding e).blocks.length=2) :
    (B.avoiding e).support ⊆ (C.avoiding e).support := by
  intro x hx
  obtain ⟨f,hf,hxf⟩ := support_mem.mp hx
  obtain ⟨hfB,hEf⟩ := Matching.mem_avoiding.mp hf
  have hWhole : ∀ g∈(C.avoiding e).blocks, hit f g=true := by
    intro g hg
    obtain ⟨hgC,hEg⟩ := Matching.mem_avoiding.mp hg
    cases hh : hit f g with
    | false => exact False.elim (h e he f hfB g hgC hEf hEg (hit_false_iff.mp hh))
    | true => rfl
  have hLe : f.length≤(C.avoiding e).blocks.length := by
    rw [(B.pair f hfB).1,hC]
    decide
  exact force_support (C.avoiding e) f hLe hWhole hxf

private theorem choose_partner_off_avoiding {A B : Matching α} (hSep : EdgeSeparate A B)
    {e : List α} (he : e∈A.blocks) {x y : α} (hxy : x≠y) (hxe : x∈e) (hye : y∈e)
    (hx : x∈B.support) {W : List α} (hW : W ⊆ (B.avoiding e).support) :
    ∃ z, z∈B.support ∧ z≠x ∧ z≠y ∧ z∉W ∧ ∃ f∈B.blocks, x∈f ∧ z∈f := by
  obtain ⟨f,hf,hxf⟩ := support_mem.mp hx
  obtain ⟨u,v,huv,hUV⟩ := pair_endpoints (B.pair f hf).1 (B.pair f hf).2
  have hAlt : ∃ z∈f, z≠x := by
    have hXV : x=u∨x=v := by simpa [hUV] using hxf
    rcases hXV with rfl|rfl
    · exact ⟨v,by simp [hUV],Ne.symm huv⟩
    · exact ⟨u,by simp [hUV],huv⟩
  obtain ⟨z,hzf,hzx⟩ := hAlt
  have hzy : z≠y := fun heq=>hxy (hSep e he f hf x y hxe hye hxf (heq ▸ hzf))
  have hzw : z∉W := by
    intro hzW
    obtain ⟨g,hg,hzg⟩ := support_mem.mp (hW hzW)
    obtain ⟨hgB,hEg⟩ := Matching.mem_avoiding.mp hg
    have hEq := member_block_unique hf hgB hzf hzg
    subst g
    exact hEg x hxe hxf
  exact ⟨z,support_mem.mpr ⟨f,hf,hzf⟩,hzx,hzy,hzw,f,hf,hxf,hzf⟩

omit [DecidableEq α] in
private theorem pair_no_shared_partner {B C : Matching α} (hSep : EdgeSeparate B C)
    {x p q : α} (hn : p≠x)
    (hp : ∃ f∈B.blocks,x∈f ∧ p∈f)
    (hq : ∃ g∈C.blocks,x∈g ∧ q∈g) : p≠q := by
  intro heq
  subst q
  obtain ⟨f,hf,hxf,hpf⟩ := hp
  obtain ⟨g,hg,hxg,hpg⟩ := hq
  exact hn (hSep f hf g hg p x hpf hxf hpg hxg)

theorem four_size_four_matchings_rainbow_at_first (A B C D : Matching α)
    (hA : A.blocks.length=4) (hB : B.blocks.length=4)
    (hC : C.blocks.length=4) (hD : D.blocks.length=4)
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D)
    (hABC : NoRainbow A B C) (hABD : NoRainbow A B D) : False := by
  have hAC := support_subset_of_noRainbow hABC hB hC
  have hAB := support_subset_of_noRainbow hABC.swap_tail hC hB
  have hAD := support_subset_of_noRainbow hABD hB hD
  have rel (M : Matching α) (hM : M.blocks.length=4) : M.support.length=8 := by
    rw [M.support_length,hM]
  have hBA : B.support ⊆ A.support := reverse_subset_same_length A.support_nodup hAB
    ((rel A hA).trans (rel B hB).symm)
  have hCA : C.support ⊆ A.support := reverse_subset_same_length A.support_nodup hAC
    ((rel A hA).trans (rel C hC).symm)
  have hDA : D.support ⊆ A.support := reverse_subset_same_length A.support_nodup hAD
    ((rel A hA).trans (rel D hD).symm)
  obtain ⟨e,he⟩ : ∃ e,e∈A.blocks := by
    cases h : A.blocks with
    | nil => simp [h] at hA
    | cons e es => exact ⟨e,by simp⟩
  obtain ⟨x,y,hxy,hE⟩ := pair_endpoints (A.pair e he).1 (A.pair e he).2
  have hx : x∈e := by simp [hE]
  have hy : y∈e := by simp [hE]
  have hBX := avoiding_of_edge_length_two hab he hAB hB
  have hCX := avoiding_of_edge_length_two hac he hAC hC
  have hDX := avoiding_of_edge_length_two had he hAD hD
  let W := (B.avoiding e).support
  have hWC : W ⊆ (C.avoiding e).support := avoiding_support_subset hABC he hCX
  have hWD : W ⊆ (D.avoiding e).support := avoiding_support_subset hABD he hDX
  have hWB : W ⊆ (B.avoiding e).support := fun _ h=>h
  have hW : W.length=4 := by
    change (B.avoiding e).support.length=4
    rw [(B.avoiding e).support_length,hBX]
  have hWN : W.Nodup := (B.avoiding e).support_nodup
  have notW : ∀ z∈e, z∉W := by
    intro z hze hzW
    obtain ⟨f,hf,hzf⟩ := support_mem.mp hzW
    exact (Matching.mem_avoiding.mp hf).2 z hze hzf
  have hxA : x∈A.support := support_mem.mpr ⟨e,he,hx⟩
  have hyA : y∈A.support := support_mem.mpr ⟨e,he,hy⟩
  obtain ⟨b,hb,hbx,hby,hbW,hbE⟩ := choose_partner_off_avoiding hab he hxy hx hy (hAB hxA) hWB
  obtain ⟨c,hc,hcx,hcy,hcW,hcE⟩ := choose_partner_off_avoiding hac he hxy hx hy (hAC hxA) hWC
  obtain ⟨d,hd,hdx,hdy,hdW,hdE⟩ := choose_partner_off_avoiding had he hxy hx hy (hAD hxA) hWD
  have hbc' := pair_no_shared_partner hbc hbx hbE hcE
  have hbd' := pair_no_shared_partner hbd hbx hbE hdE
  have hcd' := pair_no_shared_partner hcd hcx hcE hdE
  let S := [x,y,b,c,d]
  have hSN : S.Nodup := by
    simp [S,hxy,Ne.symm hbx,Ne.symm hby,Ne.symm hcx,Ne.symm hcy,
      Ne.symm hdx,Ne.symm hdy,hbc',hbd',hcd']
  have hNo : ∀ z∈S, z∉W := by
    intro z hz
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h <;> subst z
    · exact notW x hx
    · exact notW y hy
    · exact hbW
    · exact hcW
    · exact hdW
  have hN : (S++W).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hSN,hWN,fun z hz z' hz' h=>hNo z hz (h.symm ▸ hz')⟩
  have hSub : S++W ⊆ A.support := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h|h <;> subst z
      · exact hxA
      · exact hyA
      · exact hBA hb
      · exact hCA hc
      · exact hDA hd
    · obtain ⟨f,hf,hzf⟩ := support_mem.mp hz
      exact hBA (support_mem.mpr ⟨f,(Matching.mem_avoiding.mp hf).1,hzf⟩)
  have hLen := hN.length_le_of_subset hSub
  simp only [List.length_append,S,List.length_cons,List.length_nil,hW,rel A hA] at hLen
  omega

end RainbowB49

#print axioms RainbowB49.four_size_four_matchings_rainbow_at_first



namespace Delta5A1Geometry

private def triplePoints (H : Hypergraph) : List Nat :=
  H.vertices.filter (fun x=>decide (H.degree x=3))

private def triplesAt (H : Hypergraph) (e : List Nat) : List Nat :=
  (triplePoints H).filter (fun x=>decide (x∈e))

private def tailOf (H : Hypergraph) (e : List Nat) (x : Nat) : List (List Nat) :=
  (H.star x).erase e

private theorem at_info {H : Hypergraph} {e : List Nat} {x : Nat} (h : x∈triplesAt H e) :
    x∈H.vertices ∧ H.degree x=3 ∧ x∈e := by
  obtain ⟨hy,hxE⟩ := List.mem_filter.mp h
  exact ⟨(List.mem_filter.mp hy).1,decide_eq_true_eq.mp (List.mem_filter.mp hy).2,
    decide_eq_true_eq.mp hxE⟩

private theorem tail_nodup {H : Hypergraph} (hH : H.Valid) (e : List Nat) (x : Nat) :
    (tailOf H e x).Nodup :=
  (List.filter_sublist.nodup hH.2.1 : (H.star x).Nodup).erase e

private theorem tail_length {H : Hypergraph} {e : List Nat} (he : e∈H.edges)
    {x : Nat} (hx : x∈triplesAt H e) : (tailOf H e x).length=2 := by
  obtain ⟨_,hxD,hxe⟩ := at_info hx
  have hE : e∈H.star x := List.mem_filter.mpr ⟨he,decide_eq_true hxe⟩
  rw [tailOf,List.length_erase_of_mem hE,
    show (H.star x).length=3 from List.countP_eq_length_filter.symm.trans hxD]

private theorem tails_apart {H : Hypergraph} (hH : H.Valid) {e : List Nat} (he : e∈H.edges)
    {x y : Nat} (hx : x∈triplesAt H e) (hy : y∈triplesAt H e) (hne : x≠y) :
    RainbowB49.Disjoint (tailOf H e x) (tailOf H e y) := by
  intro f hf hf'
  obtain ⟨hfH,hfne,hxf⟩ := star_wing_info hH hf
  obtain ⟨_,_,hyf⟩ := star_wing_info hH hf'
  exact hne (at_most_one_common hH he hfH (Ne.symm hfne)
    (at_info hx).2.2 (at_info hy).2.2 hxf hyf)

private def atMatching (H : Hypergraph) (hH : H.Valid) (e : List Nat) (he : e∈H.edges) :
    RainbowB49.Matching (List Nat) where
  blocks := (triplesAt H e).map (tailOf H e)
  nodup := by
    have hn : (triplesAt H e).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup hH.1)
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hn)
    intro x y hx hy hn heq
    have hl : 0<(tailOf H e x).length := by rw [tail_length he hx]; decide
    obtain ⟨f,hf⟩ : ∃ f,f∈tailOf H e x := by
      cases h : tailOf H e x with
      | nil => simp [h] at hl
      | cons f fs => exact ⟨f,by simp⟩
    exact tails_apart hH he hx hy hn f hf (heq ▸ hf)
  pair := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact ⟨tail_length he hx,tail_nodup hH e x⟩
  apart := by
    intro f hf g hg hne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    exact tails_apart hH he hx hy (fun h=>hne (congrArg (tailOf H e) h))

private theorem tail_contains_no_anchor {H : Hypergraph} (hH : H.Valid)
    {q : Nat} (hqD : H.degree q=4) {e g : List Nat} (he : e∈H.star q)
    {x : Nat} (hx : x∈triplesAt H e) (hg : g∈tailOf H e x) : g∉H.star q := by
  intro hgQ
  obtain ⟨heH,hqe⟩ := List.mem_filter.mp he
  obtain ⟨hgH,hqg⟩ := List.mem_filter.mp hgQ
  obtain ⟨_,hne,hxg⟩ := star_wing_info hH hg
  obtain ⟨_,hxD,hxe⟩ := at_info hx
  have hEq := at_most_one_common hH heH hgH (Ne.symm hne)
    hxe (decide_eq_true_eq.mp hqe) hxg (decide_eq_true_eq.mp hqg)
  rw [hEq] at hxD
  omega

private theorem triples_at_two_anchors_apart {H : Hypergraph} (hH : H.Valid)
    {q : Nat} (hqD : H.degree q=4) {e f : List Nat} (he : e∈H.star q) (hf : f∈H.star q)
    (hne : e≠f) {x y : Nat} (hx : x∈triplesAt H e) (hy : y∈triplesAt H f) : x≠y := by
  intro hEq
  subst y
  obtain ⟨heH,hqe⟩ := List.mem_filter.mp he
  obtain ⟨hfH,hqf⟩ := List.mem_filter.mp hf
  obtain ⟨_,hxD,hxe⟩ := at_info hx
  have hXQ := at_most_one_common hH heH hfH hne hxe (decide_eq_true_eq.mp hqe)
    (at_info hy).2.2 (decide_eq_true_eq.mp hqf)
  rw [hXQ] at hxD
  omega

private theorem distinct_at_edge_separate {H : Hypergraph} (hH : H.Valid)
    {q : Nat} (hqD : H.degree q=4) {e f : List Nat} (he : e∈H.star q) (hf : f∈H.star q)
    (hne : e≠f) :
    RainbowB49.EdgeSeparate (atMatching H hH e (List.mem_filter.mp he).1)
      (atMatching H hH f (List.mem_filter.mp hf).1) := by
  intro A hA B hB u v huA hvA huB hvB
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hB
  have hxy := triples_at_two_anchors_apart hH hqD he hf hne hx hy
  obtain ⟨huH,_,hxu⟩ := star_wing_info hH huA
  obtain ⟨hvH,_,hxv⟩ := star_wing_info hH hvA
  exact (common_edge_unique hH hxy huH hvH hxu (star_wing_info hH huB).2.2
    hxv (star_wing_info hH hvB).2.2).symm

private theorem at_matching_length_le_four {H : Hypergraph} (hH : H.Valid) (hm : H.m=13)
    {q : Nat} (hqD : H.degree q=4) {e : List Nat} (he : e∈H.star q) :
    (atMatching H hH e (List.mem_filter.mp he).1).blocks.length≤4 := by
  let M := atMatching H hH e (List.mem_filter.mp he).1
  let U := H.edges.filter (fun f=>decide (q∉f))
  have hSub : M.support ⊆ U := by
    intro f hf
    obtain ⟨g,hg,hfg⟩ := RainbowB49.support_mem.mp hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    have hF := (star_wing_info hH hfg).1
    have hG := tail_contains_no_anchor hH hqD he hx hfg
    have hN : q∉f := fun hq=>hG (List.mem_filter.mpr ⟨hF,decide_eq_true hq⟩)
    exact List.mem_filter.mpr ⟨hF,decide_eq_true hN⟩
  have h9 : U.length=9 := by
    have hPart := List.countP_eq_countP_filter_add H.edges (fun _=>true)
      (fun e=>decide (q∈e))
    have hTrue (L : List (List Nat)) : L.countP (fun _=>true)=L.length :=
      List.countP_eq_length.mpr (fun _ _=>rfl)
    rw [hTrue,hTrue,hTrue,← List.countP_eq_length_filter] at hPart
    change H.m=H.degree q+U.length at hPart
    omega
  have hL := M.support_nodup.length_le_of_subset hSub
  rw [M.support_length,h9] at hL
  change M.blocks.length≤4
  omega

private theorem link_two_disjoint_stars {H : Hypergraph} (hH : H.Valid)
    {q : Nat} (hqD : H.degree q=4) {e f : List Nat} (he : e∈H.star q) (hf : f∈H.star q)
    (hne : e≠f) {x y : Nat} (hx : x∈triplesAt H e) (hy : y∈triplesAt H f)
    (hD : RainbowB49.Disjoint (tailOf H e x) (tailOf H f y)) :
    StarsDisjoint H x y := by
  intro g hg hxg hyg
  have hxS : g∈H.star x := List.mem_filter.mpr ⟨hg,decide_eq_true hxg⟩
  have hyS : g∈H.star y := List.mem_filter.mpr ⟨hg,decide_eq_true hyg⟩
  by_cases hge : g=e
  · subst g
    have hyTail : e∈tailOf H f y := (List.mem_erase_of_ne hne).mpr hyS
    exact tail_contains_no_anchor hH hqD hf hy hyTail he
  by_cases hgf : g=f
  · subst g
    have hxTail : f∈tailOf H e x := (List.mem_erase_of_ne (Ne.symm hne)).mpr hxS
    exact tail_contains_no_anchor hH hqD he hx hxTail hf
  · exact hD g ((List.mem_erase_of_ne hge).mpr hxS) ((List.mem_erase_of_ne hgf).mpr hyS)

private theorem no_rainbow_if_tau_ge_six {H : Hypergraph} {t : Nat} (hH : H.Valid)
    (hT : H.Tau t) (hm : H.m=13) (ht6 : 6≤t)
    {q : Nat} (hqD : H.degree q=4) {e f g : List Nat}
    (he : e∈H.star q) (hf : f∈H.star q) (hg : g∈H.star q)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g) :
    RainbowB49.NoRainbow (atMatching H hH e (List.mem_filter.mp he).1)
      (atMatching H hH f (List.mem_filter.mp hf).1) (atMatching H hH g (List.mem_filter.mp hg).1) := by
  intro A hA B hB C hC hAB hAC hBC
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hB
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hC
  have hxy := triples_at_two_anchors_apart hH hqD he hf hef hx hy
  have hxz := triples_at_two_anchors_apart hH hqD he hg heg hx hz
  have hyz := triples_at_two_anchors_apart hH hqD hf hg hfg hy hz
  have hXY := link_two_disjoint_stars hH hqD he hf hef hx hy hAB
  have hXZ := link_two_disjoint_stars hH hqD he hg heg hx hz hAC
  have hYZ := link_two_disjoint_stars hH hqD hf hg hfg hy hz hBC
  have hN : ([x,y,z] : List Nat).Nodup := by simp [hxy,hxz,hyz]
  have hP : ∀ a∈([x,y,z] : List Nat), a∈H.vertices ∧ H.degree a=3 := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h <;> subst a
    · exact ⟨(at_info hx).1,(at_info hx).2.1⟩
    · exact ⟨(at_info hy).1,(at_info hy).2.1⟩
    · exact ⟨(at_info hz).1,(at_info hz).2.1⟩
  have hD : ([x,y,z] : List Nat).Pairwise (StarsDisjoint H) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨⟨hXY,hXZ⟩,hYZ,by simp⟩
  obtain ⟨K,u,hK,hU,hM,hTU⟩ := delete_uniform_disjoint_stars 3 [x,y,z] H t hH hT hN hP hD
  have hB := tau_le_pairing hK hU
  simp only [List.length_cons,List.length_nil] at hM hTU
  omega


private theorem each_anchor_has_four_triples {H : Hypergraph} {t q : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13) (ht6 : 6≤t)
    (hq : q∈H.vertices) (hqD : H.degree q=4) (hMany : 16≤degreeCountOn H H.vertices 3)
    {e : List Nat} (he : e∈H.star q) :
    (triplesAt H e).length=4 := by
  let A := H.star q
  let P := triplePoints H
  let L := A.flatMap (triplesAt H)
  have hAL : A.length=4 := List.countP_eq_length_filter.symm.trans hqD
  have hAN : A.Nodup := List.filter_sublist.nodup hH.2.1
  have hPL : 16≤P.length := by
    change 16≤(H.vertices.filter (fun x=>decide (H.degree x=3))).length
    rw [← List.countP_eq_length_filter]
    exact hMany
  have hPN : P.Nodup := List.filter_sublist.nodup hH.1
  have hLN : L.Nodup := by
    apply flatMap_nodup_of_disjoint A (triplesAt H) hAN
    · intro f _
      exact List.filter_sublist.nodup hPN
    · intro f hf g hg hne x hx hx'
      exact triples_at_two_anchors_apart hH hqD hf hg hne hx hx' rfl
  have hPerm : L.Perm P := by
    apply (List.perm_ext_iff_of_nodup hLN hPN).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨f,_,hxf⟩ := List.mem_flatMap.mp hx
      exact (List.mem_filter.mp hxf).1
    · intro hx
      obtain ⟨hxH,hxD⟩ := List.mem_filter.mp hx
      have h3 : H.degree x=3 := decide_eq_true_eq.mp hxD
      have hne : q≠x := by intro h; subst x; omega
      have hD : ¬StarsDisjoint H q x := by
        intro h
        have hBound := tau_le_five_if_two_disjoint_total_seven hH hT hm hq hxH hne h (by omega)
        omega
      obtain ⟨f,hf,hqf,hxf⟩ := not_disjoint_has_common_edge hD
      exact List.mem_flatMap.mpr
        ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true hqf⟩,List.mem_filter.mpr ⟨hx,decide_eq_true hxf⟩⟩
  have hTotal : 16≤(A.map (fun f=>(triplesAt H f).length)).sum := by
    rw [← List.length_flatMap,hPerm.length_eq]
    exact hPL
  have hUp : ∀ f∈A, (triplesAt H f).length≤4 := by
    intro f hf
    have h := at_matching_length_le_four hH hm hqD hf
    change ((triplesAt H f).map (tailOf H f)).length≤4 at h
    rwa [List.length_map] at h
  have hE : (triplesAt H e).length≤4 := hUp e he
  by_cases h4 : (triplesAt H e).length=4
  · exact h4
  · exfalso
    have hp := perm_nat_sum ((List.perm_cons_erase he).map (fun f=>(triplesAt H f).length))
    change (A.map (fun f=>(triplesAt H f).length)).sum =
      (triplesAt H e).length+((A.erase e).map (fun f=>(triplesAt H f).length)).sum at hp
    have hr := sum_map_le (A.erase e) (fun f=>(triplesAt H f).length) (fun _=>4)
      (fun f hf=>hUp f (hAN.mem_erase_iff.mp hf).2)
    rw [sum_map_const,List.length_erase_of_mem he,hAL] at hr
    rw [hp] at hTotal
    omega

private theorem length_four_names {α : Type} {L : List α} (hL : L.length=4) :
    ∃ a b c d, L=[a,b,c,d] := by
  cases L with
  | nil => simp at hL
  | cons a A =>
    cases A with
    | nil => simp at hL
    | cons b B =>
      cases B with
      | nil => simp at hL
      | cons c C =>
        cases C with
        | nil => simp at hL
        | cons d D =>
          have hD : D=[] := by
            apply List.length_eq_zero_iff.mp
            simp only [List.length_cons] at hL
            omega
          subst D
          exact ⟨a,b,c,d,rfl⟩

theorem tau_le_five_from_one_quad_and_sixteen_triples {H : Hypergraph} {t : Nat}
    (hH : H.Valid) (hT : H.Tau t) (hm : H.m=13)
    {q : Nat} (hq : q∈H.vertices) (hqD : H.degree q=4)
    (hMany : 16≤degreeCountOn H H.vertices 3) : t≤5 := by
  classical
  by_cases ht : t≤5
  · exact ht
  · exfalso
    have ht6 : 6≤t := by omega
    have hL : (H.star q).length=4 := List.countP_eq_length_filter.symm.trans hqD
    obtain ⟨e,f,g,k,hEFGK⟩ := length_four_names hL
    have hN : ([e,f,g,k] : List (List Nat)).Nodup := by
      rw [← hEFGK]
      exact List.filter_sublist.nodup hH.2.1
    have he : e∈H.star q := by simp [hEFGK]
    have hf : f∈H.star q := by simp [hEFGK]
    have hg : g∈H.star q := by simp [hEFGK]
    have hk : k∈H.star q := by simp [hEFGK]
    have hef : e≠f := by intro h; subst f; simp at hN
    have heg : e≠g := by intro h; subst g; simp at hN
    have hek : e≠k := by intro h; subst k; simp at hN
    have hfg : f≠g := by intro h; subst g; simp at hN
    have hfk : f≠k := by intro h; subst k; simp at hN
    have hgk : g≠k := by intro h; subst k; simp at hN
    let M (z : List Nat) (hz : z∈H.star q) :=
      atMatching H hH z (List.mem_filter.mp hz).1
    have lenM (z : List Nat) (hz : z∈H.star q) : (M z hz).blocks.length = 4 := by
      change ((triplesAt H z).map (tailOf H z)).length=4
      rw [List.length_map]
      exact each_anchor_has_four_triples hH hT hm ht6 hq hqD hMany hz
    exact RainbowB49.four_size_four_matchings_rainbow_at_first
      (M e he) (M f hf) (M g hg) (M k hk)
      (lenM e he) (lenM f hf) (lenM g hg) (lenM k hk)
      (distinct_at_edge_separate hH hqD he hf hef)
      (distinct_at_edge_separate hH hqD he hg heg)
      (distinct_at_edge_separate hH hqD he hk hek)
      (distinct_at_edge_separate hH hqD hf hg hfg)
      (distinct_at_edge_separate hH hqD hf hk hfk)
      (distinct_at_edge_separate hH hqD hg hk hgk)
      (no_rainbow_if_tau_ge_six hH hT hm ht6 hqD he hf hg hef heg hfg)
      (no_rainbow_if_tau_ge_six hH hT hm ht6 hqD he hf hk hef hek hfk)

end Delta5A1Geometry


theorem b49_one_quad_proved : B49OneQuadResidual := by
  intro K t hK hT hm _ hQ hMany
  have hp : 0<(quadPoints K).length := by omega
  obtain ⟨q,hq⟩ : ∃ q,q∈quadPoints K := by
    cases h : quadPoints K with
    | nil => simp [h] at hp
    | cons q qs => exact ⟨q,by simp⟩
  exact Delta5A1Geometry.tau_le_five_from_one_quad_and_sixteen_triples hK hT hm
    (quad_mem.mp hq).1 (quad_mem.mp hq).2 hMany

/-- Only the Fin 13 matching checker remains a named premise of B49. -/
theorem b49_cell_of_finite (hMatcher : FiniteThirteenMatcher) (H : Hypergraph)
    (hH : H.Valid) (hA : H.Active) (hT : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=5) (hn : H.n=63) : False :=
  b49_cell_of_finite_and_rainbow hMatcher b49_one_quad_proved H hH hA hT hm hd hn

#print axioms Delta5A1Geometry.tau_le_five_from_one_quad_and_sixteen_triples
#print axioms b49_one_quad_proved
#print axioms b49_cell_of_finite

end ShanRankNineArithmetic

/- Tiny finite ending for the previously proved STS(19) result.
   No hypergraph normalization is claimed in this standalone module. -/
namespace ShanLoFaroSevenChecker

def edgeCode (a b : Nat) : Nat := min a b * 7 + max a b

def K4 (a b c d : Nat) : List Nat :=
  [edgeCode a b, edgeCode a c, edgeCode a d, edgeCode b c, edgeCode b d, edgeCode c d]

def fulls : List (List Nat) :=
  (List.range 7).flatMap fun a =>
  (List.range 7).flatMap fun b =>
  (List.range 7).flatMap fun c =>
  (List.range 7).filterMap fun d =>
    if a < b ∧ b < c ∧ c < d then some (K4 a b c d) else none

def nearBy (A : List Nat) : List (List Nat) := A.map fun e => A.erase e
def nears : List (List Nat) := fulls.flatMap nearBy

def disj (A B : List Nat) : Bool := A.all fun e => decide (e∉B)
def fixed : List Nat := K4 0 1 2 3
def unusedFulls : List (List Nat) := fulls.filter (disj fixed)
def unusedNears : List (List Nat) := nears.filter (disj fixed)

/-- 6+6+5+4, or 6+6+6+3 by throwing one edge away from third 6-block. -/
def anyTwoFullOneNear : Bool :=
  unusedFulls.any fun F => unusedNears.any fun P => disj F P

/-- 6+5+5+5. Only pairs avoiding the fixed first K4 qualify. -/
def anyThreeNear : Bool :=
  unusedNears.any fun A =>
    (unusedNears.filter (disj A)).any fun B =>
      (unusedNears.filter (disj A)).any fun C => disj B C

theorem full_count : fulls.length=35 := by decide +kernel
theorem near_count : nears.length=210 := by decide +kernel
theorem two_full_impossible : anyTwoFullOneNear=false := by decide +kernel
theorem three_near_impossible : anyThreeNear=false := by decide +kernel

theorem any_two_full_one_near_contradiction {F P : List Nat}
    (hf : F∈fulls) (hp : P∈nears) (hF : disj fixed F=true)
    (hP : disj fixed P=true) (hFP : disj F P=true) : False := by
  have h1 : F∈unusedFulls := List.mem_filter.mpr ⟨hf,hF⟩
  have h2 : P∈unusedNears := List.mem_filter.mpr ⟨hp,hP⟩
  have h : anyTwoFullOneNear=true := List.any_eq_true.mpr
    ⟨F,h1,List.any_eq_true.mpr ⟨P,h2,hFP⟩⟩
  rw [two_full_impossible] at h
  contradiction

theorem any_three_near_contradiction {A B C : List Nat}
    (hA : A∈nears) (hB : B∈nears) (hC : C∈nears)
    (hFA : disj fixed A=true) (hFB : disj fixed B=true) (hFC : disj fixed C=true)
    (hAB : disj A B=true) (hAC : disj A C=true) (hBC : disj B C=true) : False := by
  have h₁ : A∈unusedNears := List.mem_filter.mpr ⟨hA,hFA⟩
  have h₂ : B∈unusedNears := List.mem_filter.mpr ⟨hB,hFB⟩
  have h₃ : C∈unusedNears := List.mem_filter.mpr ⟨hC,hFC⟩
  have h : anyThreeNear=true := List.any_eq_true.mpr ⟨A,h₁,List.any_eq_true.mpr
    ⟨B,List.mem_filter.mpr ⟨h₂,hAB⟩,List.any_eq_true.mpr
      ⟨C,List.mem_filter.mpr ⟨h₃,hAC⟩,hBC⟩⟩⟩
  rw [three_near_impossible] at h
  contradiction

theorem normalized_full_mem (a b c d : Nat) (ha : a<b) (hb : b<c) (hc : c<d) (hd : d<7) :
    K4 a b c d ∈ fulls := by
  unfold fulls
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨d,List.mem_range.mpr hd,by simp [ha,hb,hc]⟩

theorem normalized_near_mem {F : List Nat} (hF : F∈fulls) {e : Nat} (he : e∈F) :
    F.erase e∈nears :=
  List.mem_flatMap.mpr ⟨F,hF,List.mem_map.mpr ⟨e,he,rfl⟩⟩

#print axioms full_count
#print axioms near_count
#print axioms two_full_impossible
#print axioms three_near_impossible
#print axioms normalized_full_mem
end ShanLoFaroSevenChecker

namespace ShanLoFaroSevenChecker

def allPairs : List Nat :=
  (List.range 7).flatMap fun a =>
    ((List.range 7).filter (fun b => decide (a<b))).map (edgeCode a)

theorem allPairs_valid : allPairs.Nodup ∧ allPairs.length=21 := by decide +kernel

theorem code_symm (a b : Nat) : edgeCode a b=edgeCode b a := by simp [edgeCode,Nat.min_comm,Nat.max_comm]

theorem code_eq_implies (a b c d : Nat) (ha : a<7) (hb : b<7) (hc : c<7) (hd : d<7)
    (h : edgeCode a b=edgeCode c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold edgeCode at h
  by_cases h₁ : a≤b <;> by_cases h₂ : c≤d
  · rw [Nat.min_eq_left h₁,Nat.max_eq_right h₁,Nat.min_eq_left h₂,Nat.max_eq_right h₂] at h
    exact Or.inl ⟨by omega,by omega⟩
  · have h₂' : d≤c := by omega
    rw [Nat.min_eq_left h₁,Nat.max_eq_right h₁,Nat.min_eq_right h₂',Nat.max_eq_left h₂'] at h
    exact Or.inr ⟨by omega,by omega⟩
  · have h₁' : b≤a := by omega
    rw [Nat.min_eq_right h₁',Nat.max_eq_left h₁',Nat.min_eq_left h₂,Nat.max_eq_right h₂] at h
    exact Or.inr ⟨by omega,by omega⟩
  · have h₁' : b≤a := by omega
    have h₂' : d≤c := by omega
    rw [Nat.min_eq_right h₁',Nat.max_eq_left h₁',Nat.min_eq_right h₂',Nat.max_eq_left h₂'] at h
    exact Or.inl ⟨by omega,by omega⟩

private theorem quadruple_of_length_four {α : Type} (A : List α) (hA : A.length=4) :
    ∃ a b c d, A=[a,b,c,d] := by
  cases A with
  | nil => simp at hA
  | cons a A =>
    cases A with
    | nil => simp at hA
    | cons b A =>
      cases A with
      | nil => simp at hA
      | cons c A =>
        cases A with
        | nil => simp at hA
        | cons d A =>
          have h : A=[] := by simpa using hA
          exact ⟨a,b,c,d,by simp [h]⟩

theorem code_of_support_mem {a b c d x y : Nat} (hx : x∈([a,b,c,d] : List Nat))
    (hy : y∈([a,b,c,d] : List Nat)) (hxy : x≠y) :
    edgeCode x y∈K4 a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (hxy rfl) | solve | simp [K4,code_symm]

theorem support_to_full {W : List Nat} (hW : W.Nodup) (hW4 : W.length=4)
    (h7 : ∀ i∈W,i<7) :
    ∃ F∈fulls, F.Nodup ∧ F.length=6 ∧ ∀ i∈W, ∀ j∈W, i≠j → edgeCode i j∈F := by
  let L := W.mergeSort (fun a b=>decide (a≤b))
  have hP : L.Perm W := List.mergeSort_perm _ _
  have hLn : L.length=4 := hP.length_eq.trans hW4
  have hNd := hP.nodup_iff.mpr hW
  have hSort : L.Pairwise (fun a b=>a≤b) := by
    have hh := List.pairwise_mergeSort (le:=fun a b : Nat=>decide (a≤b))
      (fun a b c h₁ h₂=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp h₁) (decide_eq_true_eq.mp h₂)))
      (fun a b=> by rcases Nat.le_total a b with h|h <;> simp [h]) W
    simpa using hh
  obtain ⟨a,b,c,d,hL⟩ := quadruple_of_length_four L hLn
  rw [hL] at hNd hSort
  have hau : a≤b := (List.pairwise_cons.mp hSort).1 b (by simp)
  have hbu : b≤c := (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).1 c (by simp)
  have hcu : c≤d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).2).1 d (by simp)
  have han : a≠b := fun hh=>(List.nodup_cons.mp hNd).1 (by simp [hh])
  have hbn : b≠c := fun hh=>(List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 (by simp [hh])
  have hcn : c≠d := fun hh=>(List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).2).1 (by simp [hh])
  have hd : d<7 := h7 d (hP.mem_iff.mp (by rw [hL]; simp))
  have ha : a<b := by omega
  have hb : b<c := by omega
  have hc : c<d := by omega
  have hF := normalized_full_mem a b c d ha hb hc hd
  have hFN : (K4 a b c d).Nodup := by
    have h₁ : a≤b := by omega
    have h₂ : a≤c := by omega
    have h₃ : a≤d := by omega
    have h₄ : b≤c := by omega
    have h₅ : b≤d := by omega
    have h₆ : c≤d := by omega
    simp only [K4,edgeCode,Nat.min_eq_left h₁,Nat.min_eq_left h₂,Nat.min_eq_left h₃,
      Nat.min_eq_left h₄,Nat.min_eq_left h₅,Nat.min_eq_left h₆,
      Nat.max_eq_right h₁,Nat.max_eq_right h₂,Nat.max_eq_right h₃,
      Nat.max_eq_right h₄,Nat.max_eq_right h₅,Nat.max_eq_right h₆,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,List.nodup_nil,and_true]
    omega
  refine ⟨_,hF,hFN,rfl,?_⟩
  intro i hi j hj hn
  have hIL := hP.mem_iff.mpr hi
  have hJL := hP.mem_iff.mpr hj
  rw [hL] at hIL hJL
  exact code_of_support_mem hIL hJL hn

private theorem subset_of_nodup_eq_length {A B : List Nat} (hA : A.Nodup) (hSub : A ⊆ B)
    (hEq : A.length=B.length) : B ⊆ A := by
  intro x hx
  by_cases hx' : x∈A
  · exact hx'
  have hd : (x::A).Nodup := List.nodup_cons.mpr ⟨hx',hA⟩
  have hh := hd.length_le_of_subset (l₂:=B) (by
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun h=>h ▸ hx) (fun hz => hSub hz))
  simp only [List.length_cons] at hh
  omega

theorem near_equiv_of_five {A F : List Nat} (hA : A.Nodup) (h5 : A.length=5)
    (hF : F∈fulls) (hF6 : F.length=6) (hFnd : F.Nodup) (hSub : A ⊆ F) :
    ∃ P∈nears, A ⊆ P ∧ P ⊆ A := by
  classical
  by_cases hh : ∃ x∈F,x∉A
  · obtain ⟨x,hxF,hxA⟩ := hh
    have hs : A ⊆ F.erase x := fun y hy=>hFnd.mem_erase_iff.mpr ⟨fun h=>hxA (h ▸ hy),hSub hy⟩
    have hl := List.length_erase_of_mem hxF
    exact ⟨_,normalized_near_mem hF hxF,hs,subset_of_nodup_eq_length hA hs (by omega)⟩
  · exfalso
    have hv := hFnd.length_le_of_subset (l₂:=A) (by
      intro x hx
      by_cases hn : x∈A
      · exact hn
      · exact False.elim (hh ⟨x,hx,hn⟩))
    omega

end ShanLoFaroSevenChecker


namespace ShanRankNineArithmetic

namespace LoFaroGeometry

private theorem star_iff {H : Hypergraph} {x : Nat} {e : List Nat} :
    e∈H.star x ↔ e∈H.edges ∧ x∈e := by simp [Hypergraph.star]

private theorem star_len (H : Hypergraph) (x : Nat) : (H.star x).length=H.degree x :=
  List.countP_eq_length_filter.symm

private theorem disj_symm {H : Hypergraph} {x y : Nat} (h : StarsDisjoint H x y) :
    StarsDisjoint H y x := fun e he hy hx=>h e he hx hy

private theorem disj_ne {H : Hypergraph} {x y : Nat} (hx : DegreeThreePoint H x)
    (hD : StarsDisjoint H x y) : x≠y := by
  intro heq
  subst y
  obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp (show 0<H.degree x by rw [hx.2]; decide)
  exact hD e he (decide_eq_true_eq.mp hxe) (decide_eq_true_eq.mp hxe)

def Packed (H : Hypergraph) (S : List Nat) : Prop :=
  (∀ x∈S, DegreeThreePoint H x) ∧ S.Pairwise (StarsDisjoint H)

private theorem packed_nodup {H : Hypergraph} {S : List Nat} (h : Packed H S) : S.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (h.2.imp_of_mem (fun ha _ hd=>disj_ne (h.1 _ ha) hd))

def clear (H : Hypergraph) : List Nat → Hypergraph
  | [] => H
  | a::S => clear (H.delete a) S

theorem mem_clear_edges (H : Hypergraph) (S : List Nat) (e : List Nat) :
    e∈(clear H S).edges ↔ e∈H.edges ∧ (∀ x∈S, x∉e) := by
  induction S generalizing H with
  | nil => simp [clear]
  | cons a S ih =>
    simp only [clear,ih,Hypergraph.delete,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨he,ha⟩,hS⟩
      exact ⟨he,fun x hx=> (List.mem_cons.mp hx).elim (fun h=>h ▸ ha) (hS x)⟩
    · rintro ⟨he,h⟩
      exact ⟨⟨he,h a (by simp)⟩,fun x hx=>h x (by simp [hx])⟩

theorem clear_vertices_subset (H : Hypergraph) (S : List Nat) : (clear H S).vertices ⊆ H.vertices := by
  induction S generalizing H with
  | nil => exact fun _ h=>h
  | cons a S ih =>
    intro x hx
    exact List.mem_of_mem_erase (ih (H.delete a) hx)

theorem clear_valid {H : Hypergraph} (hH : H.Valid) (S : List Nat) : (clear H S).Valid := by
  induction S generalizing H with
  | nil => exact hH
  | cons a S ih => exact ih (delete_valid hH a)

theorem clear_edges_sublist (H : Hypergraph) (S : List Nat) : (clear H S).edges.Sublist H.edges := by
  induction S generalizing H with
  | nil => exact List.Sublist.refl _
  | cons a S ih => exact (ih (H.delete a)).trans List.filter_sublist

private theorem uncovered_mem {H : Hypergraph} {S : List Nat} {e : List Nat} :
    e∈H.uncovered S ↔ e∈H.edges ∧ (∀ x∈S, x∉e) := by
  simp only [Hypergraph.uncovered,List.mem_filter,Bool.not_eq_true']
  simp

theorem clear_uncovered {H : Hypergraph} (hH : H.Valid) (S : List Nat) :
    (clear H S).m=(H.uncovered S).length := by
  have h₁ := (clear_valid hH S).2.1.length_le_of_subset (fun e he=>
    uncovered_mem.mpr ((mem_clear_edges H S e).mp he))
  have h₂ := (List.filter_sublist.nodup hH.2.1 : (H.uncovered S).Nodup).length_le_of_subset
    (fun e he=>(mem_clear_edges H S e).mpr (uncovered_mem.mp he))
  exact Nat.le_antisymm h₁ h₂

theorem clear_count {H : Hypergraph} (hH : H.Valid) {S : List Nat} (hS : Packed H S) :
    (clear H S).m+3*S.length=H.m := by
  induction S generalizing H with
  | nil => simp [clear]
  | cons a S ih =>
    have ha := hS.1 a (by simp)
    obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp hS.2
    have hrs : Packed (H.delete a) S := by
      refine ⟨?_, hrest.imp (fun hd e he=>hd e (List.mem_filter.mp he).1)⟩
      intro b hb
      have h := hS.1 b (by simp [hb])
      exact ⟨hH.1.mem_erase_iff.mpr ⟨Ne.symm (disj_ne ha (hfirst b hb)),h.1⟩,
        (disjoint_stars_keep_degree (hfirst b hb)).trans h.2⟩
    have h₁ := ih (delete_valid hH a) hrs
    have h₂ := (delete_sizes H a ha.1).2
    rw [ha.2] at h₂
    simp only [clear,List.length_cons]
    omega

theorem packed_cover_bound {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    {S : List Nat} (hS : Packed H S) : t≤S.length+((clear H S).m+1)/2 := by
  rw [clear_uncovered hH]
  exact tau_le_selected_plus_uncovered_pairs hH ht S (fun x hx=>(hS.1 x hx).1)

theorem no_five {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19)
    (h8 : 8≤t) {S : List Nat} (hs : Packed H S) (hl : S.length=5) : False := by
  have hu := clear_count hH hs
  have hb := packed_cover_bound hH ht hs
  omega

private theorem star_lifts_eq {H : Hypergraph} {S : List Nat} {x : Nat}
    (h3 : H.degree x≤3) (hx : (clear H S).degree x=3) :
    (clear H S).star x=H.star x := by
  have hs := (clear_edges_sublist H S).filter (fun e => decide (x∈e))
  apply hs.eq_of_length_le
  change (H.star x).length≤((clear H S).star x).length
  rw [star_len,star_len,hx]
  exact h3

theorem extend_by_two {H : Hypergraph} (hH : H.Valid) (h3 : ∀ x∈H.vertices,H.degree x≤3)
    {S : List Nat} (hS : Packed H S) (hm : 12≤(clear H S).m) :
    ∃ a b, Packed H (S++[a,b]) := by
  have hK3 : ∀ x∈(clear H S).vertices,(clear H S).degree x≤3 := by
    intro x hx
    have hr := ((clear_edges_sublist H S).filter (fun e=>decide (x∈e))).length_le
    change ((clear H S).star x).length≤(H.star x).length at hr
    rw [star_len,star_len] at hr
    exact Nat.le_trans hr (h3 x (clear_vertices_subset H S hx))
  obtain ⟨a,b,ha,hb,hd⟩ := disjoint_three_at_m_ge_12 (clear_valid hH S) hK3 hm
  have haV := clear_vertices_subset H S ha.1
  have hbV := clear_vertices_subset H S hb.1
  have haE := star_lifts_eq (h3 a haV) ha.2
  have hbE := star_lifts_eq (h3 b hbV) hb.2
  have hdLift {z : Nat} {e : List Nat} (heq : (clear H S).star z=H.star z)
      (he : e∈H.edges) (hz : z∈e) : e∈(clear H S).edges := by
    have hh : e∈H.star z := star_iff.mpr ⟨he,hz⟩
    rw [←heq] at hh
    exact (star_iff.mp hh).1
  have haD : H.degree a=3 := by rw [←star_len,←haE,star_len,ha.2]
  have hbD : H.degree b=3 := by rw [←star_len,←hbE,star_len,hb.2]
  refine ⟨a,b,⟨?_,List.pairwise_append.mpr ⟨hS.2,?_,?_⟩⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hS.1 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact ⟨haV,haD⟩
      · exact ⟨hbV,hbD⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_,by simp⟩
    intro x hx e he hxa hxb
    have hxb' : x=b := by simpa using hx
    subst x
    exact hd e (hdLift haE he hxa) hxa hxb
  · intro x hx z hz e he hxe hze
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ((mem_clear_edges H S e).mp (hdLift haE he hze)).2 x hx hxe
    · exact ((mem_clear_edges H S e).mp (hdLift hbE he hze)).2 x hx hxe

theorem exists_packed_four {H : Hypergraph} (hH : H.Valid) (hm : H.m=19)
    (h3 : ∀ x∈H.vertices,H.degree x≤3) :
    ∃ S : List Nat, Packed H S ∧ S.length=4 ∧ (clear H S).m=7 := by
  have hn : Packed H [] := by simp [Packed]
  obtain ⟨a,b,hab⟩ := extend_by_two hH h3 hn (by change 12≤H.m; omega)
  have hAB : Packed H [a,b] := hab
  have hABCount := clear_count hH hAB
  obtain ⟨c,d,hcd⟩ := extend_by_two hH h3 hAB (by simp at hABCount; omega)
  have hR : Packed H [a,b,c,d] := hcd
  have hN := clear_count hH hR
  refine ⟨[a,b,c,d],hR,rfl,?_⟩
  simp at hN
  omega

end LoFaroGeometry

namespace LoFaroGeometry

open Delta5A1Geometry

private theorem anchor_not_clear {H : Hypergraph} {S : List Nat} {a : Nat}
    {g : List Nat} (ha : a∈S) (hg : g∈H.star a) : g∉(clear H S).edges :=
  fun hh => ((mem_clear_edges H S g).mp hh).2 a ha (star_iff.mp hg).2

private theorem other_anchor_disjoint {H : Hypergraph} {S : List Nat}
    (hS : Packed H S) {a : Nat} (ha : a∈S)
    {g : List Nat} (hg : g∈H.star a) {x : Nat}
    (_hx : x∈triplesAt H g) (hout : tailOf H g x ⊆ (clear H S).edges)
    {b : Nat} (hb : b∈S.erase a) : StarsDisjoint H x b := by
  have hN := packed_nodup hS
  have ⟨hbne,hbS⟩ := hN.mem_erase_iff.mp hb
  intro e he hxe hbe
  have hStar : e∈H.star x := star_iff.mpr ⟨he,hxe⟩
  by_cases hh : e=g
  · subst e
    have hApart : StarsDisjoint H a b := by
      obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hbS
      have hne : i≠j := fun h=>hbne (hej.symm.trans (((hN.getElem_inj).mpr h).symm.trans hei))
      rcases Nat.lt_or_gt_of_ne hne with h|h
      · simpa only [hei,hej] using List.pairwise_iff_getElem.mp hS.2 i j hi hj h
      · exact disj_symm (show StarsDisjoint H b a by
          simpa only [hei,hej] using List.pairwise_iff_getElem.mp hS.2 j i hj hi h)
    exact hApart g he (star_iff.mp hg).2 hbe
  · exact ((mem_clear_edges H S e).mp (hout ((List.mem_erase_of_ne hh).mpr hStar))).2 b hbS hbe

private theorem no_rainbow_pair {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h8 : 8≤t)
    (hS : Packed H S) (hl : S.length=4) {a : Nat} (ha : a∈S)
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f)
    {x y : Nat} (hx : x∈triplesAt H e) (hy : y∈triplesAt H f)
    (hxO : tailOf H e x ⊆ (clear H S).edges)
    (hyO : tailOf H f y ⊆ (clear H S).edges) :
    RainbowB49.hit (tailOf H e x) (tailOf H f y)=true := by
  classical
  by_cases hh : RainbowB49.hit (tailOf H e x) (tailOf H f y)=true
  · exact hh
  · exfalso
    have hD := RainbowB49.hit_false_iff.mp (Bool.eq_false_iff.mpr hh)
    have hxy : StarsDisjoint H x y := by
      intro g hg hxg hyg
      have hxG := star_iff.mpr ⟨hg,hxg⟩
      have hyG := star_iff.mpr ⟨hg,hyg⟩
      by_cases hge : g=e
      · subst g
        exact anchor_not_clear ha he (hyO ((List.mem_erase_of_ne hne).mpr hyG))
      by_cases hgf : g=f
      · subst g
        exact anchor_not_clear ha hf (hxO ((List.mem_erase_of_ne (Ne.symm hne)).mpr hxG))
      exact hD g ((List.mem_erase_of_ne hge).mpr hxG) ((List.mem_erase_of_ne hgf).mpr hyG)
    have hxs : DegreeThreePoint H x := ⟨(at_info hx).1,(at_info hx).2.1⟩
    have hys : DegreeThreePoint H y := ⟨(at_info hy).1,(at_info hy).2.1⟩
    have hRemain : Packed H (S.erase a) :=
      ⟨fun z hz=>hS.1 z (List.mem_of_mem_erase hz),List.Pairwise.sublist List.erase_sublist hS.2⟩
    have hsNew : Packed H (x::y::S.erase a) := by
      refine ⟨?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hxs
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hys
        · exact hRemain.1 z hz
      · apply List.pairwise_cons.mpr
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hRemain.2⟩⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxy
          · exact other_anchor_disjoint hS ha he hx hxO hz
        · exact fun _ hz=>other_anchor_disjoint hS ha hf hy hyO hz
    apply no_five hH ht hm h8 hsNew
    simp only [List.length_cons,List.length_erase_of_mem ha,hl]

theorem outside_pair_has_anchor {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h3 : ∀ x∈H.vertices,H.degree x≤3)
    (h8 : 8≤t) (hS : Packed H S) (hl : S.length=4) {e f : List Nat}
    (he : e∈(clear H S).edges) (hf : f∈(clear H S).edges) (hef : e≠f) :
    ∃ a∈S, ∃ g∈H.star a, ∃ x∈triplesAt H g,
      (∀ w, w∈tailOf H g x ↔ w=e ∨ w=f) := by
  classical
  have heH := (mem_clear_edges H S e).mp he
  have hfH := (mem_clear_edges H S f).mp hf
  obtain ⟨x,hxe,hxf⟩ := commonPoint hH heH.1 hfH.1
  have hxD := degree3_at_every_incidence_when_m19 hH h3 hm heH.1 hxe
  have hxV := (hH.2.2.1 e heH.1).2.2 hxe
  have hHit : ∃ a∈S, ∃ g∈H.edges, a∈g ∧ x∈g := by
    by_cases h : ∃ a∈S, ∃ g∈H.edges, a∈g ∧ x∈g
    · exact h
    · exfalso
      have hsPack : Packed H (x::S) :=
        ⟨fun z hz=>(List.mem_cons.mp hz).elim (fun hh=>hh ▸ ⟨hxV,hxD⟩) (hS.1 z),
          List.pairwise_cons.mpr ⟨fun a ha g hg hxg hag=>h ⟨a,ha,g,hg,hag,hxg⟩,hS.2⟩⟩
      exact no_five hH ht hm h8 hsPack (by simp [hl])
  obtain ⟨a,ha,g,hg,hag,hxg⟩ := hHit
  have heg : e≠g := fun hh=>heH.2 a ha (hh ▸ hag)
  have hfg : f≠g := fun hh=>hfH.2 a ha (hh ▸ hag)
  have hxG : x∈triplesAt H g := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hxV,decide_eq_true hxD⟩,decide_eq_true hxg⟩
  have heTail : e∈tailOf H g x := (List.mem_erase_of_ne heg).mpr (star_iff.mpr ⟨heH.1,hxe⟩)
  have hfTail : f∈tailOf H g x := (List.mem_erase_of_ne hfg).mpr (star_iff.mpr ⟨hfH.1,hxf⟩)
  refine ⟨a,ha,g,star_iff.mpr ⟨hg,hag⟩,x,hxG,fun w=>⟨?_,?_⟩⟩
  · intro hw
    by_cases hwe : w=e
    · exact Or.inl hwe
    by_cases hwf : w=f
    · exact Or.inr hwf
    exfalso
    have hND : ([w,e,f] : List (List Nat)).Nodup := by simp [hwe,hwf,hef]
    have hsub : ([w,e,f] : List (List Nat)) ⊆ tailOf H g x := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have hlen := hND.length_le_of_subset hsub
    rw [tail_length hg hxG] at hlen
    simp at hlen
  · rintro (rfl|rfl) <;> assumption

theorem outside_pair_anchor_unique {H : Hypergraph} {S : List Nat}
    (hH : H.Valid) {e f : List Nat} (he : e∈(clear H S).edges) (hf : f∈(clear H S).edges)
    (hef : e≠f) {g g' : List Nat} (hg : g∈H.edges) (hg' : g'∈H.edges)
    (hgO : g∉(clear H S).edges) (hg'O : g'∉(clear H S).edges)
    {x y : Nat} (hx : x∈triplesAt H g) (hy : y∈triplesAt H g')
    (hxe : e∈tailOf H g x) (hxf : f∈tailOf H g x)
    (hye : e∈tailOf H g' y) (hyf : f∈tailOf H g' y) : x=y ∧ g=g' := by
  have eqxy := at_most_one_common hH ((mem_clear_edges H S e).mp he).1 ((mem_clear_edges H S f).mp hf).1
    hef (star_iff.mp (List.mem_of_mem_erase hxe)).2 (star_iff.mp (List.mem_of_mem_erase hye)).2
    (star_iff.mp (List.mem_of_mem_erase hxf)).2 (star_iff.mp (List.mem_of_mem_erase hyf)).2
  subst y
  refine ⟨rfl,?_⟩
  by_cases hEq : g=g'
  · exact hEq
  exfalso
  have heg : e≠g := fun h=>hgO (h ▸ he)
  have hfg : f≠g := fun h=>hgO (h ▸ hf)
  have heg' : e≠g' := fun h=>hg'O (h ▸ he)
  have hfg' : f≠g' := fun h=>hg'O (h ▸ hf)
  have hN : ([e,f,g,g'] : List (List Nat)).Nodup := by simp [hef,heg,hfg,heg',hfg',hEq]
  have hsub : ∀ w∈([e,f,g,g'] : List (List Nat)), w∈H.edges ∧ x∈w := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact star_iff.mp (List.mem_of_mem_erase hxe)
    · exact star_iff.mp (List.mem_of_mem_erase hxf)
    · exact ⟨hg,(at_info hx).2.2⟩
    · exact ⟨hg',(at_info hy).2.2⟩
  have hB := degree_ge_of_edges _ hN hsub
  rw [(at_info hx).2.1] at hB
  simp at hB

end LoFaroGeometry

namespace LoFaroGeometry

open Delta5A1Geometry RainbowB49

private def linkPts (H : Hypergraph) (S : List Nat) (e : List Nat) : List Nat :=
  (triplesAt H e).filter (fun x=>(tailOf H e x).all (fun f=>decide (f∈(clear H S).edges)))

private theorem link_info {H : Hypergraph} {S : List Nat} {e : List Nat} {x : Nat} :
    x∈linkPts H S e ↔ x∈triplesAt H e ∧ tailOf H e x ⊆ (clear H S).edges := by
  simp [linkPts,List.all_eq_true,List.subset_def]

def groupPts (H : Hypergraph) (S : List Nat) (a : Nat) : List Nat :=
  (H.star a).flatMap (linkPts H S)

private theorem atMostOneAnchor {H : Hypergraph} {S : List Nat} {a b x : Nat}
    (_ha : a∈S) (hb : b∈S) {e f : List Nat} (_he : e∈H.star a) (hf : f∈H.star b)
    (hxE : x∈linkPts H S e) (hxF : x∈linkPts H S f) : e=f := by
  by_cases hh : e=f
  · exact hh
  · exfalso
    have hxFStar : f∈H.star x := star_iff.mpr ⟨(star_iff.mp hf).1,(at_info (link_info.mp hxF).1).2.2⟩
    exact anchor_not_clear hb hf ((link_info.mp hxE).2 ((List.mem_erase_of_ne (Ne.symm hh)).mpr hxFStar))

private theorem tail_set_of_unique_anchor {H : Hypergraph} {S : List Nat} {a b x : Nat}
    (ha : a∈S) (hb : b∈S) {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star b)
    (hxE : x∈linkPts H S e) (hxF : x∈linkPts H S f) :
    tailOf H e x=tailOf H f x := by
  rw [atMostOneAnchor ha hb he hf hxE hxF]

private def linkMatching (H : Hypergraph) (hH : H.Valid) (S : List Nat) (e : List Nat)
    (he : e∈H.edges) : Matching (List Nat) where
  blocks := (linkPts H S e).map (tailOf H e)
  nodup := by
    have hn : (linkPts H S e).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup (List.filter_sublist.nodup hH.1))
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hn)
    intro x y hx hy hn heq
    have hl : 0<(tailOf H e x).length := by rw [tail_length he (link_info.mp hx).1]; decide
    obtain ⟨f,hf⟩ : ∃ f,f∈tailOf H e x := by
      cases h : tailOf H e x with
      | nil => simp [h] at hl
      | cons f fs => exact ⟨f,by simp⟩
    exact tails_apart hH he (link_info.mp hx).1 (link_info.mp hy).1 hn f hf (heq ▸ hf)
  pair := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact ⟨tail_length he (link_info.mp hx).1,tail_nodup hH e x⟩
  apart := by
    intro f hf g hg hne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    exact tails_apart hH he (link_info.mp hx).1 (link_info.mp hy).1
      (fun h=>hne (congrArg (tailOf H e) h))

private theorem link_support_subset {H : Hypergraph} (hH : H.Valid) {S : List Nat}
    {e : List Nat} (he : e∈H.edges) :
    (linkMatching H hH S e he).support ⊆ (clear H S).edges := by
  intro f hf
  obtain ⟨q,hq,hfq⟩ := support_mem.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  exact (link_info.mp hx).2 hfq

private theorem link_len_bound {H : Hypergraph} (hH : H.Valid) {S : List Nat}
    (h7 : (clear H S).m=7) {e : List Nat} (he : e∈H.edges) :
    (linkPts H S e).length≤3 := by
  have hl := (linkMatching H hH S e he).support_nodup.length_le_of_subset (link_support_subset hH he)
  rw [Matching.support_length] at hl
  change 2*((linkPts H S e).map (tailOf H e)).length≤(clear H S).m at hl
  rw [List.length_map,h7] at hl
  omega

private theorem link_cross {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h8 : 8≤t)
    (hS : Packed H S) (hl : S.length=4) {a : Nat} (ha : a∈S)
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f)
    {P Q : List (List Nat)}
    (hp : P∈(linkMatching H hH S e (star_iff.mp he).1).blocks)
    (hq : Q∈(linkMatching H hH S f (star_iff.mp hf).1).blocks) : hit P Q=true := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact no_rainbow_pair hH ht hm h8 hS hl ha he hf hne
    (link_info.mp hx).1 (link_info.mp hy).1 (link_info.mp hx).2 (link_info.mp hy).2

private theorem no_other_link_when_large {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h8 : 8≤t)
    (hS : Packed H S) (hl : S.length=4) {a : Nat} (ha : a∈S)
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f)
    (hlarge : 3≤(linkPts H S e).length) : linkPts H S f=[] := by
  by_cases hh : linkPts H S f=[]
  · exact hh
  exfalso
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hh
  let A := linkMatching H hH S e (star_iff.mp he).1
  let B := linkMatching H hH S f (star_iff.mp hf).1
  have hyB : tailOf H f y∈B.blocks := List.mem_map.mpr ⟨y,hy,rfl⟩
  have hyLen := (B.pair _ hyB).1
  have hShort : (tailOf H f y).length<A.blocks.length := by
    change (tailOf H f y).length<((linkPts H S e).map (tailOf H e)).length
    rw [List.length_map]
    omega
  obtain ⟨p,hp,hPD⟩ := avoiding_exists A hShort
  have hn := link_cross hH ht hm h8 hS hl ha hf he (Ne.symm hne) hyB hp
  exact (Bool.ne_false_of_eq_true hn) (hit_false_iff.mpr hPD)

private theorem link_lengths_sum {H : Hypergraph} {S : List Nat} {a : Nat} :
    (groupPts H S a).length = ((H.star a).map (fun e=>(linkPts H S e).length)).sum :=
  List.length_flatMap

private theorem links_have_size3 {H : Hypergraph} {a : Nat} (ha : DegreeThreePoint H a) :
    ∃ e f g : List Nat, H.star a=[e,f,g] := by
  have h := star_len H a
  rw [ha.2] at h
  cases hS : H.star a with
  | nil => simp [hS] at h
  | cons e r =>
    cases r with
    | nil => simp [hS] at h
    | cons f r =>
      cases r with
      | nil => simp [hS] at h
      | cons g r =>
        have hr : r=[] := by simpa [hS] using h
        exact ⟨e,f,g,by simp [hr]⟩

theorem group_len_bound {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h8 : 8≤t)
    (hS : Packed H S) (hl : S.length=4) (h7 : (clear H S).m=7)
    {a : Nat} (ha : a∈S) : (groupPts H S a).length≤6 := by
  obtain ⟨e,f,g,hE⟩ := links_have_size3 (hS.1 a ha)
  have heg : e∈H.star a := by rw [hE]; simp
  have hfg : f∈H.star a := by rw [hE]; simp
  have hgg : g∈H.star a := by rw [hE]; simp
  have hn : ([e,f,g] : List (List Nat)).Nodup := hE ▸ (List.filter_sublist.nodup hH.2.1 : (H.star a).Nodup)
  have hEF : e≠f := fun hh=>(List.nodup_cons.mp hn).1 (by simp [hh])
  have hEG : e≠g := fun hh=>(List.nodup_cons.mp hn).1 (by simp [hh])
  have hFG : f≠g := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hle := link_len_bound hH h7 (star_iff.mp heg).1
  have hlf := link_len_bound hH h7 (star_iff.mp hfg).1
  have hlg := link_len_bound hH h7 (star_iff.mp hgg).1
  rw [link_lengths_sum,hE]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  by_cases ue : (linkPts H S e).length≤2
  · by_cases uf : (linkPts H S f).length≤2
    · by_cases ug : (linkPts H S g).length≤2
      · omega
      · rw [no_other_link_when_large hH ht hm h8 hS hl ha hgg heg (Ne.symm hEG) (by omega),
          no_other_link_when_large hH ht hm h8 hS hl ha hgg hfg (Ne.symm hFG) (by omega)]
        simp; omega
    · rw [no_other_link_when_large hH ht hm h8 hS hl ha hfg heg (Ne.symm hEF) (by omega),
        no_other_link_when_large hH ht hm h8 hS hl ha hfg hgg hFG (by omega)]
      simp; omega
  · rw [no_other_link_when_large hH ht hm h8 hS hl ha heg hfg hEF (by omega),
      no_other_link_when_large hH ht hm h8 hS hl ha heg hgg hEG (by omega)]
    simp; omega

end LoFaroGeometry

namespace LoFaroGeometry

open Delta5A1Geometry RainbowB49

theorem group_support_of_four {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h8 : 8≤t)
    (hS : Packed H S) (hl : S.length=4) (h7 : (clear H S).m=7)
    {a : Nat} (ha : a∈S) (hlarge : 4≤(groupPts H S a).length) :
    ∃ W : List (List Nat), W.Nodup ∧ W.length=4 ∧ W ⊆ (clear H S).edges ∧
      ∀ e∈H.star a, ∀ x∈linkPts H S e, tailOf H e x ⊆ W := by
  classical
  obtain ⟨e,f,g,hE⟩ := links_have_size3 (hS.1 a ha)
  have hN : (H.star a).Nodup := List.filter_sublist.nodup hH.2.1
  have hCap : ∀ E∈H.star a, (linkPts H S E).length≤2 := by
    intro E hAnch
    by_cases hh : (linkPts H S E).length≤2
    · exact hh
    exfalso
    have hBound : ∀ p∈H.star a, (linkPts H S p).length≤(if p=E then 3 else 0) := by
      intro p hp
      by_cases hpE : p=E
      · subst p
        simpa using link_len_bound hH h7 (star_iff.mp hAnch).1
      · have hnil := no_other_link_when_large hH ht hm h8 hS hl ha hAnch hp (Ne.symm hpE) (by omega)
        simp [hnil,hpE]
    have hSum := sum_map_le (H.star a) _ _ hBound
    have hVal : ((H.star a).map (fun p => if p=E then 3 else 0)).sum=3 := by
      have hEN : E=e ∨ E=f ∨ E=g := by simpa [hE] using hAnch
      have hND : ([e,f,g] : List (List Nat)).Nodup := hE ▸ hN
      have hEF : e≠f := fun hh=>(List.nodup_cons.mp hND).1 (by simp [hh])
      have hEG : e≠g := fun hh=>(List.nodup_cons.mp hND).1 (by simp [hh])
      have hFG : f≠g := fun hh=>(List.nodup_cons.mp (List.nodup_cons.mp hND).2).1 (by simp [hh])
      rw [hE]
      rcases hEN with rfl|rfl|rfl <;> simp [hEF,hEG,hFG,Ne.symm hEF,Ne.symm hEG,Ne.symm hFG]
    rw [hVal,←link_lengths_sum] at hSum
    omega
  have hAt : ∃ E∈H.star a, (linkPts H S E).length=2 := by
    by_cases hh : ∃ E∈H.star a, (linkPts H S E).length=2
    · exact hh
    exfalso
    have hSum := sum_map_le (H.star a) (fun p=>(linkPts H S p).length) (fun _=>1)
      (fun p hp=> by have u := hCap p hp; have n : (linkPts H S p).length≠2 := fun heq=>hh ⟨p,hp,heq⟩; omega)
    rw [←link_lengths_sum,sum_map_const,star_len,(hS.1 _ ha).2] at hSum
    omega
  obtain ⟨E,hAnch,h2⟩ := hAt
  let A := linkMatching H hH S E (star_iff.mp hAnch).1
  have hA : A.blocks.length=2 := by
    change ((linkPts H S E).map (tailOf H E)).length=2
    rw [List.length_map,h2]
  refine ⟨A.support,A.support_nodup,by rw [Matching.support_length,hA],link_support_subset hH _,?_⟩
  intro p hp x hx
  by_cases hh : p=E
  · subst p
    intro q hq
    exact support_mem.mpr ⟨tailOf H E x,List.mem_map.mpr ⟨x,hx,rfl⟩,hq⟩
  let B := linkMatching H hH S p (star_iff.mp hp).1
  have hxB : tailOf H p x∈B.blocks := List.mem_map.mpr ⟨x,hx,rfl⟩
  exact force_support A _ (by rw [(B.pair _ hxB).1,hA]; decide)
    (fun q hq=>link_cross hH ht hm h8 hS hl ha hp hAnch hh hxB hq)

end LoFaroGeometry

namespace LoFaroGeometry

open Delta5A1Geometry RainbowB49
open ShanLoFaroSevenChecker (edgeCode)

private theorem length_two_as_pair {α : Type} (P : List α) (hl : P.length=2) :
    ∃ e f,P=[e,f] := by
  cases P with
  | nil => simp at hl
  | cons e r =>
    cases r with
    | nil => simp at hl
    | cons f r =>
      have h : r=[] := by simpa using hl
      exact ⟨e,f,by simp [h]⟩

def pairCode (U : List (List Nat)) (P : List (List Nat)) : Nat :=
  match P with
  | e::f::_ => edgeCode (U.idxOf e) (U.idxOf f)
  | _ => 0

def groupCodes (H : Hypergraph) (S : List Nat) (U : List (List Nat)) (a : Nat) : List Nat :=
  (H.star a).flatMap (fun e=>(linkPts H S e).map (fun x=>pairCode U (tailOf H e x)))

theorem codes_length (H : Hypergraph) (S : List Nat) (U : List (List Nat)) (a : Nat) :
    (groupCodes H S U a).length=(groupPts H S a).length := by
  rw [groupCodes,groupPts,List.length_flatMap,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  simp

private theorem idxOf_inj_for_mem {U : List (List Nat)} {p q : List Nat}
    (hp : p∈U) (hq : q∈U) (h : U.idxOf p=U.idxOf q) : p=q := by
  have hP := List.idxOf_lt_length_iff.mpr hp
  have hQ := List.idxOf_lt_length_iff.mpr hq
  have he := List.getElem_idxOf hP
  have hf := List.getElem_idxOf hQ
  exact he.symm.trans ((show U[U.idxOf p]=U[U.idxOf q] by congr).trans hf)

private theorem code_imp_same_pairs {U : List (List Nat)} (hU7 : U.length=7)
    {e f g k : List Nat} (he : e∈U) (hf : f∈U) (hg : g∈U) (hk : k∈U)
    (h : pairCode U [e,f]=pairCode U [g,k]) :
    (e=g ∧ f=k) ∨ (e=k ∧ f=g) := by
  have h1 := List.idxOf_lt_length_iff.mpr he
  have h2 := List.idxOf_lt_length_iff.mpr hf
  have h3 := List.idxOf_lt_length_iff.mpr hg
  have h4 := List.idxOf_lt_length_iff.mpr hk
  rw [hU7] at h1 h2 h3 h4
  rcases ShanLoFaroSevenChecker.code_eq_implies _ _ _ _ h1 h2 h3 h4 h with heq|heq
  · exact Or.inl ⟨idxOf_inj_for_mem he hg heq.1,idxOf_inj_for_mem hf hk heq.2⟩
  · exact Or.inr ⟨idxOf_inj_for_mem he hk heq.1,idxOf_inj_for_mem hf hg heq.2⟩

private theorem group_code_imp_source_eq {H : Hypergraph} (hH : H.Valid) {S : List Nat}
    {U : List (List Nat)} (hU7 : U.length=7)
    (hUS : (clear H S).edges ⊆ U) {a b : Nat} (ha : a∈S) (hb : b∈S)
    {E F : List Nat} (hE : E∈H.star a) (hF : F∈H.star b)
    {x y : Nat} (hx : x∈linkPts H S E) (hy : y∈linkPts H S F)
    (hEq : pairCode U (tailOf H E x)=pairCode U (tailOf H F y)) : x=y ∧ E=F := by
  have ⟨hxA,hxOut⟩ := link_info.mp hx
  have ⟨hyA,hyOut⟩ := link_info.mp hy
  obtain ⟨e,f,hEF⟩ := length_two_as_pair _ (tail_length (star_iff.mp hE).1 hxA)
  obtain ⟨g,k,hGK⟩ := length_two_as_pair _ (tail_length (star_iff.mp hF).1 hyA)
  have he : e∈tailOf H E x := by rw [hEF]; simp
  have hf : f∈tailOf H E x := by rw [hEF]; simp
  have hg : g∈tailOf H F y := by rw [hGK]; simp
  have hk : k∈tailOf H F y := by rw [hGK]; simp
  have hef : e≠f := by
    have hn := tail_nodup hH E x
    rw [hEF] at hn
    simpa using hn
  have hPair := code_imp_same_pairs hU7 (hUS (hxOut he)) (hUS (hxOut hf)) (hUS (hyOut hg)) (hUS (hyOut hk))
    (show pairCode U [e,f]=pairCode U [g,k] by rwa [←hEF,←hGK])
  have ⟨he',hf'⟩ : e∈tailOf H F y ∧ f∈tailOf H F y := by
    rcases hPair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hg,hk⟩
    · exact ⟨hk,hg⟩
  exact outside_pair_anchor_unique hH (hxOut he) (hxOut hf) hef (star_iff.mp hE).1
    (star_iff.mp hF).1 (anchor_not_clear ha hE) (anchor_not_clear hb hF) hxA hyA he hf he' hf'

theorem group_codes_nodup {H : Hypergraph} (hH : H.Valid) {S : List Nat}
    {U : List (List Nat)} (hU7 : U.length=7)
    (hUS : (clear H S).edges ⊆ U) {a : Nat} (ha : a∈S) : (groupCodes H S U a).Nodup := by
  classical
  unfold groupCodes
  apply flatMap_nodup_of_disjoint (H.star a) _ (List.filter_sublist.nodup hH.2.1)
  · intro E hE
    have hN : (linkPts H S E).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup (List.filter_sublist.nodup hH.1))
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hN)
    intro x y hx hy hn heq
    exact hn (group_code_imp_source_eq hH hU7 hUS ha ha hE hE hx hy heq).1
  · intro E hE F hF hne v hvE hvF
    obtain ⟨x,hx,hv₁⟩ := List.mem_map.mp hvE
    obtain ⟨y,hy,hv₂⟩ := List.mem_map.mp hvF
    exact hne (group_code_imp_source_eq hH hU7 hUS ha ha hE hF hx hy (hv₁.trans hv₂.symm)).2

theorem group_codes_disj {H : Hypergraph} (hH : H.Valid) {S : List Nat} (hS : Packed H S)
    {U : List (List Nat)} (hU7 : U.length=7)
    (hUS : (clear H S).edges ⊆ U) {a b : Nat} (ha : a∈S) (hb : b∈S) (hab : a≠b) :
    Disjoint (groupCodes H S U a) (groupCodes H S U b) := by
  intro v hvA hvB
  obtain ⟨E,hE,hvE⟩ := List.mem_flatMap.mp hvA
  obtain ⟨F,hF,hvF⟩ := List.mem_flatMap.mp hvB
  obtain ⟨x,hx,hv₁⟩ := List.mem_map.mp hvE
  obtain ⟨y,hy,hv₂⟩ := List.mem_map.mp hvF
  have heq := (group_code_imp_source_eq hH hU7 hUS ha hb hE hF hx hy (hv₁.trans hv₂.symm)).2
  subst F
  have hN := packed_nodup hS
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hb
  have hne : i≠j := fun h=>hab (hei.symm.trans (((hN.getElem_inj).mpr h).trans hej))
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · have hD : StarsDisjoint H a b := by
      simpa only [hei,hej] using List.pairwise_iff_getElem.mp hS.2 i j hi hj h
    exact hD E (star_iff.mp hE).1 (star_iff.mp hE).2 (star_iff.mp hF).2
  · have hD : StarsDisjoint H b a := by
      simpa only [hei,hej] using List.pairwise_iff_getElem.mp hS.2 j i hj hi h
    exact hD E (star_iff.mp hF).1 (star_iff.mp hF).2 (star_iff.mp hE).2

private theorem idxOf_get_of_nodup {U : List (List Nat)} (hU : U.Nodup)
    {i : Nat} (hi : i<U.length) : U.idxOf U[i]=i := by
  have hx : U[i]∈U := List.getElem_mem hi
  have hp := List.idxOf_lt_length_iff.mpr hx
  exact (hU.getElem_inj).mp (List.getElem_idxOf hp)

theorem all_codes_covered {H : Hypergraph} {t : Nat} {S : List Nat}
    (hH : H.Valid) (ht : H.Tau t) (hm : H.m=19) (h3 : ∀ x∈H.vertices,H.degree x≤3)
    (h8 : 8≤t) (hS : Packed H S) (hl : S.length=4)
    {U : List (List Nat)} (hU7 : U.length=7) (hUN : U.Nodup) (hUS : U ⊆ (clear H S).edges) :
    ShanLoFaroSevenChecker.allPairs ⊆ S.flatMap (groupCodes H S U) := by
  intro v hv
  obtain ⟨i,hi,hiM⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,hj,hJ⟩ := List.mem_map.mp hiM
  obtain ⟨hj7,hij⟩ := List.mem_filter.mp hj
  have hi' : i<U.length := by rw [hU7]; exact List.mem_range.mp hi
  have hj' : j<U.length := by rw [hU7]; exact List.mem_range.mp hj7
  have hne : U[i]≠U[j] := fun heq=>Nat.ne_of_lt (decide_eq_true_eq.mp hij) ((hUN.getElem_inj).mp heq)
  obtain ⟨a,ha,E,hE,x,hx,hTail⟩ := outside_pair_has_anchor hH ht hm h3 h8 hS hl
    (hUS (List.getElem_mem hi')) (hUS (List.getElem_mem hj')) hne
  have hxL : x∈linkPts H S E := link_info.mpr ⟨hx,by
    intro k hk
    rcases (hTail k).mp hk with rfl|rfl
    · exact hUS (List.getElem_mem hi')
    · exact hUS (List.getElem_mem hj')⟩
  obtain ⟨p,q,hPQ⟩ := length_two_as_pair _ (tail_length (star_iff.mp hE).1 hx)
  have hpn : p≠q := by simpa [hPQ] using tail_nodup hH E x
  have hp : p=U[i] ∨ p=U[j] := (hTail p).mp (by rw [hPQ]; simp)
  have hq : q=U[i] ∨ q=U[j] := (hTail q).mp (by rw [hPQ]; simp)
  have hvEq : pairCode U (tailOf H E x)=v := by
    rw [hPQ]
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact False.elim (hpn rfl)
    · simpa [pairCode,idxOf_get_of_nodup hUN] using hJ
    · simpa [pairCode,idxOf_get_of_nodup hUN,ShanLoFaroSevenChecker.code_symm] using hJ
    · exact False.elim (hpn rfl)
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨E,hE,List.mem_map.mpr ⟨x,hxL,hvEq⟩⟩⟩

end LoFaroGeometry

namespace LoFaroGeometry

open Delta5A1Geometry RainbowB49 ShanLoFaroSevenChecker

private theorem code_support {H : Hypergraph} (hH : H.Valid) {S : List Nat} {a : Nat}
    {U W : List (List Nat)} (hWM : W ⊆ U)
    (hCover : ∀ e∈H.star a, ∀ x∈linkPts H S e, tailOf H e x ⊆ W)
    {R : List Nat} (hF : ∀ i∈W.map U.idxOf, ∀ j∈W.map U.idxOf, i≠j → edgeCode i j∈R) :
    groupCodes H S U a ⊆ R := by
  intro v hv
  obtain ⟨e,he,hvE⟩ := List.mem_flatMap.mp hv
  obtain ⟨x,hx,hEq⟩ := List.mem_map.mp hvE
  obtain ⟨p,q,hPQ⟩ := length_two_as_pair _ (tail_length (star_iff.mp he).1 (link_info.mp hx).1)
  have hpn : p≠q := by simpa [hPQ] using tail_nodup hH e x
  have hp : p∈W := hCover e he x hx (by rw [hPQ]; simp)
  have hq : q∈W := hCover e he x hx (by rw [hPQ]; simp)
  rw [←hEq,hPQ]
  exact hF _ (List.mem_map.mpr ⟨p,hp,rfl⟩) _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    (fun h=>hpn (idxOf_inj_for_mem (hWM hp) (hWM hq) h))

private theorem support_code_full {H : Hypergraph} (hH : H.Valid) {S : List Nat} {a : Nat}
    {U W : List (List Nat)} (hu : U.length=7) (hw : W.length=4) (hWN : W.Nodup) (hWM : W ⊆ U)
    (hCover : ∀ e∈H.star a, ∀ x∈linkPts H S e, tailOf H e x ⊆ W) :
    ∃ F∈fulls, F.Nodup ∧ F.length=6 ∧ groupCodes H S U a ⊆ F := by
  have hNd : (W.map U.idxOf).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hWN).imp_of_mem (fun he hf hn heq=>
      hn (idxOf_inj_for_mem (hWM he) (hWM hf) heq))
  have hLen : (W.map U.idxOf).length=4 := by rw [List.length_map,hw]
  have h7 : ∀ i∈W.map U.idxOf,i<7 := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    rw [←hu]
    exact List.idxOf_lt_length_iff.mpr (hWM hw)
  obtain ⟨F,hF,hFN,hF6,hSup⟩ := support_to_full hNd hLen h7
  exact ⟨F,hF,hFN,hF6,code_support hH hWM hCover hSup⟩

private theorem first_group_fixed {H : Hypergraph} (hH : H.Valid) {S : List Nat} {a : Nat}
    {W : List (List Nat)} (hW : W.Nodup) (hW4 : W.length=4)
    (hWsub : W ⊆ (clear H S).edges) (h7 : (clear H S).m=7)
    (hCover : ∀ e∈H.star a, ∀ x∈linkPts H S e, tailOf H e x ⊆ W)
    (ha : a∈S) (ha6 : (groupPts H S a).length=6) :
    ∃ U : List (List Nat), U.Nodup ∧ U.length=7 ∧
      U ⊆ (clear H S).edges ∧ (clear H S).edges ⊆ U ∧ fixed ⊆ groupCodes H S U a := by
  let R := (clear H S).edges
  let U := W ++ R.filter (fun p=>decide (p∉W))
  have hRN := (clear_valid hH S).2.1
  have hUN : U.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hW,List.filter_sublist.nodup hRN,?_⟩
    intro p hp q hq hEq
    exact (decide_eq_true_eq.mp (List.mem_filter.mp hq).2) (hEq ▸ hp)
  have hUR : U ⊆ R := by
    intro p hp
    exact (List.mem_append.mp hp).elim (fun h=>hWsub h) (fun h=>(List.mem_filter.mp h).1)
  have hRU : R ⊆ U := by
    intro p hp
    by_cases hh : p∈W
    · exact List.mem_append.mpr (Or.inl hh)
    · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hp,decide_eq_true hh⟩))
  have hUEq : U.length=R.length :=
    Nat.le_antisymm (hUN.length_le_of_subset hUR) (hRN.length_le_of_subset hRU)
  have hU7 : U.length=7 := hUEq.trans h7
  have hsmall : ∀ j∈W.map U.idxOf,j<4 := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have hh := List.idxOf_lt_length_iff.mpr hp
    rw [hW4] at hh
    simpa [U,List.idxOf_append,hp] using hh
  have hBeg : groupCodes H S U a ⊆ fixed := by
    apply code_support hH (fun p hp=>List.mem_append.mpr (Or.inl hp)) hCover
    intro i hi j hj hn
    have hh₁ : i∈([0,1,2,3] : List Nat) := by
      have hu := hsmall i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have hh₂ : j∈([0,1,2,3] : List Nat) := by
      have hu := hsmall j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact code_of_support_mem hh₁ hh₂ hn
  have hEq : (groupCodes H S U a).length=fixed.length := by
    rw [codes_length,ha6]
    rfl
  exact ⟨U,hUN,hU7,hUR,hRU,subset_of_nodup_eq_length (group_codes_nodup hH hU7 hRU ha) hBeg hEq⟩

theorem low_degree_flag19 {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=19) (h3 : ∀ x∈H.vertices,H.degree x≤3) : t≤7 := by
  by_cases hNot : t≤7
  · exact hNot
  exfalso
  have h8 : 8≤t := by omega
  obtain ⟨S,hS,hS4,h7⟩ := exists_packed_four hH hm h3
  let n := fun a => (groupPts H S a).length
  have hcap : ∀ a∈S,n a≤6 := fun a ha=>group_len_bound hH ht hm h8 hS hS4 h7 ha
  have hcount : 21≤(S.map n).sum := by
    have h := allPairs_valid.1.length_le_of_subset
      (all_codes_covered hH ht hm h3 h8 hS hS4 h7 (clear_valid hH S).2.1 (fun _ h=>h))
    rw [allPairs_valid.2,List.length_flatMap] at h
    have heq : ∀ a∈S, (groupCodes H S (clear H S).edges a).length=n a :=
      fun a _=>codes_length H S _ a
    rw [List.map_congr_left heq] at h
    exact h
  have hx6 : ∃ a∈S,n a=6 := by
    by_cases h : ∃ a∈S,n a=6
    · exact h
    exfalso
    have hbound := sum_map_le S n (fun _=>5) (fun a ha=> by
      have u := hcap a ha
      have e : n a≠6 := fun hh=>h ⟨a,ha,hh⟩
      omega)
    rw [sum_map_const,hS4] at hbound
    omega
  obtain ⟨a,ha,ha6⟩ := hx6
  obtain ⟨W,hWN,hW4,hWS,hW⟩ := group_support_of_four hH ht hm h8 hS hS4 h7 ha (by change 4≤n a; omega)
  obtain ⟨U,hUN,hU7,hUR,hRU,hFixed⟩ :=
    first_group_fixed hH hWN hW4 hWS h7 hW ha ha6
  let A := groupCodes H S U
  have hG (b : Nat) (hb : b∈S) (hn : 4≤n b) :
      ∃ F∈fulls, F.Nodup ∧ F.length=6 ∧ A b ⊆ F := by
    obtain ⟨Q,hQN,hQ4,hQS,hQ⟩ := group_support_of_four hH ht hm h8 hS hS4 h7 hb hn
    exact support_code_full hH hU7 hQ4 hQN (fun _ hz=>hRU (hQS hz)) hQ
  have hAL (b : Nat) : (A b).length=n b := codes_length _ _ _ _
  have hAF (b : Nat) (hb : b∈S) (hB : n b=6) : ∃ F∈fulls, F ⊆ A b := by
    obtain ⟨F,hF,_,hF6,hFS⟩ := hG b hb (by omega)
    refine ⟨F,hF,subset_of_nodup_eq_length (group_codes_nodup hH hU7 hRU hb) hFS ?_⟩
    rw [hAL,hB,hF6]
  have hAN (b : Nat) (hb : b∈S) (hB : 5≤n b) : ∃ N∈nears,N ⊆ A b := by
    by_cases h6 : n b=6
    · obtain ⟨F,hF,hSUB⟩ := hAF b hb h6
      have hNone : ([] : List Nat)∉fulls := by decide +kernel
      have hFF : F ≠ [] := fun h=>hNone (h ▸ hF)
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil F hFF
      exact ⟨_,normalized_near_mem hF hi,fun v hv=>hSUB (List.mem_of_mem_erase hv)⟩
    · have hi5 : (A b).length=5 := by rw [hAL]; have h := hcap b hb; omega
      obtain ⟨F,hF,hFN,hF6,hSUB⟩ := hG b hb (by omega)
      obtain ⟨P,hP,_,hPS⟩ := near_equiv_of_five (group_codes_nodup hH hU7 hRU hb) hi5 hF hF6 hFN hSUB
      exact ⟨P,hP,hPS⟩
  have hDis (x y : Nat) (hx : x∈S) (hy : y∈S) (hxy : x≠y)
      (F G : List Nat) (hF : F ⊆ A x) (hG : G ⊆ A y) :
      disj F G=true := by
    apply List.all_eq_true.mpr
    intro v hv
    exact decide_eq_true (fun hvG=>group_codes_disj hH hS hU7 hRU hx hy hxy v (hF hv) (hG hvG))
  let T := S.erase a
  have hT3 : T.length=3 := by change (S.erase a).length=3; rw [List.length_erase_of_mem ha,hS4]
  have hT (x : Nat) (hx : x∈T) : x≠a ∧ x∈S := (packed_nodup hS).mem_erase_iff.mp hx
  have hTN : T.Nodup := (packed_nodup hS).erase a
  have hTCount : 15≤(T.map n).sum := by
    have h := perm_nat_sum ((List.perm_cons_erase ha).map n)
    change (S.map n).sum = ((a::T).map n).sum at h
    rw [List.map_cons,List.sum_cons,ha6] at h
    omega
  by_cases hSecond : ∃ b∈T,n b=6
  · obtain ⟨b,hb,hb6⟩ := hSecond
    let V := T.erase b
    have hV : V.length=2 := by change (T.erase b).length=2; rw [List.length_erase_of_mem hb,hT3]
    have hVsum : 9≤(V.map n).sum := by
      have h := perm_nat_sum ((List.perm_cons_erase hb).map n)
      change (T.map n).sum = ((b::V).map n).sum at h
      rw [List.map_cons,List.sum_cons,hb6] at h
      omega
    have hThird : ∃ c∈V,5≤n c := by
      by_cases hThird : ∃ c∈V,5≤n c
      · exact hThird
      exfalso
      have hu := sum_map_le V n (fun _=>4)
        (fun c hc=>by have h : ¬5≤n c := fun hh=>hThird ⟨c,hc,hh⟩; omega)
      rw [sum_map_const,hV] at hu
      omega
    obtain ⟨c,hc,hc5⟩ := hThird
    have ⟨hcb,hcT⟩ := hTN.mem_erase_iff.mp hc
    obtain ⟨F,hF,hFS⟩ := hAF b (hT _ hb).2 hb6
    obtain ⟨P,hP,hPS⟩ := hAN c (hT _ hcT).2 hc5
    exact any_two_full_one_near_contradiction hF hP
      (hDis a b ha (hT _ hb).2 (Ne.symm (hT _ hb).1) _ _ hFixed hFS)
      (hDis a c ha (hT _ hcT).2 (Ne.symm (hT _ hcT).1) _ _ hFixed hPS)
      (hDis b c (hT _ hb).2 (hT _ hcT).2 (Ne.symm hcb) _ _ hFS hPS)
  · have h5 : ∀ b∈T,n b≤5 := fun b hb=>by
      have hu := hcap b (hT _ hb).2
      have hn : n b≠6 := fun hh=>hSecond ⟨b,hb,hh⟩
      omega
    have hThree : ∃ b c d, T=[b,c,d] := by
      cases hEq : T with
      | nil => simp [hEq] at hT3
      | cons b R =>
        have hR : R.length=2 := by simpa [hEq] using hT3
        obtain ⟨c,d,rfl⟩ := length_two_as_pair R hR
        exact ⟨b,c,d,rfl⟩
    obtain ⟨b,c,d,hEq⟩ := hThree
    have hb : b∈T := by rw [hEq]; simp
    have hc : c∈T := by rw [hEq]; simp
    have hd : d∈T := by rw [hEq]; simp
    have hn : ([b,c,d] : List Nat).Nodup := hEq ▸ hTN
    have hbc : b≠c := fun hh=>(List.nodup_cons.mp hn).1 (by simp [hh])
    have hbd : b≠d := fun hh=>(List.nodup_cons.mp hn).1 (by simp [hh])
    have hcd : c≠d := fun hh=>(List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [hh])
    rw [hEq] at hTCount
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hTCount
    have hb5 := h5 _ hb
    have hc5 := h5 _ hc
    have hd5 := h5 _ hd
    obtain ⟨P,hP,hPS⟩ := hAN b (hT _ hb).2 (by omega)
    obtain ⟨Q,hQ,hQS⟩ := hAN c (hT _ hc).2 (by omega)
    obtain ⟨R,hR,hRS⟩ := hAN d (hT _ hd).2 (by omega)
    exact any_three_near_contradiction hP hQ hR
      (hDis a b ha (hT _ hb).2 (Ne.symm (hT _ hb).1) _ _ hFixed hPS)
      (hDis a c ha (hT _ hc).2 (Ne.symm (hT _ hc).1) _ _ hFixed hQS)
      (hDis a d ha (hT _ hd).2 (Ne.symm (hT _ hd).1) _ _ hFixed hRS)
      (hDis b c (hT _ hb).2 (hT _ hc).2 hbc _ _ hPS hQS)
      (hDis b d (hT _ hb).2 (hT _ hd).2 hbd _ _ hPS hRS)
      (hDis c d (hT _ hc).2 (hT _ hd).2 hcd _ _ hQS hRS)

end LoFaroGeometry

theorem flag19_checked {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (hm : H.m=19) : t≤7 := by
  by_cases high : ∃ x∈H.vertices,4≤H.degree x
  · obtain ⟨x,hx,hD⟩ := high
    exact flag19_if_high hH ht hm hx hD
  · have h3 : ∀ x∈H.vertices,H.degree x≤3 := by
      intro x hx
      by_cases h : H.degree x≤3
      · exact h
      · exact False.elim (high ⟨x,hx,by omega⟩)
    exact LoFaroGeometry.low_degree_flag19 hH ht hm h3

theorem flagOK_semantic_without_LoFaro_premise {H : Hypergraph} {t T : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hLower : T≤t) : flagOK T H.m=true := by
  cases hc : flagOK T H.m with
  | true => rfl
  | false =>
    unfold flagOK at hc
    have hcase : (6 ≤ T ∧ 11 ≤ H.m ∧ H.m ≤ 12) ∨
             (7 ≤ T ∧ 13 ≤ H.m ∧ H.m ≤ 15) ∨ (8 ≤ T ∧ 16 ≤ H.m ∧ H.m ≤ 20) := by
      by_cases hC : (6 ≤ T ∧ 11 ≤ H.m ∧ H.m ≤ 12) ∨
          (7 ≤ T ∧ 13 ≤ H.m ∧ H.m ≤ 15) ∨ (8 ≤ T ∧ 16 ≤ H.m ∧ H.m ≤ 20)
      · exact hC
      · rw [decide_eq_false hC] at hc
        contradiction
    rcases hcase with h|h|h
    · have := flag11_12_true hH ht h.2
      omega
    · have := flag13_14_15_true hH ht h.2
      omega
    · by_cases hh : H.m≤18
      · have := flag16_17_18_true hH ht ⟨h.2.1,hh⟩
        omega
      · by_cases h19 : H.m=19
        · have := flag19_checked hH ht h19
          omega
        · have := flag20 hH ht (by omega)
          omega

#print axioms quad_upper_from_outside_point
#print axioms quad_concurrent20_impossible
#print axioms quad_squares_when_meeting
#print axioms flag20
theorem checkLocal_semantic_without_LoFaro_premise {H : Hypergraph} {t T : Nat}
    (hH : H.Valid) (ht : H.Tau t) (hLower : T≤t) (hT : 1≤T) :
    checkLocal T H.m H.maxDegree H.n=true := by
  unfold checkLocal
  simp only [Bool.and_eq_true]
  exact ⟨⟨cheap_semantic hH ht hLower hT,flagOK_semantic_without_LoFaro_premise hH ht hLower⟩,
    histogram_of_actual_degrees hH (maxDegree_pos_of_tau_pos hH ht (by omega : 0<t))⟩

/-- All scalar residual predicates follow from actual linear-intersecting
    9-uniform geometry, including the checked m=19 branch. -/
theorem residual_admissibility_without_LoFaro_premise :
    ResidualAdmissibility := by
  intro H t T
  induction T generalizing H t with
  | zero => intro _ _ _; rfl
  | succ T ih =>
    cases T with
    | zero =>
      intro hH ht hLower
      exact checkLocal_semantic_without_LoFaro_premise hH ht hLower (Nat.le_refl 1)
    | succ k =>
      intro hH ht hLower
      have hD := maxDegree_pos_of_tau_pos hH ht (by omega : 0<t)
      obtain ⟨x,hx,hEq⟩ := max_degree_attained hD
      let K := H.delete x
      have hK : K.Valid := delete_valid hH x
      obtain ⟨u,hu⟩ := exists_tau hK
      have huB := tau_lift_minus_one hH ht hu hx
      have hs : k+1≤u := by omega
      have hNewD := maxDegree_pos_of_tau_pos hK hu (by omega : 0<u)
      have hDle := maxDegree_after_delete_le hH x
      change K.maxDegree ≤ H.maxDegree at hDle
      obtain ⟨hn,hm⟩ := delete_sizes H x hx
      change K.n=H.n-1 at hn
      change K.m+H.degree x=H.m at hm
      rw [hEq] at hm
      have hm' : K.m=H.m-H.maxDegree := by omega
      simp only [residual,Bool.and_eq_true,List.any_eq_true]
      refine ⟨checkLocal_semantic_without_LoFaro_premise hH ht hLower (by omega),
        K.maxDegree-1,List.mem_range.mpr (by omega),?_⟩
      have r := ih K u hK hu hs
      rwa [hm',hn,show K.maxDegree=K.maxDegree-1+1 by omega] at r


theorem coefficient_from_four_cells_no_LoFaro_premise
    (hScalar : FourCellCertificate) (hCells : ActiveCellExclusions)
    (H : Hypergraph) (t : Nat) (hH : H.Valid) (ht : H.Tau t) :
    10*t≤H.n+H.m :=
  coefficient_of_active_cells hScalar residual_admissibility_without_LoFaro_premise hCells H t hH ht

#print axioms flag19_checked
#print axioms residual_admissibility_without_LoFaro_premise
#print axioms coefficient_from_four_cells_no_LoFaro_premise

#print axioms LoFaroGeometry.low_degree_flag19
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry

theorem original_m25_degrees {H : Hypergraph} (hv : H.Valid) (hA : H.Active)
    (ht : H.Tau 9) (hm : H.m=25) (hD : H.maxDegree=4) :
    degreeCountOn H H.vertices 1=0 ∧
    (H.n=63 → degreeCountOn H H.vertices 2=3 ∧
      degreeCountOn H H.vertices 3=21 ∧ degreeCountOn H H.vertices 4=39) ∧
    (H.n=64 → degreeCountOn H H.vertices 2=9 ∧
      degreeCountOn H H.vertices 3=13 ∧ degreeCountOn H H.vertices 4=42) := by
  have hb : ∀ x∈H.vertices, 1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    exact ⟨hA x hx,by have hh := degree_le_maxDegree H hx; omega⟩
  have hOne : degreeCountOn H H.vertices 1=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ hx
    exact no_degree_one_of_tau_nine hv ht (decide_eq_true_eq.mp hx)
  have hFive : degreeCountOn H H.vertices 5=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx he
    have hd := degree_le_maxDegree H hx
    have heq : H.degree x=5 := decide_eq_true_eq.mp he
    omega
  have h0 := degree_weight_1_to_5 H H.vertices (fun _=>1) hb
  have h1 := degree_weight_1_to_5 H H.vertices (fun x=>x) hb
  have h2 := degree_weight_1_to_5 H H.vertices (fun x=>x*x) hb
  rw [sum_map_const,Nat.mul_one,hOne,hFive] at h0
  change H.n = _ at h0
  rw [global_degree_sum hv,hm,hOne,hFive] at h1
  rw [global_degree_square_sum hv,hm,hOne,hFive] at h2
  exact ⟨hOne,fun _=>⟨by omega,by omega,by omega⟩,fun _=>⟨by omega,by omega,by omega⟩⟩

theorem original_m25_on_label {H : Hypergraph} (hv : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hD : H.maxDegree=4) {e : List Nat} (he : e∈H.edges) :
    2*degreeCountOn H e 2+degreeCountOn H e 3=3 ∧
    (degreeCountOn H e 2=0 ∨ degreeCountOn H e 2=1) := by
  have hb : ∀ x∈e, 1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    have hp : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hh := degree_le_maxDegree H ((hv.2.2.1 e he).2.2 hx)
    omega
  have hOne : degreeCountOn H e 1=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ hx
    exact no_degree_one_of_tau_nine hv ht (decide_eq_true_eq.mp hx)
  have hFive : degreeCountOn H e 5=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx he'
    have hUp := degree_le_maxDegree H ((hv.2.2.1 e he).2.2 hx)
    have heq : H.degree x=5 := decide_eq_true_eq.mp he'
    omega
  have h0 := degree_weight_1_to_5 H e (fun _=>1) hb
  have h1 := degree_weight_1_to_5 H e (fun x=>x) hb
  rw [sum_map_const,Nat.mul_one,(hv.2.2.1 e he).2.1,hOne,hFive] at h0
  rw [degree_sum_on_edge hv he,hm,hOne,hFive] at h1
  omega

def QuadPacking (H : Hypergraph) (Q : List Nat) : Prop :=
  (∀ x∈Q,x∈H.vertices ∧ H.degree x=4) ∧ Q.Pairwise (StarsDisjoint H)

def NoFourQuadPacking (H : Hypergraph) : Prop :=
  ∀ Q : List Nat, Q.length=4 → QuadPacking H Q → False

private theorem quad_clear_count {H : Hypergraph} (hv : H.Valid) {Q : List Nat} (hQ : QuadPacking H Q) :
    (clear H Q).m+4*Q.length=H.m := by
  induction Q generalizing H with
  | nil => simp [clear]
  | cons a Q ih =>
    have ha := hQ.1 a (by simp)
    obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp hQ.2
    have hQR : QuadPacking (H.delete a) Q := by
      refine ⟨?_,hrest.imp (fun hd e he=>hd e (List.mem_filter.mp he).1)⟩
      intro b hb
      have h := hQ.1 b (by simp [hb])
      have hn : b≠a := by
        intro he
        subst b
        have hp : 0<H.degree a := by rw [ha.2]; decide
        obtain ⟨e,he,haE⟩ := List.countP_pos_iff.mp hp
        have hMem := decide_eq_true_eq.mp haE
        exact hfirst a hb e he hMem hMem
      exact ⟨hv.1.mem_erase_iff.mpr ⟨hn,h.1⟩,(disjoint_stars_keep_degree (hfirst b hb)).trans h.2⟩
    have h₁ := ih (delete_valid hv a) hQR
    have h₂ := (delete_sizes H a ha.1).2
    rw [ha.2] at h₂
    simp only [clear,List.length_cons]
    omega

private theorem clear_degree_le (H : Hypergraph) (Q : List Nat) (x : Nat) :
    (clear H Q).degree x≤H.degree x := by
  have hh := ((clear_edges_sublist H Q).filter (fun e=>decide (x∈e))).length_le
  simpa only [Hypergraph.degree,List.countP_eq_length_filter] using hh

private theorem clear_without_quads {H : Hypergraph} {Q : List Nat}
    (hD : H.maxDegree=4) (hNo : NoFourQuadPacking H) (hQ : QuadPacking H Q) (hQ3 : Q.length=3) :
    ∀ x∈(clear H Q).vertices,(clear H Q).degree x≤3 := by
  intro x hx
  by_cases hL : (clear H Q).degree x≤3
  · exact hL
  exfalso
  have hxMem := clear_vertices_subset H Q hx
  have hCap := degree_le_maxDegree H hxMem
  have hDle := clear_degree_le H Q x
  have hx4 : H.degree x=4 := by omega
  have hxR4 : (clear H Q).degree x=4 := by omega
  have hStar : (clear H Q).star x=H.star x := by
    have hSUB := (clear_edges_sublist H Q).filter (fun e=>decide (x∈e))
    apply hSUB.eq_of_length
    change ((clear H Q).star x).length=(H.star x).length
    rw [star_len,star_len,hxR4,hx4]
  apply hNo (x::Q) (by simp [hQ3])
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hQ.2⟩⟩
  · intro y hy
    exact (List.mem_cons.mp hy).elim (fun hh=>hh ▸ ⟨hxMem,hx4⟩) (hQ.1 y)
  · intro a ha e he hxe hae
    have hR : e∈(clear H Q).edges :=
      (star_iff.mp (hStar.symm ▸ star_iff.mpr ⟨he,hxe⟩)).1
    exact ((mem_clear_edges H Q e).mp hR).2 a ha hae

private theorem cover_lift_clear {H : Hypergraph} (hv : H.Valid) {t : Nat} (ht : H.Tau t)
    {Q : List Nat} (hQ : Q ⊆ H.vertices) {u : Nat} (hu : (clear H Q).Tau u) :
    t≤u+Q.length := by
  have hL := tau_le_selected_plus_uncovered_pairs hv ht Q hQ
  obtain ⟨T,hT,hLen⟩ := hu.1
  have hS : T ⊆ H.vertices := fun _ hx=>clear_vertices_subset H Q (hT.2.1 hx)
  obtain ⟨L,hLN,hLV,hLL,hLQ,hLT⟩ := list_cover_union H.vertices Q T hQ hT.1 hS
  have hC : H.Covers L := by
    refine ⟨hLN,hLV,?_⟩
    intro e he
    classical
    by_cases h : ∃ x∈Q,x∈e
    · obtain ⟨x,hx,hxe⟩ := h
      exact ⟨x,hLQ hx,hxe⟩
    · have hE : e∈(clear H Q).edges :=
        (mem_clear_edges H Q e).mpr ⟨he,fun x hx hxe=>h ⟨x,hx,hxe⟩⟩
      obtain ⟨x,hx,hxe⟩ := hT.2.2 e hE
      exact ⟨x,hLT hx,hxe⟩
  have hB := ht.2 L hC
  omega

private theorem label_degree_three_residual {H : Hypergraph} (hv : H.Valid) (hm : H.m=13)
    (hD : ∀ x∈H.vertices,H.degree x≤3) {e : List Nat} (he : e∈H.edges) :
    e.countP (fun x=>decide (H.degree x=3))=3+e.countP (fun x=>decide (H.degree x=1)) := by
  have hB : ∀ x∈e,1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    have hp : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hUp := hD x ((hv.2.2.1 e he).2.2 hx)
    omega
  have hg {p : Nat} (hp : 3<p) : degreeCountOn H e p=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx heq
    have hh := hD x ((hv.2.2.1 e he).2.2 hx)
    have hE : H.degree x=p := decide_eq_true_eq.mp heq
    omega
  have h0 := degree_weight_1_to_5 H e (fun _=>1) hB
  have h1 := degree_weight_1_to_5 H e (fun x=>x) hB
  rw [sum_map_const,Nat.mul_one,(hv.2.2.1 e he).2.1,hg (by decide : 3<4),hg (by decide : 3<5)] at h0
  rw [degree_sum_on_edge hv he,hm,hg (by decide : 3<4),hg (by decide : 3<5)] at h1
  change degreeCountOn H e 3 = 3+degreeCountOn H e 1
  omega

/-- Precisely the geometric B50 transfer from the two signed quad
    packing premises. No finite classifier or packing existence asserted. -/
theorem m25_three_quad_residual {H : Hypergraph} (hv : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hD : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q)
    (hQ3 : Q.length=3) (hNo : NoFourQuadPacking H) :
    let K := clear H Q;
    K.Valid ∧ K.m=13 ∧ (∀ x∈K.vertices,K.degree x≤3) ∧
      (∀ e∈K.edges,
        e.countP (fun x=>decide (K.degree x=3))=3+e.countP (fun x=>decide (K.degree x=1))) ∧
      (∀ u,K.Tau u → 6≤u) ∧
      (∀ X : List Nat, X.length=3 → Packed K X → False) := by
  let K := clear H Q
  have hK := clear_valid hv Q
  have hKN := quad_clear_count hv hQ
  have hKm : K.m=13 := by change K.m+4*Q.length=H.m at hKN; omega
  have hKD := clear_without_quads hD hNo hQ hQ3
  have hTau (u : Nat) (hu : K.Tau u) : 6≤u := by
    have hx := cover_lift_clear hv ht (fun x hx=>(hQ.1 x hx).1) hu
    omega
  refine ⟨hK,hKm,hKD,(fun _ he=>label_degree_three_residual hK hKm hKD he),hTau,?_⟩
  intro X hXLen hX
  obtain ⟨u,hu⟩ := exists_tau hK
  have hlB := packed_cover_bound hK hu hX
  have hlE := clear_count hK hX
  have hU := hTau u hu
  omega

#print axioms original_m25_degrees
#print axioms original_m25_on_label
#print axioms m25_three_quad_residual

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry

/-- What the independently checked finite two-Fano classification must
    return in the actual residual edge-label model. No classifier is
    assumed by the standalone lift below. -/
structure FanoTrace (K : Hypergraph) (z : List Nat) (L R : List (List Nat)) : Prop where
  split : K.edges.Perm (z::L++R)
  left_size : L.length=6
  right_size : R.length=6
  side : ∀ x, K.degree x=3 → K.star x ⊆ z::L ∨ K.star x ⊆ z::R
  pair_left : ∀ e∈z::L, ∀ f∈z::L, e≠f → ∃ x,K.degree x=3 ∧ x∈e ∧ x∈f
  pair_right : ∀ e∈z::R, ∀ f∈z::R, e≠f → ∃ x,K.degree x=3 ∧ x∈e ∧ x∈f
  noncentral_degree : ∀ e∈L++R, e.countP (fun x=>decide (K.degree x=3))=3
  central_degree : z.countP (fun x=>decide (K.degree x=3))=6

private def hits (L : List (List Nat)) (x : Nat) : Nat := L.countP (fun e=>decide (x∈e))

private theorem hit_count_of_same_side {K : Hypergraph} (hK : K.Valid) (A : List (List Nat))
    (hN : A.Nodup) (hS : A ⊆ K.edges)
    (hPair : ∀ e∈A, ∀ f∈A, e≠f → ∃ x,K.degree x=3 ∧ x∈e ∧ x∈f)
    {x : Nat} (hD : K.degree x≠3) : hits A x≤1 := by
  by_cases h : hits A x≤1
  · exact h
  exfalso
  let V := A.filter fun e=>decide (x∈e)
  have hn : V.Nodup := List.filter_sublist.nodup hN
  have hLen : 2≤V.length := by
    have hu : 2≤hits A x := by omega
    rwa [hits,List.countP_eq_length_filter] at hu
  have hh : ∃ e∈V, ∃ f∈V, e≠f := by
    cases hV : V with
    | nil => simp [hV] at hLen
    | cons e es =>
      cases es with
      | nil => simp [hV] at hLen
      | cons f fs =>
        have hn2 : (e::f::fs).Nodup := hV ▸ hn
        have hef : e≠f := fun heq=>(List.nodup_cons.mp hn2).1 (by simp [heq])
        exact ⟨e,by simp,f,by simp,hef⟩
  obtain ⟨e,he,f,hf,hef⟩ := hh
  obtain ⟨heA,hxe⟩ := List.mem_filter.mp he
  obtain ⟨hfA,hxf⟩ := List.mem_filter.mp hf
  obtain ⟨y,hyD,hye,hyf⟩ := hPair e heA f hfA hef
  have hxy := at_most_one_common hK (hS heA) (hS hfA) hef
    (decide_eq_true_eq.mp hxe) hye (decide_eq_true_eq.mp hxf) hyf
  exact hD (hxy.symm ▸ hyD)

private theorem hits_eq_zero_of_no_incidence {L : List (List Nat)} {x : Nat}
    (h : ∀ e∈L,x∉e) : hits L x=0 := by
  apply List.countP_eq_zero.mpr
  intro e he H
  exact h e he (decide_eq_true_eq.mp H)

private theorem hits_degrees {K : Hypergraph} {z : List Nat} {L R : List (List Nat)}
    (hF : FanoTrace K z L R) (x : Nat) :
    K.degree x=(if x∈z then 1 else 0)+hits L x+hits R x := by
  unfold Hypergraph.degree
  rw [hF.split.countP_eq]
  by_cases hx : x∈z <;> simp [List.countP_append,hits,hx] <;> omega

private theorem fano_label_separation {K : Hypergraph} (hK : K.Valid)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace K z L R) :
    (∀ e∈L,e∉z::R) ∧ (∀ e∈R,e∉z::L) := by
  have hn : (z::L++R).Nodup := hF.split.nodup_iff.mp hK.2.1
  have hNot := (List.nodup_cons.mp hn).1
  have hSep := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2
  refine ⟨?_,?_⟩
  · intro e hE h
    rcases List.mem_cons.mp h with rfl|hR
    · exact hNot (List.mem_append.mpr (Or.inl hE))
    · exact hSep e hE e hR rfl
  · intro e hE h
    rcases List.mem_cons.mp h with rfl|hL
    · exact hNot (List.mem_append.mpr (Or.inr hE))
    · exact hSep e hL e hE rfl

private theorem fano_sides {K : Hypergraph} (hK : K.Valid)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace K z L R) :
    (z::L).Nodup ∧ (z::R).Nodup ∧ (z::L) ⊆ K.edges ∧ (z::R) ⊆ K.edges := by
  have hn : (z::L++R).Nodup := hF.split.nodup_iff.mp hK.2.1
  have hSubL : (z::L) ⊆ z::L++R := fun e he=>
    (List.mem_cons.mp he).elim (fun h=>h ▸ List.mem_cons_self) (fun h=>List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl h))))
  have hSubR : (z::R) ⊆ z::L++R := fun e he=>
    (List.mem_cons.mp he).elim (fun h=>h ▸ List.mem_cons_self) (fun h=>List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr h))))
  have ⟨hNz,hLR⟩ := List.nodup_cons.mp hn
  have ⟨hNL,hNR,_⟩ := List.nodup_append.mp hLR
  exact ⟨List.nodup_cons.mpr ⟨fun h=>hNz (List.mem_append.mpr (Or.inl h)),hNL⟩,
    List.nodup_cons.mpr ⟨fun h=>hNz (List.mem_append.mpr (Or.inr h)),hNR⟩,
    (fun _ h=>hF.split.mem_iff.mpr (hSubL h)),(fun _ h=>hF.split.mem_iff.mpr (hSubR h))⟩

private def AllowedContacts (l r : Nat) : Prop :=
  (l=0 ∧ r=0) ∨ (l=1 ∧ r=1) ∨ (l=3 ∧ r=0) ∨
  (l=0 ∧ r=3) ∨ (l=2 ∧ r=0) ∨ (l=0 ∧ r=2)

private theorem fano_contact_types {K : Hypergraph} (hK : K.Valid) (hm : K.m=13)
    (hD : ∀ x∈K.vertices,K.degree x≤3)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace K z L R) (x : Nat) :
    AllowedContacts (hits L x) (hits R x) ∧
      ((hits L x=2 ∨ hits R x=2) → x∈z) := by
  have ⟨hNL,hNR,hSL,hSR⟩ := fano_sides hK hF
  have ⟨hNotL,hNotR⟩ := fano_label_separation hK hF
  have hh := hits_degrees hF x
  have hUp : K.degree x≤3 := by
    by_cases hx : x∈K.vertices
    · exact hD x hx
    have he : K.degree x=0 := hits_eq_zero_of_no_incidence (fun e he hxe=>hx ((hK.2.2.1 e he).2.2 hxe))
    omega
  have noOneLeft (hd : K.degree x=1) : hits L x=0 := by
    apply hits_eq_zero_of_no_incidence
    intro e he hxe
    have hEK := hSL (List.mem_cons_of_mem _ he)
    have hL := label_degree_three_residual hK hm hD hEK
    have hN := hF.noncentral_degree e (List.mem_append.mpr (Or.inl he))
    have hpos : 0<e.countP (fun y=>decide (K.degree y=1)) :=
      List.countP_pos_iff.mpr ⟨x,hxe,decide_eq_true hd⟩
    omega
  have noOneRight (hd : K.degree x=1) : hits R x=0 := by
    apply hits_eq_zero_of_no_incidence
    intro e he hxe
    have hEK := hSR (List.mem_cons_of_mem _ he)
    have hL := label_degree_three_residual hK hm hD hEK
    have hN := hF.noncentral_degree e (List.mem_append.mpr (Or.inr he))
    have hpos : 0<e.countP (fun y=>decide (K.degree y=1)) :=
      List.countP_pos_iff.mpr ⟨x,hxe,decide_eq_true hd⟩
    omega
  by_cases h3 : K.degree x=3
  · have hhSide : hits L x=0 ∨ hits R x=0 := by
      rcases hF.side x h3 with h|h
      · exact Or.inr (hits_eq_zero_of_no_incidence (fun e he hxe=>
          hNotR e he (h (star_iff.mpr ⟨hSR (List.mem_cons_of_mem _ he),hxe⟩))))
      · exact Or.inl (hits_eq_zero_of_no_incidence (fun e he hxe=>
          hNotL e he (h (star_iff.mpr ⟨hSL (List.mem_cons_of_mem _ he),hxe⟩))))
    unfold AllowedContacts
    by_cases hz : x∈z
    · simp [hz] at hh
      exact ⟨by omega,fun _=>hz⟩
    · simp [hz] at hh
      exact ⟨by omega,by omega⟩
  · have hL := hit_count_of_same_side hK (z::L) hNL hSL hF.pair_left h3
    have hR := hit_count_of_same_side hK (z::R) hNR hSR hF.pair_right h3
    unfold AllowedContacts
    by_cases h1 : K.degree x=1
    · rw [noOneLeft h1,noOneRight h1]
      exact ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩
    · have hL' : (if x∈z then 1 else 0)+hits L x≤1 := by
        unfold hits at hL ⊢
        by_cases hz : x∈z <;> simpa [hz,Nat.add_comm] using hL
      have hR' : (if x∈z then 1 else 0)+hits R x≤1 := by
        unfold hits at hR ⊢
        by_cases hz : x∈z <;> simpa [hz,Nat.add_comm] using hR
      by_cases hz : x∈z
      · simp [hz] at hh hL' hR'
        omega
      · simp [hz] at hh hL' hR'
        omega

private theorem countP_le_of_imp {E : List Nat} (p q : Nat→Bool)
    (h : ∀ x∈E,p x=true → q x=true) : E.countP p≤E.countP q := by
  have hU := sum_map_le E (fun x=>if p x then 1 else 0) (fun x=>if q x then 1 else 0)
    (fun x hx=>by
      by_cases hp : p x=true
      · simp [hp,h x hx hp]
      · simp [Bool.eq_false_iff.mpr hp])
  rwa [mul_indicator_sum,mul_indicator_sum,Nat.one_mul,Nat.one_mul] at hU

private theorem balanced_contacts_no_two (E : List Nat) (l r : Nat→Nat)
    (ht : ∀ x∈E,AllowedContacts (l x) (r x))
    (hCap : E.countP (fun x=>decide (l x=2 ∨ r x=2))≤1)
    (hBal : (E.map l).sum=(E.map r).sum) :
    ∀ x∈E,l x≠2 ∧ r x≠2 := by
  let L₃ := fun x => decide (l x=3)
  let R₃ := fun x => decide (r x=3)
  let L₂ := fun x => decide (l x=2)
  let R₂ := fun x => decide (r x=2)
  let C := fun x => decide (l x=1)
  have hLeft : ∀ x∈E, l x=(if L₃ x then 3 else 0)+(if L₂ x then 2 else 0)+(if C x then 1 else 0) := by
    intro x hx
    rcases ht x hx with h|h|h|h|h|h <;> simp [L₃,L₂,C,h.1]
  have hRight : ∀ x∈E, r x=(if R₃ x then 3 else 0)+(if R₂ x then 2 else 0)+(if C x then 1 else 0) := by
    intro x hx
    rcases ht x hx with h|h|h|h|h|h <;> simp [R₃,R₂,C,h.1,h.2]
  rw [List.map_congr_left hLeft,List.map_congr_left hRight,sum_map_add,sum_map_add,sum_map_add,
    sum_map_add] at hBal
  simp only [mul_indicator_sum] at hBal
  have hRawEq : E.countP (fun x=>decide (l x=2 ∨ r x=2)) = E.countP L₂+E.countP R₂ := by
    have hLocal : ∀ x∈E, L₂ x=true → R₂ x=false := by
      intro x hx h₁
      have hEq : l x=2 := decide_eq_true_eq.mp h₁
      have ht' := ht x hx
      unfold AllowedContacts at ht'
      have hneq : r x≠2 := by omega
      exact decide_eq_false hneq
    have h := countP_disjoint_or E L₂ R₂ hLocal
    refine Eq.trans ?_ h
    apply List.countP_congr
    intro x _
    simp [L₂,R₂]
  rw [hRawEq] at hCap
  have hb := double_fano_no_central_lift (E.countP L₃) (E.countP R₃) (E.countP L₂) (E.countP R₂) hCap (by omega)
  intro x hx
  constructor
  · intro heq
    exact List.countP_eq_zero.mp hb.1 x hx (decide_eq_true heq)
  · intro heq
    exact List.countP_eq_zero.mp hb.2 x hx (decide_eq_true heq)

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry

private theorem fano_triple_contact_one_side {K : Hypergraph} (hK : K.Valid)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace K z L R) {x : Nat}
    (h3 : K.degree x=3) : hits L x=0 ∨ hits R x=0 := by
  have ⟨_,_,hSL,hSR⟩ := fano_sides hK hF
  have ⟨hNotL,hNotR⟩ := fano_label_separation hK hF
  rcases hF.side x h3 with h|h
  · exact Or.inr (hits_eq_zero_of_no_incidence (fun e he hxe=>
      hNotR e he (h (star_iff.mpr ⟨hSR (List.mem_cons_of_mem _ he),hxe⟩))))
  · exact Or.inl (hits_eq_zero_of_no_incidence (fun e he hxe=>
      hNotL e he (h (star_iff.mpr ⟨hSL (List.mem_cons_of_mem _ he),hxe⟩))))

private theorem exterior_contact_sum {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges ⊆ H.edges) {e : List Nat} (heH : e∈H.edges) (heK : e∉K.edges)
    {L : List (List Nat)} (hL : L ⊆ K.edges) :
    (e.map (hits L)).sum=L.length := by
  have hEqual : ∀ g∈L, e.countP (fun x=>decide (x∈g))=1 := by
    intro g hg
    have hgK := hL hg
    have hgH := hSub hgK
    have hne : e≠g := fun h=>heK (h ▸ hgK)
    rw [List.countP_eq_length_filter]
    exact hH.2.2.2 e heH g hgH hne
  unfold hits
  rw [transpose e L (fun x g=>decide (x∈g)),List.map_congr_left hEqual,sum_map_const,Nat.mul_one]

private theorem exterior_contacts_not_two {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hm : K.m=13) (hD : ∀ x∈K.vertices,K.degree x≤3)
    (hSub : K.edges ⊆ H.edges) {z e : List Nat} (heH : e∈H.edges) (heK : e∉K.edges)
    {L R : List (List Nat)} (hF : FanoTrace K z L R) :
    ∀ x∈e, hits L x≠2 ∧ hits R x≠2 := by
  have ⟨_,_,hSL,hSR⟩ := fano_sides hK hF
  have hHz : z∈H.edges := hSub (hSL (by simp))
  have hne : e≠z := fun h=>heK (h ▸ hSL (by simp))
  have hBalL := exterior_contact_sum hH hSub heH heK (L:=L)
    (fun _ h=>hSL (List.mem_cons_of_mem _ h))
  have hBalR := exterior_contact_sum hH hSub heH heK (L:=R)
    (fun _ h=>hSR (List.mem_cons_of_mem _ h))
  have hCap : e.countP (fun x=>decide (hits L x=2 ∨ hits R x=2))≤1 := by
    have hInc := countP_le_of_imp (E:=e) (fun x=>decide (hits L x=2 ∨ hits R x=2))
      (fun x=>decide (x∈z)) (fun x _ h=>decide_eq_true
        ((fano_contact_types hK hm hD hF x).2 (decide_eq_true_eq.mp h)))
    rw [List.countP_eq_length_filter (p:=fun x=>decide (x∈z)),hH.2.2.2 e heH z hHz hne] at hInc
    exact hInc
  exact balanced_contacts_no_two e _ _ (fun x _=>(fano_contact_types hK hm hD hF x).1)
    hCap (by rw [hBalL,hBalR,hF.left_size,hF.right_size])

private theorem no_exterior_central_triple {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hm : K.m=13) (hD : ∀ x∈K.vertices,K.degree x≤3)
    (hSub : K.edges ⊆ H.edges) {z : List Nat} {L R : List (List Nat)}
    (hF : FanoTrace K z L R) {x : Nat} (hxz : x∈z) (hxD : K.degree x=3) :
    H.degree x=3 := by
  have hInner : K.star x ⊆ H.star x := by
    intro e he
    have h := star_iff.mp he
    exact star_iff.mpr ⟨hSub h.1,h.2⟩
  have hLower := (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).length_le_of_subset hInner
  change (K.star x).length≤(H.star x).length at hLower
  rw [star_len K x,star_len H x,hxD] at hLower
  by_cases hOut : ∃ e∈H.star x,e∉K.edges
  · exfalso
    obtain ⟨e,he,heO⟩ := hOut
    have hNone := exterior_contacts_not_two hH hK hm hD hSub (star_iff.mp he).1 heO hF x
      ((star_iff.mp he).2)
    have hx := hits_degrees hF x
    simp [hxD,hxz] at hx
    have hS := fano_triple_contact_one_side hK hF hxD
    omega
  · have hRev : H.star x ⊆ K.star x := by
      intro e he
      have hE : e∈K.edges := by
        by_cases h : e∈K.edges
        · exact h
        · exact False.elim (hOut ⟨e,he,h⟩)
      exact star_iff.mpr ⟨hE,(star_iff.mp he).2⟩
    have hUpper := (List.filter_sublist.nodup hH.2.1 : (H.star x).Nodup).length_le_of_subset hRev
    change (H.star x).length≤(K.star x).length at hUpper
    rw [star_len H x,star_len K x,hxD] at hUpper
    omega

/-- Physical B50 lift, conditional only on the actual two-Fano
    partition returned by the finite classifier and on the stated
    residual conditions. There is no geometric transfer premise. -/
theorem two_fano_trace_impossible {H K : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hM : H.maxDegree=4) (hK : K.Valid) (hKm : K.m=13)
    (hD : ∀ x∈K.vertices,K.degree x≤3) (hSub : K.edges ⊆ H.edges)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace K z L R) : False := by
  have ⟨_,_,hSL,_⟩ := fano_sides hK hF
  have hzH : z∈H.edges := hSub (hSL (by simp))
  have hOrig := (original_m25_on_label hH ht hm hM hzH).1
  have hCompare := countP_le_of_imp (E:=z) (fun x=>decide (K.degree x=3))
    (fun x=>decide (H.degree x=3)) (fun x hx hh=>decide_eq_true
      (no_exterior_central_triple hH hK hKm hD hSub hF hx (decide_eq_true_eq.mp hh)))
  change z.countP (fun x=>decide (K.degree x=3))≤degreeCountOn H z 3 at hCompare
  rw [hF.central_degree] at hCompare
  omega

theorem m25_three_quad_two_fano_impossible {H : Hypergraph} (hv : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hD : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q)
    (hQ3 : Q.length=3) (hNo : NoFourQuadPacking H)
    {z : List Nat} {L R : List (List Nat)} (hF : FanoTrace (clear H Q) z L R) : False := by
  obtain ⟨hK,hKm,hKD,_,_,_⟩ := m25_three_quad_residual hv ht hm hD hQ hQ3 hNo
  have hSub := (clear_edges_sublist H Q).subset
  exact two_fano_trace_impossible hv ht hm hD hK hKm hKD hSub hF

#print axioms two_fano_trace_impossible
#print axioms m25_three_quad_two_fano_impossible

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common
open LoFaroGeometry

theorem m25_four_quad_residual {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    let K := clear H Q
    K.Valid ∧ K.m=9 ∧ (∀ x, K.degree x≤2) ∧
      (∀ e∈K.edges,
        e.countP (fun x=>decide (K.degree x=1))=1 ∧
        e.countP (fun x=>decide (K.degree x=2))=8) := by
  let K := clear H Q
  have hK : K.Valid := clear_valid hH Q
  have hmK : K.m=9 := by
    have hh := quad_clear_count hH hQ
    change K.m+4*Q.length=H.m at hh
    omega
  obtain ⟨u,hu⟩ := exists_tau hK
  have hL := cover_lift_clear hH ht (fun x hx=>(hQ.1 x hx).1) hu
  have hD (x : Nat) : K.degree x≤2 := by
    by_cases h : K.degree x≤2
    · exact h
    exfalso
    have hPos : 0<K.degree x := by omega
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hPos
    have hxV := (hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)
    have hT := tau_le_delete_pairing hK hu hxV
    omega
  refine ⟨hK,hmK,hD,?_⟩
  intro e he
  have hC : ∀ x∈e,1≤K.degree x ∧ K.degree x≤5 := by
    intro x hx
    exact ⟨List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩,by have h := hD x; omega⟩
  have hz {j : Nat} (hj : 2<j) : degreeCountOn K e j=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ hh
    have h := hD x
    have heq : K.degree x=j := decide_eq_true_eq.mp hh
    omega
  have h₁ := degree_weight_1_to_5 K e (fun _=>1) hC
  have h₂ := degree_weight_1_to_5 K e (fun j=>j) hC
  rw [sum_map_const,Nat.mul_one,(hK.2.2.1 e he).2.1,hz (by decide : 2<3),
    hz (by decide : 2<4),hz (by decide : 2<5)] at h₁
  rw [degree_sum_on_edge hK he,hmK,hz (by decide : 2<3),
    hz (by decide : 2<4),hz (by decide : 2<5)] at h₂
  change degreeCountOn K e 1=1 ∧ degreeCountOn K e 2=8
  omega

def outsideLines (H K : Hypergraph) : List (List Nat) :=
  H.edges.filter (fun e=>decide (e∉K.edges))

def oneHits (K : Hypergraph) (e : List Nat) : Nat :=
  e.countP (fun x=>decide (K.degree x=1))

def twoHits (K : Hypergraph) (e : List Nat) : Nat :=
  e.countP (fun x=>decide (K.degree x=2))

private theorem outside_line_info {H K : Hypergraph} {e : List Nat} :
    e∈outsideLines H K ↔ e∈H.edges ∧ e∉K.edges := by simp [outsideLines]

private theorem outside_lines_length {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges ⊆ H.edges) : K.m+(outsideLines H K).length=H.m := by
  have hNO : (outsideLines H K).Nodup := List.filter_sublist.nodup hH.2.1
  have hN : (K.edges++outsideLines H K).Nodup :=
    List.nodup_append.mpr ⟨hK.2.1,hNO,fun e he f hf hh=>(outside_line_info.mp hf).2 (hh ▸ he)⟩
  have hp : (K.edges++outsideLines H K).Perm H.edges := by
    apply (List.perm_ext_iff_of_nodup hN hH.2.1).mpr
    intro e
    constructor
    · intro he
      exact (List.mem_append.mp he).elim (fun h=>hSub h) (fun h=>(outside_line_info.mp h).1)
    · intro he
      by_cases hE : e∈K.edges
      · exact List.mem_append.mpr (Or.inl hE)
      · exact List.mem_append.mpr (Or.inr (outside_line_info.mpr ⟨he,hE⟩))
  have heq := hp.length_eq
  rw [List.length_append] at heq
  exact heq

theorem exterior_incidence_identity {H K : Hypergraph} (hH : H.Valid) (hSub : K.edges ⊆ H.edges)
    (hD : ∀ x,K.degree x≤2) {e : List Nat} (he : e∈outsideLines H K) :
    oneHits K e + 2*twoHits K e=K.m := by
  have ⟨heH,heK⟩ := outside_line_info.mp he
  have hLocal : ∀ f∈K.edges,e.countP (fun x=>decide (x∈f))=1 := by
    intro f hf
    rw [List.countP_eq_length_filter]
    exact hH.2.2.2 e heH f (hSub hf) (fun hh=>heK (hh ▸ hf))
  have hSum : (e.map K.degree).sum=K.m := by
    unfold Hypergraph.degree
    rw [transpose e K.edges (fun x f=>decide (x∈f)),List.map_congr_left hLocal,sum_map_const,Nat.mul_one]
    rfl
  have hExpanded : ∀ x∈e,K.degree x=(if decide (K.degree x=1) then 1 else 0)+
      (if decide (K.degree x=2) then 2 else 0) := by
    intro x _
    have h := hD x
    have hh : K.degree x=0 ∨ K.degree x=1 ∨ K.degree x=2 := by omega
    rcases hh with hh|hh|hh <;> simp [hh]
  rw [List.map_congr_left hExpanded,sum_map_add,mul_indicator_sum,mul_indicator_sum,Nat.one_mul] at hSum
  exact hSum

private def singletonPts (K : Hypergraph) : List Nat :=
  K.vertices.filter (fun x=>decide (K.degree x=1))

private theorem singleton_pts_iff {K : Hypergraph} (hK : K.Valid) (x : Nat) :
    x∈singletonPts K ↔ K.degree x=1 := by
  constructor
  · intro hx
    exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  · intro hx
    have hp : 0<K.degree x := by rw [hx]; decide
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
    exact List.mem_filter.mpr ⟨(hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe),decide_eq_true hx⟩

private theorem oneHits_recode {K : Hypergraph} (hK : K.Valid) (e : List Nat) :
    oneHits K e=e.countP (fun x=>decide (x∈singletonPts K)) := by
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq,singleton_pts_iff hK]

private theorem residual_singletons_count {K : Hypergraph} (hK : K.Valid)
    (hone : ∀ e∈K.edges,oneHits K e=1) : (singletonPts K).length=K.m := by
  have heq : (K.edges.map (oneHits K)).sum=K.m := by
    rw [List.map_congr_left hone,sum_map_const,Nat.mul_one]; rfl
  let S := singletonPts K
  have hc (e : List Nat) (he : e∈K.edges) :
      oneHits K e = S.countP (fun x=>decide (x∈e)) := by
    have hh := (vertex_filter_perm_edge hK he).countP_eq
      (p:=fun x=>decide (K.degree x=1))
    rw [List.countP_filter] at hh
    change K.vertices.countP _=oneHits K e at hh
    rw [←hh]
    change _ = (K.vertices.filter (fun x=>decide (K.degree x=1))).countP (fun x=>decide (x∈e))
    rw [List.countP_filter]
    apply List.countP_congr
    intro x _
    simp [and_comm]
  rw [List.map_congr_left hc,transpose K.edges S (fun e x=>decide (x∈e))] at heq
  have hS : ∀ x∈S,K.edges.countP (fun e=>decide (x∈e))=1 :=
    fun x hx=>(singleton_pts_iff hK x).mp hx
  rw [List.map_congr_left hS,sum_map_const,Nat.mul_one] at heq
  exact heq

private theorem singleton_exterior_bound {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges ⊆ H.edges) (hD : H.maxDegree=4) {x : Nat} (hx : x∈singletonPts K) :
    (outsideLines H K).countP (fun e=>decide (x∈e))≤3 := by
  have hxD := (singleton_pts_iff hK x).mp hx
  have hp : 0<K.degree x := by rw [hxD]; decide
  obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
  have hxE := decide_eq_true_eq.mp hxe
  have hV := (hH.2.2.1 e (hSub he)).2.2 hxE
  have hCap := degree_le_maxDegree H hV
  let O := (outsideLines H K).filter (fun e=>decide (x∈e))
  have hN : O.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1)
  have hNO : e∉O := fun hh=>(outside_line_info.mp (List.mem_filter.mp hh).1).2 he
  have hFrom : (e::O) ⊆ H.star x := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact star_iff.mpr ⟨hSub he,hxE⟩
    · exact star_iff.mpr ⟨(outside_line_info.mp (List.mem_filter.mp h).1).1,
        decide_eq_true_eq.mp (List.mem_filter.mp h).2⟩
  have hh := (List.nodup_cons.mpr ⟨hNO,hN⟩).length_le_of_subset hFrom
  change (e::O).length≤(H.star x).length at hh
  rw [List.length_cons,star_len] at hh
  rw [List.countP_eq_length_filter]
  change O.length≤3
  omega

theorem four_quad_total_double_hits {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    let K := clear H Q
    59≤((outsideLines H K).map (twoHits K)).sum := by
  let K := clear H Q
  obtain ⟨hK,hKm,hKD,hLoc⟩ := m25_four_quad_residual hH ht hm hQ hQ4
  have hSub : K.edges ⊆ H.edges := (clear_edges_sublist H Q).subset
  have hS9 := residual_singletons_count hK (fun e he=>(hLoc e he).1)
  have ho := outside_lines_length hH hK hSub
  change K.m+(outsideLines H K).length=H.m at ho
  change K.m=9 at hKm
  have hO16 : (outsideLines H K).length=16 := by omega
  let O := outsideLines H K
  let S := singletonPts K
  have hSingleton : (O.map (oneHits K)).sum≤27 := by
    have hc (e : List Nat) (he : e∈O) :
        oneHits K e = S.countP (fun x=>decide (x∈e)) := by
      have hh := (vertex_filter_perm_edge hH (outside_line_info.mp he).1).countP_eq
        (p:=fun x=>decide (K.degree x=1))
      have hSS : S ⊆ H.vertices := by
        intro x hx
        exact clear_vertices_subset H Q (List.mem_filter.mp hx).1
      have hMatch : (H.vertices.filter (fun x=>decide (K.degree x=1))).Perm S := by
        apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hH.1)
          (List.filter_sublist.nodup hK.1)).mpr
        intro x
        constructor
        · intro hx
          exact (singleton_pts_iff hK _).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
        · intro hx
          exact List.mem_filter.mpr ⟨hSS hx,decide_eq_true ((singleton_pts_iff hK _).mp hx)⟩
      rw [←hMatch.countP_eq,List.countP_filter]
      unfold oneHits
      rw [←hh,List.countP_filter]
      apply List.countP_congr
      intro x _
      simp [and_comm]
    rw [List.map_congr_left hc,transpose O S (fun e x=>decide (x∈e))]
    have hB := sum_map_le S (fun x=>O.countP (fun e=>decide (x∈e))) (fun _=>3)
      (fun _ hx=>singleton_exterior_bound hH hK hSub hd hx)
    rw [sum_map_const] at hB
    exact Nat.le_trans hB (by change S.length*3≤27; change S.length=K.m at hS9; omega)
  have heq : (O.map (fun e=>oneHits K e+2*twoHits K e)).sum=(O.map (fun _=>9)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun e he=>(exterior_incidence_identity hH hSub hKD he).trans hKm)
  rw [sum_map_add,sum_map_mul_left,sum_map_const] at heq
  change O.length=16 at hO16
  change 59≤(O.map (twoHits K)).sum
  omega

#print axioms m25_four_quad_residual
#print axioms exterior_incidence_identity
#print axioms four_quad_total_double_hits

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic.RainbowB49

variable {α : Type} [DecidableEq α]

private def meeting (M : Matching α) (g : List α) : Matching α where
  blocks := M.blocks.filter (fun e=>hit g e)
  nodup := List.filter_sublist.nodup M.nodup
  pair := fun e he=>M.pair e (List.mem_filter.mp he).1
  apart := fun e he f hf hne=>M.apart e (List.mem_filter.mp he).1 f (List.mem_filter.mp hf).1 hne

private theorem partition_meeting_avoiding (M : Matching α) (g : List α) :
    M.blocks.length=(meeting M g).blocks.length+(M.avoiding g).blocks.length := by
  have hPart := List.countP_eq_countP_filter_add M.blocks (fun _=>true) (hit g)
  have hTrue (L : List (List α)) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue] at hPart
  exact hPart

private theorem at_least_two_avoid {M : Matching α} (hM : M.blocks.length=4)
    {g : List α} (hg2 : g.length=2) : 2≤(M.avoiding g).blocks.length := by
  have ht := partition_meeting_avoiding M g
  have hs : (meeting M g).blocks.length≤g.length := hit_count_le_size M g
  omega

private theorem no_rainbow_has_exactly_two_avoid {M N D : Matching α} (hM : M.blocks.length=4)
    (hN : N.blocks.length=4) {g : List α} (hg : g∈D.blocks) (h : NoRainbow M N D) :
    (M.avoiding g).blocks.length=2 := by
  have hg2 := (D.pair g hg).1
  have hM2 := at_least_two_avoid hM hg2
  have hN2 := at_least_two_avoid hN hg2
  by_cases ht : (M.avoiding g).blocks.length=2
  · exact ht
  exfalso
  have hn : (N.avoiding g).blocks≠[] := by
    intro hEmpty
    simp [hEmpty] at hN2
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  have hE := Matching.mem_avoiding.mp he
  have he2 := (N.pair e hE.1).1
  obtain ⟨f,hf,hEF⟩ := avoiding_exists (M.avoiding g) (show e.length<(M.avoiding g).blocks.length by omega)
  have hF := Matching.mem_avoiding.mp hf
  exact h f hF.1 e hE.1 g hg hEF.symm hF.2.symm hE.2.symm

omit [DecidableEq α] in
private theorem no_rainbow_swap_first {A B C : Matching α} (h : NoRainbow A B C) :
    NoRainbow B A C :=
  fun f hf e he g hg hfe hfg heg=>h e he f hf g hg hfe.symm heg hfg

omit [DecidableEq α] in
private theorem no_rainbow_rotate_last {A B C : Matching α} (h : NoRainbow A B C) :
    NoRainbow C A B :=
  fun g hg e he f hf hge hgf hef=>h e he f hf g hg hef hge.symm hgf.symm

private theorem pair_in_support_when_two_avoid {M : Matching α} (hM : M.blocks.length=4)
    {g : List α} (hg2 : g.length=2) (hAvoid : (M.avoiding g).blocks.length=2) :
    g ⊆ M.support := by
  have hP := partition_meeting_avoiding M g
  have hL : g.length≤(meeting M g).blocks.length := by omega
  have hSub : (meeting M g).support ⊆ M.support := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := support_mem.mp hx
    exact support_mem.mpr ⟨e,(List.mem_filter.mp he).1,hxe⟩
  exact fun x hx=>hSub (force_support (meeting M g) g hL
    (fun _ he=>(List.mem_filter.mp he).2) hx)

/-- Three separate four-edge matchings and one nonempty separate matching
    cannot avoid rainbow 3-matchings in all four triples of colors. -/
theorem three_size_four_one_nonempty_rainbow (A B C D : Matching α)
    (hA : A.blocks.length=4) (hB : B.blocks.length=4) (hC : C.blocks.length=4)
    (hD : D.blocks≠[])
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D)
    (hABC : NoRainbow A B C) (hABD : NoRainbow A B D)
    (hACD : NoRainbow A C D) (hBCD : NoRainbow B C D) : False := by
  have hAC := support_subset_of_noRainbow hABC hB hC
  have hAB := support_subset_of_noRainbow hABC.swap_tail hC hB
  have rel (M : Matching α) (hM : M.blocks.length=4) : M.support.length=8 := by
    rw [M.support_length,hM]
  have hBA : B.support ⊆ A.support := reverse_subset_same_length A.support_nodup hAB
    ((rel A hA).trans (rel B hB).symm)
  have hCA : C.support ⊆ A.support := reverse_subset_same_length A.support_nodup hAC
    ((rel A hA).trans (rel C hC).symm)
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ hD
  have hg2 := (D.pair g hg).1
  have hgA := no_rainbow_has_exactly_two_avoid hA hB hg hABD
  have hgB := no_rainbow_has_exactly_two_avoid hB hC hg hBCD
  have hgC := no_rainbow_has_exactly_two_avoid hC hA hg (no_rainbow_swap_first hACD)
  have hgSupp := pair_in_support_when_two_avoid hA hg2 hgA
  let W := (A.avoiding g).support
  have hWA : W ⊆ (A.avoiding g).support := fun _ h=>h
  have hWB : W ⊆ (B.avoiding g).support := avoiding_support_subset (no_rainbow_rotate_last hABD) hg hgB
  have hWC : W ⊆ (C.avoiding g).support := avoiding_support_subset (no_rainbow_rotate_last hACD) hg hgC
  have hWN : W.Nodup := (A.avoiding g).support_nodup
  have hW4 : W.length=4 := by
    change (A.avoiding g).support.length=4
    rw [Matching.support_length,hgA]
  obtain ⟨x,y,hxy,hgXY⟩ := pair_endpoints hg2 (D.pair g hg).2
  have hx : x∈g := by simp [hgXY]
  have hy : y∈g := by simp [hgXY]
  have hnW : ∀ z∈g,z∉W := by
    intro z hz hW
    obtain ⟨e,he,hze⟩ := support_mem.mp hW
    exact (Matching.mem_avoiding.mp he).2 z hz hze
  have hWsub : W ⊆ A.support := by
    intro z hz
    obtain ⟨e,he,hze⟩ := support_mem.mp hz
    exact support_mem.mpr ⟨e,(Matching.mem_avoiding.mp he).1,hze⟩
  obtain ⟨a,ha,hax,hay,haW,haE⟩ := choose_partner_off_avoiding had.symm hg hxy hx hy (hgSupp hx) hWA
  obtain ⟨b,hb,hbx,hby,hbW,hbE⟩ := choose_partner_off_avoiding hbd.symm hg hxy hx hy (hAB (hgSupp hx)) hWB
  obtain ⟨c,hc,hcx,hcy,hcW,hcE⟩ := choose_partner_off_avoiding hcd.symm hg hxy hx hy (hAC (hgSupp hx)) hWC
  have hab' := pair_no_shared_partner hab hax haE hbE
  have hac' := pair_no_shared_partner hac hax haE hcE
  have hbc' := pair_no_shared_partner hbc hbx hbE hcE
  let S := [x,y,a,b,c]
  have hSN : S.Nodup := by
    simp [S,hxy,Ne.symm hax,Ne.symm hay,Ne.symm hbx,Ne.symm hby,Ne.symm hcx,Ne.symm hcy,hab',hac',hbc']
  have hNo : ∀ t∈S,t∉W := by
    intro z hz
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact hnW _ hx
    · exact hnW _ hy
    · exact haW
    · exact hbW
    · exact hcW
  have hSSub : S ⊆ A.support := by
    intro z hz
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact hgSupp hx
    · exact hgSupp hy
    · exact ha
    · exact hBA hb
    · exact hCA hc
  have hNN : (S++W).Nodup := List.nodup_append.mpr
    ⟨hSN,hWN,fun u hu v hv hh=>hNo u hu (hh ▸ hv)⟩
  have hN := hNN.length_le_of_subset (l₂:=A.support) (fun _ hxy=>
    (List.mem_append.mp hxy).elim (fun h=>hSSub h) (fun h=>hWsub h))
  rw [List.length_append,hW4,rel A hA] at hN
  have hS5 : S.length=5 := rfl
  omega

#print axioms three_size_four_one_nonempty_rainbow

end ShanRankNineArithmetic.RainbowB49

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry RainbowB49

private theorem quad_packing_nodup {H : Hypergraph} {Q : List Nat} (hQ : QuadPacking H Q) : Q.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply hQ.2.imp_of_mem
  intro x y hx _ hD heq
  subst y
  have hPos : 0<H.degree x := by rw [(hQ.1 x hx).2]; decide
  obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hPos
  exact hD e he (decide_eq_true_eq.mp hxe) (decide_eq_true_eq.mp hxe)

private theorem quad_packing_disjoint {H : Hypergraph} {Q : List Nat} (hQ : QuadPacking H Q)
    {x y : Nat} (hx : x∈Q) (hy : y∈Q) (hne : x≠y) : StarsDisjoint H x y := by
  have hN := quad_packing_nodup hQ
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hy
  have hij : i≠j := fun heq=>hne (hei.symm.trans (((hN.getElem_inj).mpr heq).trans hej))
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · simpa only [hei,hej] using List.pairwise_iff_getElem.mp hQ.2 i j hi hj h
  · exact disj_symm (show StarsDisjoint H y x by
      simpa only [hei,hej] using List.pairwise_iff_getElem.mp hQ.2 j i hj hi h)

private theorem quad_packing_stars_perm_outside {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} (hQ : QuadPacking H Q) :
    (Q.flatMap H.star).Perm (outsideLines H (clear H Q)) := by
  have hND : (Q.flatMap H.star).Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (quad_packing_nodup hQ)
    · exact fun _ _=>List.filter_sublist.nodup hH.2.1
    · intro x hx y hy hn e hex hey
      have hh := quad_packing_disjoint hQ hx hy hn
      exact hh e (star_iff.mp hex).1 (star_iff.mp hex).2 (star_iff.mp hey).2
  have hNO : (outsideLines H (clear H Q)).Nodup := List.filter_sublist.nodup hH.2.1
  apply (List.perm_ext_iff_of_nodup hND hNO).mpr
  intro e
  constructor
  · intro he
    obtain ⟨a,ha,haE⟩ := List.mem_flatMap.mp he
    exact outside_line_info.mpr ⟨(star_iff.mp haE).1,anchor_not_clear ha haE⟩
  · intro he
    obtain ⟨heH,heK⟩ := outside_line_info.mp he
    classical
    by_cases hh : ∃ a∈Q,a∈e
    · obtain ⟨a,ha,haE⟩ := hh
      exact List.mem_flatMap.mpr ⟨a,ha,star_iff.mpr ⟨heH,haE⟩⟩
    · exact False.elim (heK ((mem_clear_edges H Q e).mpr ⟨heH,fun a ha hae=>hh ⟨a,ha,hae⟩⟩))

private def outerPairPts (K : Hypergraph) (e : List Nat) : List Nat :=
  e.filter (fun x=>decide (K.degree x=2))

private theorem outer_point_info {K : Hypergraph} {e : List Nat} {x : Nat} :
    x∈outerPairPts K e ↔ x∈e ∧ K.degree x=2 := by simp [outerPairPts]

private theorem outer_pairs_apart {H K : Hypergraph} (hH : H.Valid) (hSub : K.edges ⊆ H.edges)
    {e : List Nat} (he : e∈outsideLines H K) {x y : Nat}
    (hx : x∈outerPairPts K e) (hy : y∈outerPairPts K e) (hne : x≠y) :
    Disjoint (K.star x) (K.star y) := by
  intro f hfx hfy
  have ⟨heH,heK⟩ := outside_line_info.mp he
  have hF := (star_iff.mp hfx).1
  have hef : e≠f := fun hh=>heK (hh ▸ hF)
  exact hne (at_most_one_common hH heH (hSub hF) hef
    (outer_point_info.mp hx).1 (outer_point_info.mp hy).1 (star_iff.mp hfx).2 (star_iff.mp hfy).2)

private def outerMatching {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges ⊆ H.edges) (e : List Nat) (he : e∈outsideLines H K) : Matching (List Nat) where
  blocks := (outerPairPts K e).map K.star
  nodup := by
    have hN : (outerPairPts K e).Nodup := List.filter_sublist.nodup (hH.2.2.1 e (outside_line_info.mp he).1).1
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hN)
    intro x y hx hy hne heq
    have hLen : 0<(K.star x).length := by rw [star_len,(outer_point_info.mp hx).2]; decide
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ (fun h=>by have hh : (K.star x).length=0 := congrArg List.length h; omega)
    exact outer_pairs_apart hH hSub he hx hy hne f hf (heq ▸ hf)
  pair := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact ⟨by rw [star_len,(outer_point_info.mp hx).2],List.filter_sublist.nodup hK.2.1⟩
  apart := by
    intro f hf g hg hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    exact outer_pairs_apart hH hSub he hx hy (fun h=>hn (congrArg K.star h))

private theorem outer_matching_length {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges ⊆ H.edges) {e : List Nat} (he : e∈outsideLines H K) :
    (outerMatching hH hK hSub e he).blocks.length=twoHits K e := by
  change ((outerPairPts K e).map K.star).length=_
  rw [List.length_map]
  exact List.countP_eq_length_filter.symm

private theorem star_anchor_outer {H : Hypergraph} {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) : e∈outsideLines H (clear H Q) :=
  outside_line_info.mpr ⟨(star_iff.mp he).1,anchor_not_clear ha he⟩

private theorem outer_matching_separated {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hne : e≠f) :
    let hK := clear_valid hH Q
    let hSub := (clear_edges_sublist H Q).subset
    EdgeSeparate (outerMatching hH hK hSub e (star_anchor_outer ha he))
      (outerMatching hH hK hSub f (star_anchor_outer ha hf)) := by
  dsimp only
  intro P hP R hR p q hpp hqp hpr hqr
  by_cases hh : p=q
  · exact hh
  exfalso
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hP
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hR
  have hp := star_iff.mp hpp
  have hq := star_iff.mp hqp
  have hEq := at_most_one_common (clear_valid hH Q) hp.1 hq.1 hh hp.2
    (star_iff.mp hpr).2 hq.2 (star_iff.mp hqr).2
  subst y
  have heI := star_iff.mp he
  have hfI := star_iff.mp hf
  have hEq := at_most_one_common hH heI.1 hfI.1 hne (outer_point_info.mp hx).1 heI.2
    (outer_point_info.mp hy).1 hfI.2
  exact ((mem_clear_edges H Q p).mp hp.1).2 a ha (hEq ▸ hp.2)

private theorem exterior_double_le_four {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges ⊆ H.edges) (hm : K.m=9) (hD : ∀ x,K.degree x≤2)
    {e : List Nat} (he : e∈outsideLines H K) : twoHits K e≤4 := by
  have h := exterior_incidence_identity hH hSub hD he
  omega

private theorem heavy_quad_exists {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    ∃ a∈Q,15≤((H.star a).map (twoHits (clear H Q))).sum := by
  let K := clear H Q
  have h59 := four_quad_total_double_hits hH ht hm hd hQ hQ4
  have hP := perm_nat_sum ((quad_packing_stars_perm_outside hH hQ).map (twoHits K))
  have hSum (U : List Nat) :
      ((U.flatMap H.star).map (twoHits K)).sum =
        (U.map (fun a=>((H.star a).map (twoHits K)).sum)).sum := by
    induction U with
    | nil => rfl
    | cons a U ih => simp [List.sum_append,ih]
  change ((Q.flatMap H.star).map (twoHits K)).sum=((outsideLines H K).map (twoHits K)).sum at hP
  rw [hSum] at hP
  by_cases h : ∃ a∈Q,15≤((H.star a).map (twoHits K)).sum
  · exact h
  exfalso
  have hB := sum_map_le Q (fun a=>((H.star a).map (twoHits K)).sum) (fun _=>14)
    (fun a ha=>by have ht : ¬15≤((H.star a).map (twoHits K)).sum := fun hu=>h ⟨a,ha,hu⟩; omega)
  rw [sum_map_const,hQ4] at hB
  change 59≤((outsideLines H K).map (twoHits K)).sum at h59
  omega

private theorem heavy_quad_order {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    ∃ a∈Q, ∃ e f g d, [e,f,g,d].Perm (H.star a) ∧
      twoHits (clear H Q) e=4 ∧ twoHits (clear H Q) f=4 ∧
      twoHits (clear H Q) g=4 ∧ 1≤twoHits (clear H Q) d := by
  let K := clear H Q
  let n := twoHits K
  obtain ⟨hK,hKm,hKD,_⟩ := m25_four_quad_residual hH ht hm hQ hQ4
  obtain ⟨a,ha,hA⟩ := heavy_quad_exists hH ht hm hd hQ hQ4
  let P := (H.star a).mergeSort (fun e f=>decide (n f≤n e))
  have hP : P.Perm (H.star a) := List.mergeSort_perm _ _
  have hP4 : P.length=4 := by rw [hP.length_eq,star_len,(hQ.1 a ha).2]
  have hSort : P.Pairwise (fun e f=>n f≤n e) := by
    have hh := List.pairwise_mergeSort (le:=fun e f : List Nat=>decide (n f≤n e))
      (fun a b c h₁ h₂=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp h₂) (decide_eq_true_eq.mp h₁)))
      (fun a b=>by rcases Nat.le_total (n a) (n b) with h|h <;> simp [h]) (H.star a)
    simpa using hh
  obtain ⟨e,f,g,d,hE⟩ := ShanLoFaroSevenChecker.quadruple_of_length_four P hP4
  rw [hE] at hP hSort
  have hBound (v : List Nat) (hv : v∈([e,f,g,d] : List (List Nat))) : n v≤4 :=
    exterior_double_le_four hH (clear_edges_sublist H Q).subset hKm hKD
      (star_anchor_outer ha (hP.mem_iff.mp hv))
  have h₁ := hBound e (by simp)
  have h₂ := hBound f (by simp)
  have h₃ := hBound g (by simp)
  have h₄ := hBound d (by simp)
  have h₅ : n f≤n e := (List.pairwise_cons.mp hSort).1 f (by simp)
  have h₆ : n g≤n f := (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).1 g (by simp)
  have h₇ : n d≤n g := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).2).1 d (by simp)
  change 15≤((H.star a).map n).sum at hA
  rw [←perm_nat_sum (hP.map n)] at hA
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hA
  exact ⟨a,ha,e,f,g,d,hP,by change n e=4; omega,by change n f=4; omega,
    by change n g=4; omega,by change 1≤n d; omega⟩

#print axioms heavy_quad_order

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry RainbowB49

private theorem picked_lines_cover_bound {H : Hypergraph} {t : Nat} (hH : H.Valid) (ht : H.Tau t)
    (S : List Nat) (hS : S ⊆ H.vertices) {C : List (List Nat)} (hC : C.Nodup)
    (hCH : C ⊆ H.edges) (hHit : ∀ e∈C,∃ x∈S,x∈e) :
    t≤S.length+((H.m-C.length+1)/2) := by
  have hLen := tau_le_selected_plus_uncovered_pairs hH ht S hS
  have hUN : (H.uncovered S).Nodup := List.filter_sublist.nodup hH.2.1
  have hN : (C++H.uncovered S).Nodup := by
    refine List.nodup_append.mpr ⟨hC,hUN,?_⟩
    intro e he f hf hh
    obtain ⟨x,hx,hxe⟩ := hHit e he
    exact (uncovered_mem.mp hf).2 x hx (hh ▸ hxe)
  have hB := hN.length_le_of_subset (l₂:=H.edges)
    (fun e he=>(List.mem_append.mp he).elim (fun h=>hCH h) (fun h=>(uncovered_mem.mp h).1))
  rw [List.length_append] at hB
  change C.length+(H.uncovered S).length≤H.m at hB
  omega

private theorem quad_erase_packing {H : Hypergraph} {Q : List Nat}
    (hQ : QuadPacking H Q) (a : Nat) : QuadPacking H (Q.erase a) :=
  ⟨fun x hx=>hQ.1 x (List.mem_of_mem_erase hx),List.Pairwise.sublist List.erase_sublist hQ.2⟩

private theorem quad_stars_nodup {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} (hQ : QuadPacking H Q) : (Q.flatMap H.star).Nodup :=
  (quad_packing_stars_perm_outside hH hQ).nodup_iff.mpr (List.filter_sublist.nodup hH.2.1)

private theorem outer_rainbow_forbidden {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=25) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g) :
    let hK := clear_valid hH Q
    let hSub := (clear_edges_sublist H Q).subset
    NoRainbow (outerMatching hH hK hSub e (star_anchor_outer ha he))
      (outerMatching hH hK hSub f (star_anchor_outer ha hf))
      (outerMatching hH hK hSub g (star_anchor_outer ha hg)) := by
  dsimp only
  let K := clear H Q
  intro P hP R hR T hT hPR hPT hRT
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hP
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hR
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hT
  have hX := outer_point_info.mp hx
  have hY := outer_point_info.mp hy
  have hZ := outer_point_info.mp hz
  let S := x::y::z::Q.erase a
  let W := (Q.erase a).flatMap H.star
  let U := [e,f,g] ++ W
  let L := (K.star x++K.star y)++K.star z
  have hS : S ⊆ H.vertices := by
    intro v hv
    change v∈x::y::z::Q.erase a at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|hv
    · exact (hH.2.2.1 e (star_iff.mp he).1).2.2 hX.1
    · exact (hH.2.2.1 f (star_iff.mp hf).1).2.2 hY.1
    · exact (hH.2.2.1 g (star_iff.mp hg).1).2.2 hZ.1
    · exact (hQ.1 v (List.mem_of_mem_erase hv)).1
  have hS6 : S.length=6 := by simp [S,List.length_erase_of_mem ha,hQ4]
  have hW12 : W.length=12 := by
    unfold W
    rw [List.length_flatMap]
    have hs : ∀ b∈Q.erase a,(H.star b).length=4 :=
      fun b hb=>(star_len H b).trans (hQ.1 b (List.mem_of_mem_erase hb)).2
    rw [List.map_congr_left hs,sum_map_const,List.length_erase_of_mem ha,hQ4]
  have hX2 : K.degree x=2 := hX.2
  have hY2 : K.degree y=2 := hY.2
  have hZ2 : K.degree z=2 := hZ.2
  have hL6 : L.length=6 := by simp [L,List.length_append,star_len,hX2,hY2,hZ2]
  have hLSub : L ⊆ K.edges := by
    intro v hv
    simp only [L,List.mem_append] at hv
    rcases hv with (h|h)|h <;> exact (star_iff.mp h).1
  have hOut : ∀ v∈U,v∈H.edges ∧ v∉K.edges := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact outside_line_info.mp (star_anchor_outer ha he)
      · exact outside_line_info.mp (star_anchor_outer ha hf)
      · exact outside_line_info.mp (star_anchor_outer ha hg)
    · obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp h
      exact outside_line_info.mp (star_anchor_outer (List.mem_of_mem_erase hb) hv)
  have hWn : W.Nodup := quad_stars_nodup hH (quad_erase_packing hQ a)
  have hUn : U.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨by simp [hef,heg,hfg],hWn,?_⟩
    intro v hv u hu hh
    subst u
    obtain ⟨b,hb,hvb⟩ := List.mem_flatMap.mp hu
    have hbn : b≠a := ((quad_packing_nodup hQ).mem_erase_iff.mp hb).1
    have hba := quad_packing_disjoint hQ ha (List.mem_of_mem_erase hb) (Ne.symm hbn)
    have hvA : v∈H.star a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    exact hba v (star_iff.mp hvA).1 (star_iff.mp hvA).2 (star_iff.mp hvb).2
  have hLn : L.Nodup := by
    have hs (x : Nat) : (K.star x).Nodup := List.filter_sublist.nodup (clear_valid hH Q).2.1
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨hs x,hs y,?_⟩,hs z,?_⟩
    · intro e he f hf h
      exact hPR e he (h ▸ hf)
    · intro e he f hf h
      rcases List.mem_append.mp he with hx|hy
      · exact hPT e hx (h ▸ hf)
      · exact hRT e hy (h ▸ hf)
  have hC : (U++L).Nodup := List.nodup_append.mpr
    ⟨hUn,hLn,fun e he f hf hh=>(hOut e he).2 (hh ▸ hLSub hf)⟩
  have hCH : U++L ⊆ H.edges := fun e he=> (List.mem_append.mp he).elim
    (fun h=>(hOut e h).1) (fun h=>clear_edges_sublist H Q |>.subset (hLSub h))
  have hHit : ∀ b∈U++L, ∃ v∈S,v∈b := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · rcases List.mem_append.mp hb with hb|hb
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl|rfl|rfl
        · exact ⟨x,by simp [S],hX.1⟩
        · exact ⟨y,by simp [S],hY.1⟩
        · exact ⟨z,by simp [S],hZ.1⟩
      · obtain ⟨v,hv,hV⟩ := List.mem_flatMap.mp hb
        exact ⟨v,by simp [S,hv],(star_iff.mp hV).2⟩
    · simp only [L,List.mem_append] at hb
      rcases hb with (h|h)|h
      · exact ⟨x,by simp [S],(star_iff.mp h).2⟩
      · exact ⟨y,by simp [S],(star_iff.mp h).2⟩
      · exact ⟨z,by simp [S],(star_iff.mp h).2⟩
  have hB := picked_lines_cover_bound hH ht S hS hC hCH hHit
  have hC21 : (U++L).length=21 := by
    simp [U,List.length_append,hW12,hL6]
  omega

theorem no_four_quads_m25 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) : NoFourQuadPacking H := by
  intro Q hQ4 hQ
  let K := clear H Q
  let hK := clear_valid hH Q
  let hSub := (clear_edges_sublist H Q).subset
  obtain ⟨a,ha,e,f,g,d,hP,he4,hf4,hg4,hd1⟩ := heavy_quad_order hH ht hm hd hQ hQ4
  have he : e∈H.star a := hP.mem_iff.mp (by simp)
  have hf : f∈H.star a := hP.mem_iff.mp (by simp)
  have hg : g∈H.star a := hP.mem_iff.mp (by simp)
  have heD : d∈H.star a := hP.mem_iff.mp (by simp)
  have hN : ([e,f,g,d] : List (List Nat)).Nodup := hP.nodup_iff.mpr (List.filter_sublist.nodup hH.2.1)
  have hN₁ := List.nodup_cons.mp hN
  have hN₂ := List.nodup_cons.mp hN₁.2
  have hN₃ := List.nodup_cons.mp hN₂.2
  have hef : e≠f := fun h=>hN₁.1 (by simp [h])
  have heg : e≠g := fun h=>hN₁.1 (by simp [h])
  have hed : e≠d := fun h=>hN₁.1 (by simp [h])
  have hfg : f≠g := fun h=>hN₂.1 (by simp [h])
  have hfd : f≠d := fun h=>hN₂.1 (by simp [h])
  have hgd : g≠d := fun h=>hN₃.1 (by simp [h])
  let A := outerMatching hH hK hSub e (star_anchor_outer ha he)
  let B := outerMatching hH hK hSub f (star_anchor_outer ha hf)
  let C := outerMatching hH hK hSub g (star_anchor_outer ha hg)
  let D := outerMatching hH hK hSub d (star_anchor_outer ha heD)
  have hD : D.blocks≠[] := by
    intro hh
    have h := outer_matching_length hH hK hSub (star_anchor_outer ha heD)
    change D.blocks.length=twoHits K d at h
    rw [hh] at h
    change 1≤twoHits K d at hd1
    simp at h
    omega
  exact three_size_four_one_nonempty_rainbow A B C D
    ((outer_matching_length hH hK hSub (star_anchor_outer ha he)).trans he4)
    ((outer_matching_length hH hK hSub (star_anchor_outer ha hf)).trans hf4)
    ((outer_matching_length hH hK hSub (star_anchor_outer ha hg)).trans hg4) hD
    (outer_matching_separated hH ha he hf hef) (outer_matching_separated hH ha he hg heg)
    (outer_matching_separated hH ha he heD hed) (outer_matching_separated hH ha hf hg hfg)
    (outer_matching_separated hH ha hf heD hfd) (outer_matching_separated hH ha hg heD hgd)
    (outer_rainbow_forbidden hH ht hm hQ hQ4 ha he hf hg hef heg hfg)
    (outer_rainbow_forbidden hH ht hm hQ hQ4 ha he hf heD hef hed hfd)
    (outer_rainbow_forbidden hH ht hm hQ hQ4 ha he hg heD heg hed hgd)
    (outer_rainbow_forbidden hH ht hm hQ hQ4 ha hf hg heD hfg hfd hgd)

#print axioms no_four_quads_m25

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry

private theorem original_m25_quad_degree {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) {e : List Nat} (he : e∈H.edges) :
    qdegree H e=6+degreeCountOn H e 2 := by
  have hB : ∀ x∈e,1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    have hP : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hU := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx)
    omega
  have h₁ : degreeCountOn H e 1=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ hh
    exact no_degree_one_of_tau_nine hH ht (decide_eq_true_eq.mp hh)
  have h₅ : degreeCountOn H e 5=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx hh
    have hD := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx)
    have hEq : H.degree x=5 := decide_eq_true_eq.mp hh
    omega
  have hSum := degree_weight_1_to_5 H e (fun _=>1) hB
  rw [sum_map_const,Nat.mul_one,(hH.2.2.1 e he).2.1,h₁,h₅] at hSum
  have hLocal := (original_m25_on_label hH ht hm hd he).1
  rw [qdegree_symmetric hH he]
  change degreeCountOn H e 4=6+degreeCountOn H e 2
  omega

private theorem quad_degree_at_most_seven {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=25) (hd : H.maxDegree=4) {e : List Nat} (he : e∈H.edges) :
    qdegree H e≤7 := by
  have hQ := original_m25_quad_degree hH ht hm hd he
  have hC := (original_m25_on_label hH ht hm hd he).2
  omega

private def pencilsAt (P : List Nat) (e : List Nat) : List Nat :=
  P.filter (fun x=>decide (x∈e))

private theorem pencil_info {P e : List Nat} {x : Nat} :
    x∈pencilsAt P e ↔ x∈P ∧ x∈e := by simp [pencilsAt]

private theorem intersecting_at_pencil_cap {H : Hypergraph} (hH : H.Valid)
    {P : List Nat} (hPN : P.Nodup)
    (hQuad : ∀ x∈P,H.degree x=4)
    (hMeet : ∀ x∈P, ∀ y∈P, ∃ f∈H.edges,x∈f ∧ y∈f)
    {e : List Nat} (he : e∈H.edges) {x : Nat} (hx : x∈P) (hxe : x∉e) :
    (pencilsAt P e).length≤4 := by
  classical
  let B := pencilsAt P e
  let S := H.star x
  have hPick (y : Nat) (hy : y∈B) : ∃ f∈S,y∈f := by
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (pencil_info.mp hy).1
    exact ⟨f,star_iff.mpr ⟨hf,hxf⟩,hyf⟩
  let chooseLine (y : Nat) : List Nat := if h : y∈B then Classical.choose (hPick y h) else []
  have hSpec (y : Nat) (hy : y∈B) : chooseLine y∈S ∧ y∈chooseLine y := by
    simpa only [chooseLine,dite_eq_left hy] using Classical.choose_spec (hPick y hy)
  have hBN : B.Nodup := List.filter_sublist.nodup hPN
  have hN : (B.map chooseLine).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hBN)
    intro y z hy hz hn heq
    have hyP := hSpec y hy
    have hzP := hSpec z hz
    have hf := star_iff.mp hyP.1
    have hne : e≠chooseLine y := fun h=>hxe (h ▸ hf.2)
    exact hn (at_most_one_common hH he hf.1 hne (pencil_info.mp hy).2 (pencil_info.mp hz).2
      hyP.2 (heq.symm ▸ hzP.2))
  have hBound := hN.length_le_of_subset (l₂:=S) (fun _ h=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (hSpec y hy).1)
  rw [List.length_map] at hBound
  change B.length≤(H.star x).length at hBound
  rwa [star_len,hQuad x hx] at hBound

private def meetingQuadPoints (H : Hypergraph) (P : List Nat) (x : Nat) : List Nat :=
  P.filter (fun y=>H.mixedPoint x y)

private theorem pencil_meeting_count_bound {H : Hypergraph} {P : List Nat}
    (hPN : P.Nodup) {x : Nat} (hx : x∈P) (hx4 : H.degree x=4) (c : Nat)
    (hCap : ∀ e∈H.star x,(pencilsAt P e).length≤c) :
    (meetingQuadPoints H P x).length≤1+4*(c-1) := by
  classical
  let B := meetingQuadPoints H P x
  let S := H.star x
  let F := S.flatMap (fun e=>(pencilsAt P e).erase x)
  have hBN : B.Nodup := List.filter_sublist.nodup hPN
  have hSub : B ⊆ x::F := by
    intro y hy
    by_cases h : y=x
    · exact List.mem_cons.mpr (Or.inl h)
    · obtain ⟨e,he,hxe,hye⟩ := mixedPoint_has_common.mp (List.mem_filter.mp hy).2
      have hyP := (List.mem_filter.mp hy).1
      have hyE : y∈(pencilsAt P e).erase x :=
        (List.mem_erase_of_ne h).mpr (pencil_info.mpr ⟨hyP,hye⟩)
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,star_iff.mpr ⟨he,hxe⟩,hyE⟩))
  have hF : F.length≤4*(c-1) := by
    change (S.flatMap (fun e=>(pencilsAt P e).erase x)).length≤4*(c-1)
    rw [List.length_flatMap]
    have hh := sum_map_le S (fun e=>((pencilsAt P e).erase x).length) (fun _=>c-1)
      (fun e he=>by
        have hp : x∈pencilsAt P e := pencil_info.mpr ⟨hx,(star_iff.mp he).2⟩
        rw [List.length_erase_of_mem hp]
        exact Nat.sub_le_sub_right (hCap e he) 1)
    rw [sum_map_const] at hh
    change ((S.map fun e => ((pencilsAt P e).erase x).length).sum)≤(H.star x).length*(c-1) at hh
    rwa [star_len,hx4] at hh
  have hBound := hBN.length_le_of_subset hSub
  simp only [List.length_cons] at hBound
  change B.length≤1+4*(c-1)
  omega

private theorem concurrent_quads_le_eight {H : Hypergraph} (hH : H.Valid) (hm : H.m=25)
    {P : List Nat} (hPN : P.Nodup) (hQ : ∀ x∈P,H.degree x=4)
    {e : List Nat} (he : e∈H.edges) (hC : ∀ x∈P,x∈e) : P.length≤8 := by
  let F := P.flatMap (fun x=>(H.star x).erase e)
  have hF : F.Nodup := by
    apply flatMap_nodup_of_disjoint P _ hPN
    · exact fun x _=> (List.filter_sublist.nodup hH.2.1 : (H.star x).Nodup).erase e
    · intro x hx y hy hne f hfx hfy
      have ⟨hf,hfe,hxf⟩ := star_wing_info hH hfx
      exact hne (at_most_one_common hH he hf (Ne.symm hfe) (hC x hx) (hC y hy) hxf
        (star_wing_info hH hfy).2.2)
  have hs : F ⊆ H.edges.erase e := by
    intro f hf
    obtain ⟨x,hx,hF⟩ := List.mem_flatMap.mp hf
    obtain ⟨hf,hfe,_⟩ := star_wing_info hH hF
    exact hH.2.1.mem_erase_iff.mpr ⟨hfe,hf⟩
  have hb := hF.length_le_of_subset hs
  rw [List.length_erase_of_mem he] at hb
  change (P.flatMap fun x=>(H.star x).erase e).length≤H.m-1 at hb
  rw [List.length_flatMap] at hb
  have hW (x : Nat) (hx : x∈P) : ((H.star x).erase e).length=3 := by
    rw [List.length_erase_of_mem (star_iff.mpr ⟨he,hC x hx⟩),star_len,hQ x hx]
  rw [List.map_congr_left hW,sum_map_const,hm] at hb
  omega

private theorem intersecting_quad_family_le_thirteen {H : Hypergraph} (hH : H.Valid) (hm : H.m=25)
    {P : List Nat} (hPN : P.Nodup) (hQ : ∀ x∈P,H.degree x=4)
    (hMeet : ∀ x∈P,∀ y∈P,∃ e∈H.edges,x∈e ∧ y∈e) : P.length≤13 := by
  classical
  by_cases hConcurrent : ∃ e∈H.edges,∀ x∈P,x∈e
  · obtain ⟨e,he,hC⟩ := hConcurrent
    exact Nat.le_trans (concurrent_quads_le_eight hH hm hPN hQ he hC) (by decide)
  by_cases hEmpty : P=[]
  · simp [hEmpty]
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hEmpty
  have hCap : ∀ e∈H.star a,(pencilsAt P e).length≤4 := by
    intro e he
    have heH := (star_iff.mp he).1
    have hAvoid : ∃ x∈P,x∉e := by
      by_cases h : ∃ x∈P,x∉e
      · exact h
      · exact False.elim (hConcurrent ⟨e,heH,fun x hx=>by
          by_cases hh : x∈e
          · exact hh
          · exact False.elim (h ⟨x,hx,hh⟩)⟩)
    obtain ⟨x,hx,hxe⟩ := hAvoid
    exact intersecting_at_pencil_cap hH hPN hQ hMeet heH hx hxe
  have h := pencil_meeting_count_bound hPN ha (hQ a ha) 4 hCap
  have hSub : P ⊆ meetingQuadPoints H P a := by
    intro x hx
    exact List.mem_filter.mpr ⟨hx,mixedPoint_has_common.mpr (hMeet a ha x hx)⟩
  exact Nat.le_trans (hPN.length_le_of_subset hSub) (by simpa using h)

private theorem complete_mixed_partition {H : Hypergraph} (P : List Nat) (x : Nat) :
    P.length=(meetingQuadPoints H P x).length+(P.filter (fun y=> !(H.mixedPoint x y))).length := by
  have hp := List.countP_eq_countP_filter_add P (fun _=>true) (H.mixedPoint x)
  have hTrue (L : List Nat) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue] at hp
  exact hp

theorem three_quad_packing_m25 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=25) (hd : H.maxDegree=4)
    (hn : H.n=63 ∨ H.n=64) :
    ∃ Q : List Nat,Q.length=3 ∧ QuadPacking H Q := by
  classical
  let P := quadPoints H
  have hPN : P.Nodup := List.filter_sublist.nodup hH.1
  have hPL : 39≤P.length := by
    have hG := original_m25_degrees hH hA ht hm hd
    change 39≤(H.vertices.filter (fun x=>decide (H.degree x=4))).length
    rw [←List.countP_eq_length_filter]
    change 39≤degreeCountOn H H.vertices 4
    rcases hn with h|h
    · rw [(hG.2.1 h).2.2]; decide
    · rw [(hG.2.2 h).2.2]; decide
  have hPNE : P≠[] := fun hh=>by simp [hh] at hPL
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hPNE
  have hCap (e : List Nat) (he : e∈H.star a) : (pencilsAt P e).length≤7 := by
    change (P.filter (fun y=>decide (y∈e))).length≤7
    rw [←List.countP_eq_length_filter]
    exact quad_degree_at_most_seven hH ht hm hd (star_iff.mp he).1
  have hPa := quad_mem.mp ha
  have hMeetCap := pencil_meeting_count_bound hPN ha hPa.2 7 hCap
  let N := P.filter (fun y=> !(H.mixedPoint a y))
  have hN14 : 14≤N.length := by
    have hp := complete_mixed_partition (H:=H) P a
    change P.length=(meetingQuadPoints H P a).length+N.length at hp
    omega
  have hNest (y : Nat) (hy : y∈N) : y∈P ∧ StarsDisjoint H a y := by
    obtain ⟨hYP,hYN⟩ := List.mem_filter.mp hy
    refine ⟨hYP,?_⟩
    intro e he hae hye
    have hTrue := mixedPoint_has_common.mpr ⟨e,he,hae,hye⟩
    rw [hTrue] at hYN
    contradiction
  have hPair : ∃ b∈N, ∃ c∈N, StarsDisjoint H b c := by
    by_cases hh : ∃ b∈N, ∃ c∈N, StarsDisjoint H b c
    · exact hh
    · exfalso
      have hw : ∀ b∈N,∀ c∈N,∃ e∈H.edges,b∈e ∧ c∈e := by
        intro b hb c hc
        exact not_disjoint_has_common_edge (fun h=>hh ⟨b,hb,c,hc,h⟩)
      have hBound := intersecting_quad_family_le_thirteen hH hm
        (List.filter_sublist.nodup hPN : N.Nodup)
        (fun b hb=>(quad_mem.mp (hNest b hb).1).2) hw
      change N.length≤13 at hBound
      omega
  obtain ⟨b,hb,c,hc,hBC⟩ := hPair
  refine ⟨[a,b,c],rfl,?_⟩
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact hPa
    · exact quad_mem.mp (hNest _ hb).1
    · exact quad_mem.mp (hNest _ hc).1
  · intro x hx
    have heq : x=b ∨ x=c := by simpa using hx
    rcases heq with rfl|rfl
    · exact (hNest _ hb).2
    · exact (hNest _ hc).2
  · intro x hx
    have heq : x=c := by simpa using hx
    subst x
    exact hBC

#print axioms original_m25_quad_degree
#print axioms intersecting_quad_family_le_thirteen
#print axioms three_quad_packing_m25

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B50Common

open LoFaroGeometry

private def edgeOfLabel (K : Hypergraph) (hm : K.m=13) (i : Fin 13) : List Nat :=
  K.edges[i.val]'(by change i.val<K.m; rw [hm]; exact i.isLt)

private theorem edgeOfLabel_mem (K : Hypergraph) (hm : K.m=13) (i : Fin 13) :
    edgeOfLabel K hm i∈K.edges := List.getElem_mem _

private theorem label_edgeOfLabel {K : Hypergraph} (hv : K.Valid) (hm : K.m=13) (i : Fin 13) :
    K.label13 (edgeOfLabel K hm i)=i := by
  apply Fin.ext
  change (K.edges.idxOf (edgeOfLabel K hm i))%13=i.val
  have hi : i.val<K.edges.length := by change i.val<K.m; rw [hm]; exact i.isLt
  have hh : K.edges.idxOf (edgeOfLabel K hm i)=i.val :=
    idxOf_get_of_nodup hv.2.1 hi
  rw [hh,Nat.mod_eq_of_lt i.isLt]

private theorem edgeOfLabel_label {K : Hypergraph} (hv : K.Valid) (hm : K.m=13)
    {e : List Nat} (he : e∈K.edges) : edgeOfLabel K hm (K.label13 e)=e :=
  label13_injective hm (edgeOfLabel_mem K hm _) he (label_edgeOfLabel hv hm _)

private theorem label_member_star {K : Hypergraph} (hm : K.m=13)
    {e : List Nat} (he : e∈K.edges) (x : Nat) :
    K.label13 e∈K.encodedStar x ↔ x∈e := by
  constructor
  · intro hh
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp hh
    have ⟨hfE,hxf⟩ := star_iff.mp hf
    exact (label13_injective hm hfE he heq) ▸ hxf
  · intro hx
    exact List.mem_map.mpr ⟨e,star_iff.mpr ⟨he,hx⟩,rfl⟩

private def allTriplePoints (K : Hypergraph) : List Nat :=
  K.vertices.filter (fun x=>decide (K.degree x=3))

private theorem allTriplePoints_info {K : Hypergraph} {x : Nat} :
    x∈allTriplePoints K ↔ x∈K.vertices ∧ K.degree x=3 := by simp [allTriplePoints]

def tripleFamily13 (K : Hypergraph) : List (List (Fin 13)) :=
  (allTriplePoints K).map K.encodedStar

def TripleLinear13 (F : List (List (Fin 13))) : Prop :=
  ∀ s∈F, ∀ t∈F, s≠t → ∀ a b,a∈s → a∈t → b∈s → b∈t → a=b

def ThreeMatching13 (F : List (List (Fin 13))) : Prop :=
  ∃ s∈F, ∃ t∈F, ∃ u∈F,
    RainbowB49.Disjoint s t ∧ RainbowB49.Disjoint s u ∧ RainbowB49.Disjoint t u

theorem triple_family_nodup {K : Hypergraph} (hv : K.Valid) (hm : K.m=13) :
    (tripleFamily13 K).Nodup :=
  encodedStars_nodup hv hm (List.filter_sublist.nodup hv.1) (fun _ h=>(allTriplePoints_info.mp h).2)

theorem triple_family_three {K : Hypergraph} (hv : K.Valid) (hm : K.m=13) :
    ∀ s∈tripleFamily13 K,s.length=3 ∧ s.Nodup := by
  intro s hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  have hd := (allTriplePoints_info.mp hx).2
  exact ⟨by rw [Hypergraph.encodedStar,List.length_map,star_len,hd],encodedStar_nodup hv hm _⟩

theorem triple_family_linear {K : Hypergraph} (hv : K.Valid) (hm : K.m=13) :
    TripleLinear13 (tripleFamily13 K) := by
  intro s hs t ht hne a b hAs hAt hBs hBt
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  have hxy : x≠y := fun h=>hne (congrArg K.encodedStar h)
  obtain ⟨e,he,ha,hxe,hye⟩ := shared_encoded_label hm hAs hAt
  obtain ⟨f,hf,hb,hxf,hyf⟩ := shared_encoded_label hm hBs hBt
  have hEq := common_edge_unique hv hxy he hf hxe hye hxf hyf
  subst f
  exact ha.symm.trans hb

theorem triple_family_label_degree {K : Hypergraph} (hv : K.Valid) (hm : K.m=13)
    (i : Fin 13) :
    (tripleFamily13 K).countP (fun s=>decide (i∈s)) =
      (edgeOfLabel K hm i).countP (fun x=>decide (K.degree x=3)) := by
  let e := edgeOfLabel K hm i
  have he : e∈K.edges := edgeOfLabel_mem K hm i
  have hi : K.label13 e=i := label_edgeOfLabel hv hm i
  change (tripleFamily13 K).countP (fun s=>decide (i∈s)) = e.countP (fun x=>decide (K.degree x=3))
  rw [←hi]
  unfold tripleFamily13
  rw [List.countP_map]
  change (allTriplePoints K).countP (fun x=>decide (K.label13 e∈K.encodedStar x)) =
    e.countP (fun x=>decide (K.degree x=3))
  have hEq : (allTriplePoints K).countP (fun x=>decide (K.label13 e∈K.encodedStar x)) =
      (allTriplePoints K).countP (fun x=>decide (x∈e)) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq,label_member_star hm he]
  rw [hEq]
  unfold allTriplePoints
  rw [List.countP_filter,← (vertex_filter_perm_edge hv he).countP_eq]
  rw [List.countP_filter]
  apply List.countP_congr
  intro x _
  simp [and_comm]

theorem triple_family_no_three {K : Hypergraph} (hm : K.m=13)
    (hNo : ∀ X : List Nat,X.length=3 → Packed K X → False) :
    ¬ThreeMatching13 (tripleFamily13 K) := by
  rintro ⟨s,hs,t,ht,u,hu,hst,hsu,htu⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  have mk {a b : Nat} (h : RainbowB49.Disjoint (K.encodedStar a) (K.encodedStar b)) :
      StarsDisjoint K a b := by
    intro e he ha hb
    exact h (K.label13 e) ((label_member_star hm he a).mpr ha) ((label_member_star hm he b).mpr hb)
  apply hNo [x,y,z] rfl
  refine ⟨?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> exact allTriplePoints_info.mp (by assumption)
  · exact List.pairwise_cons.mpr
      ⟨fun a ha=>(show a=y ∨ a=z by simpa using ha).elim
        (fun heq=>heq.symm ▸ mk hst) (fun heq=>heq.symm ▸ mk hsu),
        List.pairwise_cons.mpr ⟨fun a ha=>(show a=z by simpa using ha).symm ▸ mk htu,by simp⟩⟩

/-- A certified two-Fano profile of a 13-label triple family. The pair
    and incidence properties are direct checks on the finite output. -/
structure EncodedFano13 (F : List (List (Fin 13))) (z : Fin 13) (L R : List (Fin 13)) : Prop where
  partition_nodup : (z::L++R).Nodup
  left_size : L.length=6
  right_size : R.length=6
  side : ∀ s∈F, s ⊆ z::L ∨ s ⊆ z::R
  pair_left : ∀ a∈z::L, ∀ b∈z::L, a≠b → ∃ s∈F,a∈s ∧ b∈s
  pair_right : ∀ a∈z::R, ∀ b∈z::R, a≠b → ∃ s∈F,a∈s ∧ b∈s
  noncentral_degree : ∀ a∈L++R,F.countP (fun s=>decide (a∈s))=3
  central_degree : F.countP (fun s=>decide (z∈s))=6

def B50FiniteClassifier : Prop :=
  ∀ F : List (List (Fin 13)), F.Nodup →
    (∀ s∈F,s.length=3 ∧ s.Nodup) → TripleLinear13 F →
    (∀ i : Fin 13, 3≤F.countP (fun s=>decide (i∈s))) → ¬ThreeMatching13 F →
    ∃ z L R, EncodedFano13 F z L R

theorem decode_fano_trace {K : Hypergraph} (hv : K.Valid) (hm : K.m=13)
    {z : Fin 13} {L R : List (Fin 13)} (hC : EncodedFano13 (tripleFamily13 K) z L R) :
    FanoTrace K (edgeOfLabel K hm z) (L.map (edgeOfLabel K hm)) (R.map (edgeOfLabel K hm)) := by
  classical
  let E := edgeOfLabel K hm
  have hInj {a b : Fin 13} (h : E a=E b) : a=b := by
    exact (label_edgeOfLabel hv hm a).symm.trans ((congrArg K.label13 h).trans (label_edgeOfLabel hv hm b))
  have hZN : ((z::L++R).map E).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hC.partition_nodup).imp (fun h hh=>h (hInj hh))
  have hSub : ((z::L++R).map E) ⊆ K.edges := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact edgeOfLabel_mem K hm _
  have hLen : ((z::L++R).map E).length=K.edges.length := by
    simp only [List.length_map,List.length_append,List.length_cons,hC.left_size,hC.right_size]
    exact hm.symm
  have hRev := RainbowB49.reverse_subset_same_length hZN hSub hLen
  have hPerm : K.edges.Perm ((z::L++R).map E) :=
    (List.perm_ext_iff_of_nodup hv.2.1 hZN).mpr (fun _=>⟨fun h=>hRev h,fun h=>hSub h⟩)
  have hProof (P : List (Fin 13)) :
      (∀ i∈z::P, ∀ j∈z::P,i≠j → ∃ s∈tripleFamily13 K,i∈s ∧ j∈s) →
      (∀ e∈E z::P.map E, ∀ f∈E z::P.map E,e≠f → ∃ x,K.degree x=3 ∧ x∈e ∧ x∈f) := by
    intro hp e he f hf hef
    change e∈(z::P).map E at he
    change f∈(z::P).map E at hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    obtain ⟨s,hs,his,hjs⟩ := hp i hi j hj (fun hh=>hef (congrArg E hh))
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    have hiL := label_edgeOfLabel hv hm i
    have hjL := label_edgeOfLabel hv hm j
    rw [←hiL] at his
    rw [←hjL] at hjs
    exact ⟨x,(allTriplePoints_info.mp hx).2,
      (label_member_star hm (edgeOfLabel_mem K hm _) x).mp his,
      (label_member_star hm (edgeOfLabel_mem K hm _) x).mp hjs⟩
  refine ⟨by simpa only [List.map_cons,List.map_append] using hPerm,
    by simp [hC.left_size],by simp [hC.right_size],?_,hProof L hC.pair_left,hProof R hC.pair_right,?_,?_⟩
  · intro x hx
    have hxV : x∈K.vertices := by
      have hxP : 0<K.degree x := by rw [hx]; decide
      obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hxP
      exact (hv.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)
    have hs : K.encodedStar x∈tripleFamily13 K :=
      List.mem_map.mpr ⟨x,allTriplePoints_info.mpr ⟨hxV,hx⟩,rfl⟩
    have hMap (P : List (Fin 13)) (hp : K.encodedStar x ⊆ z::P) : K.star x ⊆ E z::P.map E := by
      intro e he
      have hE := (star_iff.mp he).1
      have hi := hp (List.mem_map.mpr ⟨e,he,rfl⟩)
      change e∈(z::P).map E
      exact List.mem_map.mpr ⟨K.label13 e,hi,edgeOfLabel_label hv hm hE⟩
    exact (hC.side _ hs).elim (fun h=>Or.inl (hMap L h)) (fun h=>Or.inr (hMap R h))
  · intro e he
    rw [← List.map_append] at he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact (triple_family_label_degree hv hm i).symm.trans (hC.noncentral_degree i hi)
  · exact (triple_family_label_degree hv hm z).symm.trans hC.central_degree

theorem b50_exclude_from_classifier (hClass : B50FiniteClassifier) {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=25) (hD : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ3 : Q.length=3) (hNo : NoFourQuadPacking H) : False := by
  let K := clear H Q
  obtain ⟨hK,hKm,hKD,hDeg,_,hNoThree⟩ := m25_three_quad_residual hH ht hm hD hQ hQ3 hNo
  have hMin (i : Fin 13) : 3≤(tripleFamily13 K).countP (fun s=>decide (i∈s)) := by
    rw [triple_family_label_degree hK hKm]
    have hh : (edgeOfLabel K hKm i).countP (fun x=>decide (K.degree x=3))=
        3+(edgeOfLabel K hKm i).countP (fun x=>decide (K.degree x=1)) :=
      hDeg _ (edgeOfLabel_mem K hKm i)
    rw [hh]
    omega
  obtain ⟨z,L,R,hC⟩ := hClass (tripleFamily13 K) (triple_family_nodup hK hKm)
    (triple_family_three hK hKm) (triple_family_linear hK hKm) hMin (triple_family_no_three hKm hNoThree)
  exact m25_three_quad_two_fano_impossible hH ht hm hD hQ hQ3 hNo (decode_fano_trace hK hKm hC)

#print axioms decode_fano_trace
#print axioms b50_exclude_from_classifier

end B50Common
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic.B50Common

theorem both_m25_cells_of_classifier (hClass : B50FiniteClassifier) {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (ht : H.Tau 9) (hm : H.m=25) (hd : H.maxDegree=4)
    (hn : H.n=63 ∨ H.n=64) : False := by
  obtain ⟨Q,hnQ,hQ⟩ := three_quad_packing_m25 hH ht hA hm hd hn
  exact b50_exclude_from_classifier hClass hH ht hm hd hQ hnQ
    (no_four_quads_m25 hH ht hm hd)

#print axioms both_m25_cells_of_classifier

end ShanRankNineArithmetic.B50Common

namespace ShanRankNineArithmetic.B50Common
open OML.ShanR9A0.B50

theorem classifier_of_rows (hRows : Rows13Verified) : B50FiniteClassifier := by
  intro F nd h3 lin mnd no3
  obtain ⟨z,L,R,h⟩ := double_fano_of_rows hRows F nd h3 lin mnd no3
  exact ⟨z,L,R,h.partition_nodup,h.left_size,h.right_size,h.side,h.pair_left,
    h.pair_right,h.noncentral_degree,h.central_degree⟩

#print axioms classifier_of_rows
end ShanRankNineArithmetic.B50Common

namespace ShanRankNineArithmetic.B50Common
open OML.ShanR9A0.B50

theorem b50_both_m25_cells_checked {H : Hypergraph}
    (hv : H.Valid) (ha : H.Active) (ht : H.Tau 9) (hm : H.m=25) (hd : H.maxDegree=4)
    (hn : H.n=63 ∨ H.n=64) : False :=
  both_m25_cells_of_classifier (classifier_of_rows (rows13_of_all normalizedNumericReplay))
    hv ha ht hm hd hn

#print axioms b50_both_m25_cells_checked
end ShanRankNineArithmetic.B50Common

namespace ShanRankNineArithmetic
namespace B51Geometry

open LoFaroGeometry B50Common

theorem original_26_4_63_degrees {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hD : H.maxDegree=4) (hn : H.n=63) :
    degreeCountOn H H.vertices 1=0 ∧ degreeCountOn H H.vertices 2=1 ∧
      degreeCountOn H H.vertices 3=16 ∧ degreeCountOn H H.vertices 4=46 := by
  have hb : ∀ x∈H.vertices, 1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    exact ⟨hA x hx,by have hu := degree_le_maxDegree H hx; omega⟩
  have hOne : degreeCountOn H H.vertices 1=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ he
    exact no_degree_one_of_tau_nine hH ht (decide_eq_true_eq.mp he)
  have hFive : degreeCountOn H H.vertices 5=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx he
    have hu := degree_le_maxDegree H hx
    have heq : H.degree x=5 := decide_eq_true_eq.mp he
    omega
  have h0 := degree_weight_1_to_5 H H.vertices (fun _=>1) hb
  have h1 := degree_weight_1_to_5 H H.vertices (fun x=>x) hb
  have h2 := degree_weight_1_to_5 H H.vertices (fun x=>x*x) hb
  rw [sum_map_const,Nat.mul_one,hOne,hFive] at h0
  change H.n = _ at h0
  rw [hn] at h0
  rw [global_degree_sum hH,hm,hOne,hFive] at h1
  rw [global_degree_square_sum hH,hm,hOne,hFive] at h2
  exact ⟨hOne,by omega,by omega,by omega⟩

theorem original_26_quad_on_label {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) {e : List Nat} (he : e∈H.edges) :
    2*degreeCountOn H e 2+degreeCountOn H e 3=2 ∧
    qdegree H e=7+degreeCountOn H e 2 ∧ degreeCountOn H e 2≤1 := by
  have hb : ∀ x∈e,1≤H.degree x ∧ H.degree x≤5 := by
    intro x hx
    have hPos : 0<H.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hUp := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx)
    omega
  have hOne : degreeCountOn H e 1=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ hh
    exact no_degree_one_of_tau_nine hH ht (decide_eq_true_eq.mp hh)
  have hFive : degreeCountOn H e 5=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx he'
    have hUp := degree_le_maxDegree H ((hH.2.2.1 e he).2.2 hx)
    have heq : H.degree x=5 := decide_eq_true_eq.mp he'
    omega
  have h0 := degree_weight_1_to_5 H e (fun _=>1) hb
  have h1 := degree_weight_1_to_5 H e (fun x=>x) hb
  rw [sum_map_const,Nat.mul_one,(hH.2.2.1 e he).2.1,hOne,hFive] at h0
  rw [degree_sum_on_edge hH he,hm,hOne,hFive] at h1
  rw [qdegree_symmetric hH he]
  change 2*degreeCountOn H e 2+degreeCountOn H e 3=2 ∧
    degreeCountOn H e 4=7+degreeCountOn H e 2 ∧ degreeCountOn H e 2≤1
  omega

def smallLoss (H K : Hypergraph) : Nat :=
  H.vertices.countP (fun x=>decide (H.degree x<4 ∧ K.degree x=0))

private theorem clear_vertices_info {H : Hypergraph} (hH : H.Valid) (Q : List Nat) (x : Nat) :
    x∈(clear H Q).vertices ↔ x∈H.vertices ∧ x∉Q := by
  induction Q generalizing H with
  | nil => simp [clear]
  | cons a Q ih =>
    rw [clear,ih (delete_valid hH a)]
    change (x∈H.vertices.erase a ∧ x∉Q) ↔ x∈H.vertices ∧ x∉a::Q
    rw [hH.1.mem_erase_iff]
    simp [and_assoc,and_left_comm]

private theorem clear_vertex_count {H : Hypergraph} (hH : H.Valid) {Q : List Nat}
    (hN : Q.Nodup) (hSub : Q ⊆ H.vertices) : (clear H Q).n+Q.length=H.n := by
  induction Q generalizing H with
  | nil => simp [clear]
  | cons a Q ih =>
    have ha := hSub (by simp : a∈a::Q)
    have hRest : Q ⊆ (H.delete a).vertices := by
      intro x hx
      have hne : x≠a := fun heq=>(List.nodup_cons.mp hN).1 (heq ▸ hx)
      exact hH.1.mem_erase_iff.mpr ⟨hne,hSub (List.mem_cons_of_mem _ hx)⟩
    have hu := ih (delete_valid hH a) (List.nodup_cons.mp hN).2 hRest
    have hD := (delete_sizes H a ha).1
    have hp : 0<H.n := List.length_pos_of_mem ha
    simp only [clear,List.length_cons]
    omega

private theorem nonselected_quad_survives {H : Hypergraph} (hH : H.Valid) {Q : List Nat}
    (hQ3 : Q.length=3) {x : Nat} (hx4 : H.degree x=4) (hxN : x∉Q) :
    0<(clear H Q).degree x := by
  classical
  by_cases hp : 0<(clear H Q).degree x
  · exact hp
  exfalso
  let L := H.star x
  have h4 : L.length=4 := (star_len H x).trans hx4
  have hNoK (e : List Nat) (he : e∈L) : e∉(clear H Q).edges := by
    intro heK
    have h := (star_iff.mp he).2
    exact hp (List.countP_pos_iff.mpr ⟨e,heK,decide_eq_true h⟩)
  have hChoice (e : List Nat) (he : e∈L) : ∃ a∈Q,a∈e := by
    by_cases hh : ∃ a∈Q,a∈e
    · exact hh
    · exact False.elim (hNoK e he ((mem_clear_edges H Q e).mpr ⟨(star_iff.mp he).1,
        fun a ha hE=>hh ⟨a,ha,hE⟩⟩))
  let p (e : List Nat) : Nat := if h : e∈L then Classical.choose (hChoice e h) else 0
  have hSpec (e : List Nat) (he : e∈L) : p e∈Q ∧ p e∈e := by
    simpa only [p,dite_eq_left he] using Classical.choose_spec (hChoice e he)
  have hN : (L.map p).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp
      (List.filter_sublist.nodup hH.2.1 : L.Nodup))
    intro e f he hf hne heq
    have ⟨heH,hxe⟩ := star_iff.mp he
    have ⟨hfH,hxf⟩ := star_iff.mp hf
    have hEq := at_most_one_common hH heH hfH hne hxe (hSpec e he).2 hxf (heq.symm ▸ (hSpec f hf).2)
    exact hxN (hEq.symm ▸ (hSpec e he).1)
  have hBound := hN.length_le_of_subset (l₂:=Q) (fun _ h=>by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (hSpec e he).1)
  rw [List.length_map,h4,hQ3] at hBound
  omega

private theorem small_loss_counts_isolates {H : Hypergraph} (hH : H.Valid) (hD : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ3 : Q.length=3) :
    let K := clear H Q
    K.vertices.countP (fun x=>decide (K.degree x=0))=smallLoss H K := by
  let K := clear H Q
  let P := K.vertices.filter (fun x=>decide (K.degree x=0))
  let R := H.vertices.filter (fun x=>decide (H.degree x<4 ∧ K.degree x=0))
  have hK := clear_valid hH Q
  have hP : P.Nodup := List.filter_sublist.nodup hK.1
  have hR : R.Nodup := List.filter_sublist.nodup hH.1
  have hPerm : P.Perm R := by
    apply (List.perm_ext_iff_of_nodup hP hR).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxV,hxD⟩ := List.mem_filter.mp hx
      have ⟨hxH,hxN⟩ := (clear_vertices_info hH Q x).mp hxV
      have hCap := degree_le_maxDegree H hxH
      have hZero : K.degree x=0 := decide_eq_true_eq.mp hxD
      have hLess : H.degree x<4 := by
        by_cases hp : H.degree x<4
        · exact hp
        · have hEq : H.degree x=4 := by omega
          have hPos := nonselected_quad_survives hH hQ3 hEq hxN
          change 0<K.degree x at hPos
          omega
      exact List.mem_filter.mpr ⟨hxH,decide_eq_true ⟨hLess,hZero⟩⟩
    · intro hx
      obtain ⟨hxH,hh⟩ := List.mem_filter.mp hx
      have ⟨hxLess,hxZero⟩ := decide_eq_true_eq.mp hh
      have hxN : x∉Q := fun heq=>Nat.ne_of_lt hxLess (hQ.1 x heq).2
      exact List.mem_filter.mpr ⟨(clear_vertices_info hH Q x).mpr ⟨hxH,hxN⟩,decide_eq_true hxZero⟩
  change K.vertices.countP (fun x=>decide (K.degree x=0)) =
    H.vertices.countP (fun x=>decide (H.degree x<4 ∧ K.degree x=0))
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact hPerm.length_eq

private theorem residual_label_min_four {K : Hypergraph} (hK : K.Valid) (hm : K.m=14)
    (hD : ∀ x∈K.vertices,K.degree x≤3) {e : List Nat} (he : e∈K.edges) :
    e.countP (fun x=>decide (K.degree x=3))=4+e.countP (fun x=>decide (K.degree x=1)) := by
  have hB : ∀ x∈e,1≤K.degree x ∧ K.degree x≤5 := by
    intro x hx
    have hp : 0<K.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hUp := hD x ((hK.2.2.1 e he).2.2 hx)
    omega
  have hg {p : Nat} (hp : 3<p) : degreeCountOn K e p=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx heq
    have hh := hD x ((hK.2.2.1 e he).2.2 hx)
    have hE : K.degree x=p := decide_eq_true_eq.mp heq
    omega
  have h0 := degree_weight_1_to_5 K e (fun _=>1) hB
  have h1 := degree_weight_1_to_5 K e (fun x=>x) hB
  rw [sum_map_const,Nat.mul_one,(hK.2.2.1 e he).2.1,hg (by decide : 3<4),hg (by decide : 3<5)] at h0
  rw [degree_sum_on_edge hK he,hm,hg (by decide : 3<4),hg (by decide : 3<5)] at h1
  change degreeCountOn K e 3 = 4+degreeCountOn K e 1
  omega

/-- Exact physical dense14 reduction, with the three-quad choice,
    loss bound, and no-four original packing stated as premises. -/
theorem dense14_geometry_of_three_quads {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ3 : Q.length=3) (hNo : NoFourQuadPacking H)
    (hLoss : smallLoss H (clear H Q)≤1) :
    let K := clear H Q
    K.Valid ∧ K.m=14 ∧ (∀ x∈K.vertices,K.degree x≤3) ∧
    degreeCountOn K K.vertices 3+smallLoss H K=25 ∧
    (∀ e∈K.edges,e.countP (fun x=>decide (K.degree x=3))=
      4+e.countP (fun x=>decide (K.degree x=1))) ∧
    (∀ X : List Nat,X.length=4 → Packed K X → False) := by
  let K := clear H Q
  have hK := clear_valid hH Q
  have hKm : K.m=14 := by
    have hh := quad_clear_count hH hQ
    change K.m+4*Q.length=H.m at hh
    omega
  have hKn : K.n=60 := by
    have hh := clear_vertex_count hH (quad_packing_nodup hQ) (fun x hx=>(hQ.1 x hx).1)
    change K.n+Q.length=H.n at hh
    omega
  have hKD := clear_without_quads hd hNo hQ hQ3
  have hFour : degreeCountOn K K.vertices 4=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx he
    have hU : K.degree x≤3 := hKD x hx
    have heq : K.degree x=4 := decide_eq_true_eq.mp he
    omega
  have hMoment := relevant_residual_moment hK (fun x hx=>Nat.le_trans (hKD x hx) (by decide))
  change pairs K.m+activeOrder K=9*K.m+degreeCountOn K K.vertices 3+
    3*degreeCountOn K K.vertices 4 at hMoment
  rw [hKm,hFour] at hMoment
  have hp : pairs 14=91 := by decide
  rw [hp] at hMoment
  have hAc := active_order_add_zero K
  have hIso := small_loss_counts_isolates hH hd hQ hQ3
  change K.vertices.countP (fun x=>decide (K.degree x=0))=smallLoss H K at hIso
  rw [hIso,hKn] at hAc
  have hExact : degreeCountOn K K.vertices 3+smallLoss H K=25 := by omega
  have hDense : 24≤degreeCountOn K K.vertices 3 := by
    change smallLoss H K≤1 at hLoss
    omega
  refine ⟨hK,hKm,hKD,hExact,(fun _ he=>residual_label_min_four hK hKm hKD he),?_⟩
  intro X hX4 hX
  obtain ⟨u,hu⟩ := exists_tau hK
  have hUp := packed_cover_bound hK hu hX
  have hCle := clear_count hK hX
  change (clear K X).m+3*X.length=K.m at hCle
  change u≤X.length+((clear K X).m+1)/2 at hUp
  have hLow := cover_lift_clear hH ht (fun x hx=>(hQ.1 x hx).1) hu
  omega

#print axioms original_26_4_63_degrees
#print axioms original_26_quad_on_label
#print axioms dense14_geometry_of_three_quads

end B51Geometry
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic
namespace B51Geometry

open LoFaroGeometry
open ShanDenseSemantics (Mask Label bit support encodeLabels)

private def label14 (K : Hypergraph) (e : List Nat) : Label :=
  ⟨K.edges.idxOf e % 14,Nat.mod_lt _ (by decide)⟩

private theorem label14_inj {K : Hypergraph} (hm : K.m=14)
    {e f : List Nat} (he : e∈K.edges) (hf : f∈K.edges)
    (h : label14 K e=label14 K f) : e=f := by
  have hI := congrArg Fin.val h
  have he' := List.idxOf_lt_length_iff.mpr he
  have hf' := List.idxOf_lt_length_iff.mpr hf
  change K.edges.idxOf e<K.m at he'
  change K.edges.idxOf f<K.m at hf'
  rw [hm] at he' hf'
  change K.edges.idxOf e%14=K.edges.idxOf f%14 at hI
  rw [Nat.mod_eq_of_lt he',Nat.mod_eq_of_lt hf'] at hI
  exact idxOf_inj_for_mem he hf hI

private theorem label14_surj {K : Hypergraph} (hK : K.Valid) (hm : K.m=14) (i : Label) :
    ∃ e∈K.edges,label14 K e=i := by
  have hi : i.val<K.edges.length := by change i.val<K.m; rw [hm]; exact i.isLt
  refine ⟨K.edges[i.val],List.getElem_mem _,Fin.ext ?_⟩
  change K.edges.idxOf K.edges[i.val]%14=i.val
  rw [idxOf_get_of_nodup hK.2.1 hi,Nat.mod_eq_of_lt i.isLt]

private def starLabels14 (K : Hypergraph) (x : Nat) : List Label :=
  (K.star x).map (label14 K)

private def starMask14 (K : Hypergraph) (x : Nat) : Mask :=
  encodeLabels (starLabels14 K x)

private theorem star_mask_bit {K : Hypergraph} (hm : K.m=14) {x : Nat} {e : List Nat}
    (he : e∈K.edges) : bit (starMask14 K x) (label14 K e) ↔ x∈e := by
  rw [starMask14,ShanDenseSemantics.bit_encodeLabels]
  constructor
  · intro h
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp h
    have ⟨hF,hxF⟩ := star_iff.mp hf
    exact (label14_inj hm hF he heq) ▸ hxF
  · intro hx
    exact List.mem_map.mpr ⟨e,star_iff.mpr ⟨he,hx⟩,rfl⟩

private theorem star_mask_is_triple {K : Hypergraph} (hK : K.Valid) (hm : K.m=14)
    {x : Nat} (hx : K.degree x=3) :
    ShanDenseSemantics.triple (starMask14 K x) := by
  have hN : (starLabels14 K x).Nodup := by
    rw [starLabels14,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp
      (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup))
    intro a b ha hb hn heq
    exact hn (label14_inj hm (star_iff.mp ha).1 (star_iff.mp hb).1 heq)
  have hS : (support (starMask14 K x)).Nodup := by
    unfold support
    exact List.filter_sublist.nodup (List.nodup_finRange 14)
  have hPerm : (support (starMask14 K x)).Perm (starLabels14 K x) :=
    (List.perm_ext_iff_of_nodup hS hN).mpr (fun i=> by
      rw [ShanDenseSemantics.mem_support,starMask14,ShanDenseSemantics.bit_encodeLabels])
  refine ⟨ShanDenseSemantics.encodeLabels_lt _,?_⟩
  rw [hPerm.length_eq,starLabels14,List.length_map,star_len,hx]

def dense14Masks (K : Hypergraph) : List Mask :=
  (K.vertices.filter (fun x=>decide (K.degree x=3))).map (starMask14 K)

private theorem dense14_members {K : Hypergraph} {w : Mask} :
    w∈dense14Masks K ↔ ∃ x∈K.vertices,K.degree x=3 ∧ starMask14 K x=w := by
  simp only [dense14Masks,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨x,⟨hx,hD⟩,heq⟩=>⟨x,hx,hD,heq⟩,fun ⟨x,hx,hD,heq⟩=>⟨x,⟨hx,hD⟩,heq⟩⟩

private theorem masks_double_point_inj {K : Hypergraph} (hK : K.Valid) (hm : K.m=14)
    {x y : Nat} (hx : K.degree x=3) (hM : starMask14 K x=starMask14 K y) : x=y := by
  obtain ⟨e,f,g,hE⟩ := links_have_size3 (
    show DegreeThreePoint K x from
      ⟨by
        obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp (show 0<K.degree x by rw [hx]; decide)
        exact (hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe),hx⟩)
  have he : e∈K.star x := by rw [hE]; simp
  have hf : f∈K.star x := by rw [hE]; simp
  have hN : ([e,f,g] : List (List Nat)).Nodup :=
    hE ▸ (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup)
  have hef : e≠f := fun hh=>(List.nodup_cons.mp hN).1 (by simp [hh])
  have ⟨heK,hxe⟩ := star_iff.mp he
  have ⟨hfK,hxf⟩ := star_iff.mp hf
  have heBit := (star_mask_bit hm heK).mpr hxe
  have hfBit := (star_mask_bit hm hfK).mpr hxf
  rw [hM] at heBit hfBit
  exact at_most_one_common hK heK hfK hef hxe ((star_mask_bit hm heK).mp heBit)
    hxf ((star_mask_bit hm hfK).mp hfBit)

theorem dense14_masks_nodup {K : Hypergraph} (hK : K.Valid) (hm : K.m=14) :
    (dense14Masks K).Nodup := by
  unfold dense14Masks
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp
    (List.filter_sublist.nodup hK.1 :
      (K.vertices.filter (fun x=>decide (K.degree x=3))).Nodup))
  intro x y hx _ hn heq
  exact hn (masks_double_point_inj hK hm (decide_eq_true_eq.mp (List.mem_filter.mp hx).2) heq)

theorem dense14_masks_linear {K : Hypergraph} (hK : K.Valid) (hm : K.m=14) :
    ShanDenseSemantics.Linear (dense14Masks K) := by
  intro p hp q hq hne i j hpi hqi hpj hqj
  obtain ⟨x,_,_,rfl⟩ := dense14_members.mp hp
  obtain ⟨y,_,_,rfl⟩ := dense14_members.mp hq
  have hxy : x≠y := fun h=>hne (congrArg (starMask14 K) h)
  obtain ⟨e,he,rfl⟩ := label14_surj hK hm i
  obtain ⟨f,hf,rfl⟩ := label14_surj hK hm j
  have heq := common_edge_unique hK hxy he hf
    ((star_mask_bit hm he).mp hpi) ((star_mask_bit hm he).mp hqi)
    ((star_mask_bit hm hf).mp hpj) ((star_mask_bit hm hf).mp hqj)
  rw [heq]

private theorem dense14_mask_degree_exact {K : Hypergraph} (hK : K.Valid) (hm : K.m=14)
    {e : List Nat} (he : e∈K.edges) :
    ((dense14Masks K).filter (fun w=>w.testBit (label14 K e).val)).length =
      e.countP (fun x=>decide (K.degree x=3)) := by
  rw [←List.countP_eq_length_filter,dense14Masks,List.countP_map]
  change (K.vertices.filter (fun x=>decide (K.degree x=3))).countP
    (fun x=>(starMask14 K x).testBit (label14 K e).val)=_
  have hEq : (K.vertices.filter (fun x=>decide (K.degree x=3))).countP
      (fun x=>(starMask14 K x).testBit (label14 K e).val) =
      (K.vertices.filter (fun x=>decide (K.degree x=3))).countP (fun x=>decide (x∈e)) := by
    apply List.countP_congr
    intro x _
    rw [decide_eq_true_eq]
    exact star_mask_bit hm he
  rw [hEq,List.countP_filter,←(vertex_filter_perm_edge hK he).countP_eq,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp [and_comm]

theorem dense14_masks_min_degree {K : Hypergraph} (hK : K.Valid) (hm : K.m=14)
    (hD : ∀ e∈K.edges,4≤e.countP (fun x=>decide (K.degree x=3))) :
    ShanDenseSemantics.MinDegree (dense14Masks K) := by
  intro i
  obtain ⟨e,he,rfl⟩ := label14_surj hK hm i
  rw [dense14_mask_degree_exact hK hm he]
  exact hD e he

private theorem disjoint_masks_lift {K : Hypergraph} (hm : K.m=14)
    {x y : Nat} (h : ShanDenseSemantics.disjoint (starMask14 K x) (starMask14 K y)) :
    StarsDisjoint K x y := by
  intro e he hxe hye
  exact (ShanDenseSemantics.disjoint_labels_iff (ShanDenseSemantics.encodeLabels_lt _)).mp h
    (label14 K e) ⟨(star_mask_bit hm he).mpr hxe,(star_mask_bit hm he).mpr hye⟩

theorem dense14_masks_no_four {K : Hypergraph} (hm : K.m=14)
    (hNo : ∀ X : List Nat,X.length=4 → Packed K X → False) :
    ¬ShanDenseSemantics.HasFour (dense14Masks K) := by
  rintro ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd⟩
  obtain ⟨x,hx,hxD,rfl⟩ := dense14_members.mp ha
  obtain ⟨y,hy,hyD,rfl⟩ := dense14_members.mp hb
  obtain ⟨z,hz,hzD,rfl⟩ := dense14_members.mp hc
  obtain ⟨w,hw,hwD,rfl⟩ := dense14_members.mp hd
  apply hNo [x,y,z,w] rfl
  refine ⟨?_,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨hx,hxD⟩
    · exact ⟨hy,hyD⟩
    · exact ⟨hz,hzD⟩
    · exact ⟨hw,hwD⟩
  · have (p q : Nat) (h : ShanDenseSemantics.disjoint (starMask14 K p) (starMask14 K q)) :=
      disjoint_masks_lift hm h
    refine List.pairwise_cons.mpr
      ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact this _ _ hab
      · exact this _ _ hac
      · exact this _ _ had
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact this _ _ hbc
      · exact this _ _ hbd
    · intro t ht
      have h : t=w := by simpa using ht
      subst t
      exact this _ _ hcd

def Dense14Matcher : Prop :=
  ∀ F : List Mask, F.Nodup → (∀ w∈F, ShanDenseSemantics.triple w) →
    ShanDenseSemantics.Linear F → ShanDenseSemantics.MinDegree F →
    (F.length=24 ∨ F.length=25) → ShanDenseSemantics.HasFour F

theorem eliminate_26_4_63_from_dense_bundle (hMatcher : Dense14Matcher) {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    {Q : List Nat} (hQ : B50Common.QuadPacking H Q) (hQ3 : Q.length=3)
    (hNo : B50Common.NoFourQuadPacking H) (hLoss : smallLoss H (clear H Q)≤1) : False := by
  let K := clear H Q
  obtain ⟨hK,hKm,_,hLen,hDeg,hNoFour⟩ := dense14_geometry_of_three_quads hH ht hm hd hn hQ hQ3 hNo hLoss
  have hND := dense14_masks_nodup hK hKm
  have hTR (w : Mask) (hw : w∈dense14Masks K) : ShanDenseSemantics.triple w := by
    obtain ⟨x,_,hxD,rfl⟩ := dense14_members.mp hw
    exact star_mask_is_triple hK hKm hxD
  have hLIN := dense14_masks_linear hK hKm
  have hMIN := dense14_masks_min_degree hK hKm (fun e he=>by have hh := hDeg e he; omega)
  have hLEN : (dense14Masks K).length=24 ∨ (dense14Masks K).length=25 := by
    rw [dense14Masks,List.length_map,←List.countP_eq_length_filter]
    change degreeCountOn K K.vertices 3=24 ∨ degreeCountOn K K.vertices 3=25
    change degreeCountOn K K.vertices 3+smallLoss H K=25 at hLen
    change smallLoss H K≤1 at hLoss
    omega
  exact dense14_masks_no_four hKm hNoFour (hMatcher _ hND hTR hLIN hMIN hLEN)

#print axioms dense14_masks_nodup
#print axioms dense14_masks_linear
#print axioms dense14_masks_min_degree
#print axioms dense14_masks_no_four
#print axioms eliminate_26_4_63_from_dense_bundle

end B51Geometry
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic.B51Geometry

/-- The two signed ordinary packing-average claims, collected as one
    exact finite-list input. Lean does not assume this Proposition is
    already proved. Each listed object is a distinct ordered encoding of
    a distinct three-quad packing; for the numeric averaging implication
    ordinary list Nodup separately records the intended census. -/
structure DensePackingAverages (H : Hypergraph) : Prop where
  census : ∃ packings : List (List Nat), packings.Nodup ∧
    (∀ Q∈packings, Q.length=3 ∧ ShanRankNineArithmetic.B50Common.QuadPacking H Q) ∧
    1300≤packings.length ∧ ((packings.map (fun Q=>smallLoss H (LoFaroGeometry.clear H Q))).sum≤2472)

theorem choose_dense_packing_from_averages {H : Hypergraph} (h : DensePackingAverages H) :
    ∃ Q : List Nat,Q.length=3 ∧ B50Common.QuadPacking H Q ∧
      smallLoss H (LoFaroGeometry.clear H Q)≤1 := by
  obtain ⟨L,_,hPack,hN,hSum⟩ := h.census
  by_cases hh : ∃ Q∈L,smallLoss H (LoFaroGeometry.clear H Q)≤1
  · obtain ⟨Q,hQ,hLow⟩ := hh
    exact ⟨Q,(hPack Q hQ).1,(hPack Q hQ).2,hLow⟩
  · exfalso
    have hB := sum_map_le L (fun _=>2) (fun Q=>smallLoss H (LoFaroGeometry.clear H Q))
      (fun Q hQ=>by have h : ¬smallLoss H (LoFaroGeometry.clear H Q)≤1 := fun he=>hh ⟨Q,hQ,he⟩; omega)
    rw [sum_map_const] at hB
    omega

theorem eliminate_26_4_63_from_averages (hMatcher : Dense14Matcher) {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    (hNo : B50Common.NoFourQuadPacking H) (hAvg : DensePackingAverages H) : False := by
  obtain ⟨Q,hQ3,hQ,hLoss⟩ := choose_dense_packing_from_averages hAvg
  exact eliminate_26_4_63_from_dense_bundle hMatcher hH ht hm hd hn hQ hQ3 hNo hLoss

#print axioms choose_dense_packing_from_averages
#print axioms eliminate_26_4_63_from_averages

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry

open LoFaroGeometry B50Common

private def finalQuadChoices (H : Hypergraph) (a b : Nat) : List Nat :=
  (quadPoints H).filter (fun c=>decide (a<b ∧ b<c) &&
    !(H.mixedPoint a b) && !(H.mixedPoint a c) && !(H.mixedPoint b c))

private def canonicalQuadRow (H : Hypergraph) (a : Nat) : List (List Nat) :=
  (quadPoints H).flatMap (fun b=>(finalQuadChoices H a b).map (fun c=>[a,b,c]))

/-- Exactly one representation for each packing: the three original
    point IDs are in strictly increasing order. -/
def canonicalThreeQuads (H : Hypergraph) : List (List Nat) :=
  (quadPoints H).flatMap (canonicalQuadRow H)

private theorem no_mix_iff {H : Hypergraph} {x y : Nat} :
    H.mixedPoint x y=false ↔ StarsDisjoint H x y := by
  rw [Bool.eq_false_iff]
  constructor
  · intro h e he hxe hye
    exact h (mixedPoint_has_common.mpr ⟨e,he,hxe,hye⟩)
  · intro h he
    obtain ⟨e,he,hxe,hye⟩ := mixedPoint_has_common.mp he
    exact h e he hxe hye

theorem canonical_three_quads_spec {H : Hypergraph} {Q : List Nat} :
    Q∈canonicalThreeQuads H ↔
      ∃ a b c, Q=[a,b,c] ∧ a<b ∧ b<c ∧
        a∈quadPoints H ∧ b∈quadPoints H ∧ c∈quadPoints H ∧
        StarsDisjoint H a b ∧ StarsDisjoint H a c ∧ StarsDisjoint H b c := by
  unfold canonicalThreeQuads canonicalQuadRow finalQuadChoices
  constructor
  · intro h
    obtain ⟨a,ha,hA⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,hB⟩ := List.mem_flatMap.mp hA
    obtain ⟨c,hC,hEq⟩ := List.mem_map.mp hB
    obtain ⟨hc,hFil⟩ := List.mem_filter.mp hC
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hFil
    exact ⟨a,b,c,hEq.symm,hFil.1.1.1.1,hFil.1.1.1.2,ha,hb,hc,
      no_mix_iff.mp hFil.1.1.2,no_mix_iff.mp hFil.1.2,no_mix_iff.mp hFil.2⟩
  · rintro ⟨a,b,c,rfl,hab,hbc,ha,hb,hc,hAB,hAC,hBC⟩
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,?_,rfl⟩⟩⟩
    apply List.mem_filter.mpr
    refine ⟨hc,?_⟩
    simp [hab,hbc,no_mix_iff.mpr hAB,no_mix_iff.mpr hAC,no_mix_iff.mpr hBC]

theorem canonical_three_quads_nodup {H : Hypergraph} (hH : H.Valid) :
    (canonicalThreeQuads H).Nodup := by
  have hP : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  unfold canonicalThreeQuads
  apply flatMap_nodup_of_disjoint (quadPoints H) _ hP
  · intro a _
    unfold canonicalQuadRow
    apply flatMap_nodup_of_disjoint (quadPoints H) _ hP
    · intro b _
      have hN : (finalQuadChoices H a b).Nodup := List.filter_sublist.nodup hP
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp hN).imp (fun h hh=>h (by simpa using hh))
    · intro b _ b' _ hne Q hQ hQ'
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hQ
      obtain ⟨c',_,hEq⟩ := List.mem_map.mp hQ'
      have h : b'=b ∧ c'=c := by simpa using hEq
      exact hne h.1.symm
  · intro a _ a' _ hne Q hQ hQ'
    obtain ⟨b,_,hB⟩ := List.mem_flatMap.mp hQ
    obtain ⟨b',_,hB'⟩ := List.mem_flatMap.mp hQ'
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hB
    obtain ⟨c',_,hEq⟩ := List.mem_map.mp hB'
    have h : a'=a ∧ b'=b ∧ c'=c := by simpa using hEq
    exact hne h.1.symm

theorem canonical_three_quads_are_packed {H : Hypergraph} {Q : List Nat}
    (h : Q∈canonicalThreeQuads H) : Q.length=3 ∧ QuadPacking H Q := by
  obtain ⟨a,b,c,rfl,_,_,ha,hb,hc,hab,hac,hbc⟩ := canonical_three_quads_spec.mp h
  refine ⟨rfl,⟨?_,?_⟩⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact quad_mem.mp ha
    · exact quad_mem.mp hb
    · exact quad_mem.mp hc
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
    · intro x hx
      have he : x=b ∨ x=c := by simpa using hx
      exact he.elim (fun hh=>hh.symm ▸ hab) (fun hh=>hh.symm ▸ hac)
    · intro x hx
      have he : x=c := by simpa using hx
      exact he.symm ▸ hbc

def smallErased (H : Hypergraph) (Q : List Nat) (x : Nat) : Bool :=
  decide (H.degree x<4 ∧ (clear H Q).degree x=0)

def smallErasureMultiplicity (H : Hypergraph) (x : Nat) : Nat :=
  (canonicalThreeQuads H).countP (fun Q=>smallErased H Q x)

theorem canonical_erasure_transpose (H : Hypergraph) :
    ((canonicalThreeQuads H).map (fun Q=>smallLoss H (clear H Q))).sum=
      (H.vertices.map (smallErasureMultiplicity H)).sum :=
  transpose (canonicalThreeQuads H) H.vertices (smallErased H)

def PairErasureBound (H : Hypergraph) : Prop :=
  ∀ x∈H.vertices,H.degree x=2 → smallErasureMultiplicity H x≤360

def TripleErasureBound (H : Hypergraph) : Prop :=
  ∀ x∈H.vertices,H.degree x=3 → smallErasureMultiplicity H x≤132

/-- The exact 2472 upper count follows from the two per-block census
    bounds, not from any assumption that residual traces are distinct. -/
theorem canonical_erasure_sum_bound {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    (hPair : PairErasureBound H) (hTriple : TripleErasureBound H) :
    ((canonicalThreeQuads H).map (fun Q=>smallLoss H (clear H Q))).sum≤2472 := by
  rw [canonical_erasure_transpose]
  have hx (x : Nat) (hx : x∈H.vertices) :
      smallErasureMultiplicity H x≤
        (if decide (H.degree x=2) then 360 else 0)+(if decide (H.degree x=3) then 132 else 0) := by
    have hPos := hA x hx
    have hTop := degree_le_maxDegree H hx
    have hOne : H.degree x≠1 := fun h=>no_degree_one_of_tau_nine hH ht h
    have hCases : H.degree x=2 ∨ H.degree x=3 ∨ H.degree x=4 := by omega
    rcases hCases with h2|h3|h4
    · simpa [h2] using hPair x hx h2
    · simpa [h3] using hTriple x hx h3
    · have hz : smallErasureMultiplicity H x=0 := by
        apply List.countP_eq_zero.mpr
        intro Q _ hh
        have hL := (decide_eq_true_eq.mp hh).1
        omega
      simp [h4,hz]
  have hSum := sum_map_le H.vertices (smallErasureMultiplicity H) _ hx
  rw [sum_map_add,mul_indicator_sum,mul_indicator_sum] at hSum
  have ⟨_,h2,h3,_⟩ := original_26_4_63_degrees hH ht hA hm hd hn
  change (H.vertices.map (smallErasureMultiplicity H)).sum≤
    360*degreeCountOn H H.vertices 2+132*degreeCountOn H H.vertices 3 at hSum
  rw [h2,h3] at hSum
  exact hSum

theorem dense_packing_averages_of_census {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    (hC : 1300≤(canonicalThreeQuads H).length)
    (hPair : PairErasureBound H) (hTriple : TripleErasureBound H) : DensePackingAverages H :=
  ⟨⟨canonicalThreeQuads H,canonical_three_quads_nodup hH,(fun _ h=>canonical_three_quads_are_packed h),
     hC,canonical_erasure_sum_bound hH ht hA hm hd hn hPair hTriple⟩⟩

#print axioms canonical_three_quads_spec
#print axioms canonical_three_quads_nodup
#print axioms canonical_erasure_sum_bound
#print axioms dense_packing_averages_of_census

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry

open LoFaroGeometry B50Common

theorem original_quad_count_46 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63) :
    (quadPoints H).length=46 := by
  rw [quadPoints,←List.countP_eq_length_filter]
  exact (original_26_4_63_degrees hH ht hA hm hd hn).2.2.2

theorem ordered_disjoint_quad_count_950 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63) :
    (disjointOrderedQuads H).length=950 := by
  have hN := original_quad_count_46 hH ht hA hm hd hn
  have hI : ∀ e∈H.edges,2*pairs (qdegree H e)+56=14*qdegree H e := by
    intro e he
    have ⟨_,heQ,he2⟩ := original_26_quad_on_label hH ht hm hd he
    have h : qdegree H e=7 ∨ qdegree H e=8 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  have hh := congrArg List.sum (List.map_congr_left (l:=H.edges) hI)
  rw [sum_map_add,sum_map_mul_left,sum_map_mul_left,sum_map_const,quad_degrees_sum,hN] at hh
  change 2*(H.edges.map (fun e=>pairs (qdegree H e))).sum+H.m*56=14*(4*46) at hh
  have hP := partition_pair_length hH
  rw [orderedUnequal_length,hN,meetingOrderedQuads_card] at hP
  omega

def quadNeighbors (H : Hypergraph) (a : Nat) : List Nat :=
  (quadPoints H).filter (fun b=> !(H.mixedPoint a b))

def quadGraphDegree (H : Hypergraph) (a : Nat) : Nat := (quadNeighbors H a).length

private theorem quad_mem_neighbor {H : Hypergraph} {a b : Nat} :
    b∈quadNeighbors H a ↔ b∈quadPoints H ∧ StarsDisjoint H a b := by
  simp only [quadNeighbors,List.mem_filter,Bool.not_eq_true',←no_mix_iff]

private theorem adjacent_distinct {H : Hypergraph} {a b : Nat} (ha : a∈quadPoints H)
    (hb : b∈quadNeighbors H a) : a≠b := by
  intro h
  subst b
  have hPos : 0<H.degree a := by rw [(quad_mem.mp ha).2]; decide
  obtain ⟨e,he,hae⟩ := List.countP_pos_iff.mp hPos
  have hD := (quad_mem_neighbor.mp hb).2
  exact hD e he (decide_eq_true_eq.mp hae) (decide_eq_true_eq.mp hae)

private def graphPairs (H : Hypergraph) : List (Nat×Nat) :=
  (quadPoints H).flatMap (fun a=>(quadNeighbors H a).map (fun b=>(a,b)))

private theorem graph_pairs_perm {H : Hypergraph} (hH : H.Valid) :
    (graphPairs H).Perm (disjointOrderedQuads H) := by
  have hP : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  have hG : (graphPairs H).Nodup := by
    unfold graphPairs
    apply flatMap_nodup_of_disjoint _ _ hP
    · intro a _
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp (List.filter_sublist.nodup hP : (quadNeighbors H a).Nodup)).imp
        (fun h heq=>h (congrArg Prod.snd heq))
    · intro a _ b _ hne q hq hq'
      obtain ⟨c,_,hE⟩ := List.mem_map.mp hq
      obtain ⟨d,_,hF⟩ := List.mem_map.mp hq'
      exact hne (congrArg Prod.fst (hE.trans hF.symm))
  have hD : (disjointOrderedQuads H).Nodup :=
    List.filter_sublist.nodup (orderedUnequal_nodup hP)
  apply (List.perm_ext_iff_of_nodup hG hD).mpr
  intro x
  obtain ⟨a,b⟩ := x
  constructor
  · intro h
    obtain ⟨c,hc,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,hEq⟩ := List.mem_map.mp hh
    have hac : c=a := congrArg Prod.fst hEq
    have hbd : d=b := congrArg Prod.snd hEq
    subst c
    subst d
    exact (mem_disjointOrderedQuads hH).mpr ⟨hc,(quad_mem_neighbor.mp hd).1,
      adjacent_distinct hc hd,(quad_mem_neighbor.mp hd).2⟩
  · intro h
    obtain ⟨ha,hb,_,hab⟩ := (mem_disjointOrderedQuads hH).mp h
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,quad_mem_neighbor.mpr ⟨hb,hab⟩,rfl⟩⟩

theorem quad_graph_degree_sum_950 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63) :
    ((quadPoints H).map (quadGraphDegree H)).sum=950 := by
  have hP := (graph_pairs_perm hH).length_eq
  rw [ordered_disjoint_quad_count_950 hH ht hA hm hd hn] at hP
  rw [graphPairs,List.length_flatMap] at hP
  have hE : ∀ a∈quadPoints H,
      ((quadNeighbors H a).map (fun b=>(a,b))).length=quadGraphDegree H a := by
    intro _ _
    rw [List.length_map,quadGraphDegree]
  rwa [List.map_congr_left hE] at hP

theorem quad_graph_degree_square_sum_bound {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63) :
    19630≤((quadPoints H).map (fun a=>quadGraphDegree H a * quadGraphDegree H a)).sum := by
  have hC (d : Nat) : 41*d≤d*d+420 := by
    have h := integer_convex 20 d
    have h₂ := square_pairs_plus d
    omega
  have hSum := sum_map_le (quadPoints H) (fun a=>41*quadGraphDegree H a)
    (fun a=>quadGraphDegree H a * quadGraphDegree H a+420) (fun a _=>hC _)
  rw [sum_map_mul_left,sum_map_add,sum_map_const,quad_graph_degree_sum_950 hH ht hA hm hd hn,
    original_quad_count_46 hH ht hA hm hd hn] at hSum
  omega

#print axioms ordered_disjoint_quad_count_950
#print axioms quad_graph_degree_sum_950
#print axioms quad_graph_degree_square_sum_bound

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry

open LoFaroGeometry B50Common

private def bothMeet (H : Hypergraph) (a b x : Nat) : Bool :=
  H.mixedPoint a x && H.mixedPoint b x

def commonQuadNeighbors (H : Hypergraph) (a b : Nat) : Nat :=
  ((quadPoints H).filter (fun x=> !(H.mixedPoint a x) && !(H.mixedPoint b x))).length

/-- Number of cross-label pairs meeting in an original block of degree
    below four. The physical incidence identity below proves that this
    is the same as the number of small blocks meeting both quads. -/
def crossLoss (H : Hypergraph) (a b : Nat) : Nat :=
  H.vertices.countP (fun x=>bothMeet H a b x && decide (H.degree x<4))

private def crossLinePairs (H : Hypergraph) (a b : Nat) : List (List Nat × List Nat) :=
  (H.star a).flatMap (fun e=>(H.star b).map (fun f=>(e,f)))

private theorem cross_lines_mem {H : Hypergraph} {a b : Nat} {p : List Nat × List Nat} :
    p∈crossLinePairs H a b ↔ p.1∈H.star a ∧ p.2∈H.star b := by
  obtain ⟨e,f⟩ := p
  unfold crossLinePairs
  simp

private theorem cross_lines_nodup {H : Hypergraph} (hH : H.Valid) (a b : Nat) :
    (crossLinePairs H a b).Nodup := by
  unfold crossLinePairs
  have hs (x : Nat) : (H.star x).Nodup := List.filter_sublist.nodup hH.2.1
  apply flatMap_nodup_of_disjoint _ _ (hs a)
  · intro e _
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (hs b)).imp (fun h hEq=>h (congrArg Prod.snd hEq))
  · intro e _ f _ hne p hP hQ
    obtain ⟨g,_,hr⟩ := List.mem_map.mp hP
    obtain ⟨j,_,hs⟩ := List.mem_map.mp hQ
    exact hne (congrArg Prod.fst (hr.trans hs.symm))

private theorem cross_lines_length {H : Hypergraph} {a b : Nat}
    (ha : H.degree a=4) (hb : H.degree b=4) :
    (crossLinePairs H a b).length=16 := by
  rw [crossLinePairs,List.length_flatMap]
  have hLen : ∀ e∈H.star a,((H.star b).map (fun f=>(e,f))).length=4 := by
    intro _ _
    rw [List.length_map,star_len,hb]
  rw [List.map_congr_left hLen,sum_map_const,star_len,ha]

theorem distinct_cross_points_count {H : Hypergraph} (hH : H.Valid) {a b : Nat}
    (ha : H.degree a=4) (hb : H.degree b=4) (hD : StarsDisjoint H a b) :
    H.vertices.countP (bothMeet H a b)=16 := by
  classical
  let C := crossLinePairs H a b
  have exists_point (p : List Nat×List Nat) (hp : p∈C) : ∃ x,x∈p.1 ∧ x∈p.2 := by
    obtain ⟨hE,hF⟩ := cross_lines_mem.mp hp
    exact commonPoint hH (star_iff.mp hE).1 (star_iff.mp hF).1
  let point (p : List Nat×List Nat) : Nat := if hp : p∈C then Classical.choose (exists_point p hp) else 0
  have hP (p : List Nat×List Nat) (hp : p∈C) : point p∈p.1 ∧ point p∈p.2 := by
    simpa only [point,dite_eq_left hp] using Classical.choose_spec (exists_point p hp)
  have hCND : (C.map point).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp (cross_lines_nodup hH a b))
    intro p q hp hq hne heq
    obtain ⟨he,hf⟩ := cross_lines_mem.mp hp
    obtain ⟨he',hf'⟩ := cross_lines_mem.mp hq
    have ⟨heH,hae⟩ := star_iff.mp he
    have ⟨hfH,hbf⟩ := star_iff.mp hf
    have ⟨heH',hae'⟩ := star_iff.mp he'
    have ⟨hfH',hbf'⟩ := star_iff.mp hf'
    have ⟨hPe,hPf⟩ := hP p hp
    have ⟨hQe,hQf⟩ := hP q hq
    have hax : a≠point p := fun h=>hD p.2 hfH (h ▸ hPf) hbf
    have hbx : b≠point p := fun h=>hD p.1 heH hae (h ▸ hPe)
    have h1 := common_edge_unique hH hax heH heH' hae hPe hae' (heq.symm ▸ hQe)
    have h2 := common_edge_unique hH hbx hfH hfH' hbf hPf hbf' (heq.symm ▸ hQf)
    exact hne (Prod.ext h1.symm h2.symm)
  let F := H.vertices.filter (bothMeet H a b)
  have hFND : F.Nodup := List.filter_sublist.nodup hH.1
  have hPerm : (C.map point).Perm F := by
    apply (List.perm_ext_iff_of_nodup hCND hFND).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      have ⟨he,hf⟩ := cross_lines_mem.mp hp
      have ⟨heH,hae⟩ := star_iff.mp he
      have ⟨hfH,hbf⟩ := star_iff.mp hf
      have ⟨hxe,hxf⟩ := hP p hp
      have hxH := (hH.2.2.1 p.1 heH).2.2 hxe
      exact List.mem_filter.mpr ⟨hxH,(Bool.and_eq_true _ _).mpr
        ⟨mixedPoint_has_common.mpr ⟨p.1,heH,hae,hxe⟩,mixedPoint_has_common.mpr ⟨p.2,hfH,hbf,hxf⟩⟩⟩
    · intro hx
      have hHits := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hx).2
      obtain ⟨e,he,hae,hxe⟩ := mixedPoint_has_common.mp hHits.1
      obtain ⟨f,hf,hbf,hxf⟩ := mixedPoint_has_common.mp hHits.2
      have hp : (e,f)∈C := cross_lines_mem.mpr ⟨star_iff.mpr ⟨he,hae⟩,star_iff.mpr ⟨hf,hbf⟩⟩
      have hne : e≠f := fun h=>hD e he hae (h ▸ hbf)
      have ⟨hte,htf⟩ := hP (e,f) hp
      exact List.mem_map.mpr ⟨(e,f),hp,at_most_one_common hH he hf hne hte hxe htf hxf⟩
  have hh := hPerm.length_eq
  rw [List.length_map] at hh
  change (crossLinePairs H a b).length = (H.vertices.filter (bothMeet H a b)).length at hh
  rw [cross_lines_length ha hb] at hh
  rw [List.countP_eq_length_filter]
  exact hh.symm

private theorem quad_common_count_identity {H : Hypergraph} (hH : H.Valid)
    (hD : H.maxDegree=4) (hP : (quadPoints H).length=46) {a b : Nat}
    (ha : a∈quadPoints H) (hb : b∈quadPoints H) (hAB : StarsDisjoint H a b) :
    commonQuadNeighbors H a b+30+crossLoss H a b=quadGraphDegree H a+quadGraphDegree H b := by
  have h16 := distinct_cross_points_count hH (quad_mem.mp ha).2 (quad_mem.mp hb).2 hAB
  have hPartition := List.countP_eq_countP_filter_add H.vertices (bothMeet H a b)
    (fun x=>decide (H.degree x=4))
  have hQuad : ((quadPoints H).countP (bothMeet H a b))+
      crossLoss H a b=16 := by
    unfold crossLoss
    rw [quadPoints]
    have hh := hPartition
    rw [List.countP_filter,List.countP_filter] at hh
    have he : H.vertices.countP (fun x=>bothMeet H a b x && decide (H.degree x<4)) =
        H.vertices.countP (fun x=>bothMeet H a b x && !decide (H.degree x=4)) := by
      apply List.countP_congr
      intro x hx
      have hU := degree_le_maxDegree H hx
      by_cases h : H.degree x=4
      · simp [h]
      · have hLt : H.degree x<4 := by omega
        simp [h,hLt]
    rw [List.countP_filter,he,←hh,h16]
  have hGeneral (P : List Nat) (u v : Nat→Bool) :
      P.countP (fun x=> !u x && !v x)+P.length =
      P.countP (fun x=> !u x)+P.countP (fun x=> !v x)+P.countP (fun x=>u x && v x) := by
    induction P with
    | nil => rfl
    | cons x P ih =>
      cases ux : u x <;> cases vx : v x <;> simp [ux,vx] <;> omega
  have hh := hGeneral (quadPoints H) (H.mixedPoint a) (H.mixedPoint b)
  rw [hP] at hh
  change _ = _+_+(quadPoints H).countP (bothMeet H a b) at hh
  rw [List.countP_eq_length_filter (p:=fun x=> !(H.mixedPoint a x) && !(H.mixedPoint b x)),
    List.countP_eq_length_filter (p:=fun x=> !(H.mixedPoint a x)),
    List.countP_eq_length_filter (p:=fun x=> !(H.mixedPoint b x))] at hh
  change commonQuadNeighbors H a b+46=
    quadGraphDegree H a+quadGraphDegree H b+(quadPoints H).countP (bothMeet H a b) at hh
  omega

#print axioms distinct_cross_points_count
#print axioms quad_common_count_identity

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

private def commonNeighbors (H : Hypergraph) (a b : Nat) : List Nat :=
  (quadPoints H).filter (fun x=> !(H.mixedPoint a x) && !(H.mixedPoint b x))

private theorem common_neighbors_mem {H : Hypergraph} {a b x : Nat} :
    x∈commonNeighbors H a b ↔
      x∈quadPoints H ∧ StarsDisjoint H a x ∧ StarsDisjoint H b x := by
  simp only [commonNeighbors,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',←no_mix_iff]

private def orderedTriangleCensus (H : Hypergraph) : List (List Nat) :=
  (graphPairs H).flatMap (fun p => (commonNeighbors H p.1 p.2).map (fun c=>[p.1,p.2,c]))

private theorem graph_pairs_mem {H : Hypergraph} (hH : H.Valid) {a b : Nat} :
    (a,b)∈graphPairs H ↔ a∈quadPoints H ∧ b∈quadPoints H ∧ StarsDisjoint H a b := by
  have hP := graph_pairs_perm hH
  rw [hP.mem_iff,mem_disjointOrderedQuads hH]
  constructor
  · rintro ⟨ha,hb,_,h⟩
    exact ⟨ha,hb,h⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨ha,hb,adjacent_distinct ha (quad_mem_neighbor.mpr ⟨hb,h⟩),h⟩

private theorem ordered_triangle_mem {H : Hypergraph} (hH : H.Valid) {Q : List Nat} :
    Q∈orderedTriangleCensus H ↔
    ∃ a b c,Q=[a,b,c] ∧ a∈quadPoints H ∧ b∈quadPoints H ∧ c∈quadPoints H ∧
      StarsDisjoint H a b ∧ StarsDisjoint H a c ∧ StarsDisjoint H b c := by
  unfold orderedTriangleCensus
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,hpM⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,hEq⟩ := List.mem_map.mp hpM
    have ⟨ha,hb,hab⟩ := (graph_pairs_mem hH).mp hp
    have ⟨hc,hac,hbc⟩ := common_neighbors_mem.mp hc
    exact ⟨a,b,c,hEq.symm,ha,hb,hc,hab,hac,hbc⟩
  · rintro ⟨a,b,c,rfl,ha,hb,hc,hab,hac,hbc⟩
    exact List.mem_flatMap.mpr ⟨(a,b),(graph_pairs_mem hH).mpr ⟨ha,hb,hab⟩,
      List.mem_map.mpr ⟨c,common_neighbors_mem.mpr ⟨hc,hac,hbc⟩,rfl⟩⟩

private theorem ordered_triangle_nodup {H : Hypergraph} (hH : H.Valid) :
    (orderedTriangleCensus H).Nodup := by
  unfold orderedTriangleCensus
  have hP : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  apply flatMap_nodup_of_disjoint _ _
    ((graph_pairs_perm hH).nodup_iff.mpr (List.filter_sublist.nodup (orderedUnequal_nodup hP)))
  · intro p _
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp
      (List.filter_sublist.nodup hP : (commonNeighbors H p.1 p.2).Nodup)).imp
    intro _ _ h hEq
    exact h (by simpa using hEq)
  · intro p _ q _ hne v hv hv'
    obtain ⟨a,_,hE⟩ := List.mem_map.mp hv
    obtain ⟨b,_,hF⟩ := List.mem_map.mp hv'
    have hEq : p.1=q.1 ∧ p.2=q.2 ∧ a=b := by simpa using hE.trans hF.symm
    exact hne (Prod.ext hEq.1 hEq.2.1)

private def sixOrders : List Nat → List (List Nat)
  | [a,b,c] => [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]
  | _ => []

private theorem six_orders_perm {Q U : List Nat} (h : U∈sixOrders Q) : U.Perm Q := by
  cases Q with
  | nil => simp [sixOrders] at h
  | cons a Q =>
    cases Q with
    | nil => simp [sixOrders] at h
    | cons b Q =>
      cases Q with
      | nil => simp [sixOrders] at h
      | cons c Q =>
        cases Q with
        | cons d Q => simp [sixOrders] at h
        | nil =>
          simp only [sixOrders,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl
          · exact .refl _
          · exact List.Perm.cons a (List.Perm.swap b c [])
          · exact List.Perm.swap a b [c]
          · exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
          · exact (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
          · exact (List.Perm.swap b c [a]).trans ((List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c]))

private theorem canon_sorted {H : Hypergraph} {Q : List Nat} (h : Q∈canonicalThreeQuads H) :
    Q.Pairwise (·≤·) := by
  obtain ⟨a,b,c,rfl,hab,hbc,_,_,_,_,_,_⟩ := canonical_three_quads_spec.mp h
  simp [Nat.le_of_lt hab,Nat.le_of_lt hbc,Nat.le_of_lt (Nat.lt_trans hab hbc)]

private theorem canon_six_orders_nodup {H : Hypergraph} {Q : List Nat} (h : Q∈canonicalThreeQuads H) :
    (sixOrders Q).Nodup := by
  obtain ⟨a,b,c,rfl,hab,hbc,_,_,_,_,_,_⟩ := canonical_three_quads_spec.mp h
  have hAB := Nat.ne_of_lt hab
  have hBC := Nat.ne_of_lt hbc
  have hAC := Nat.ne_of_lt (Nat.lt_trans hab hbc)
  simp [sixOrders,hAB,hBC,hAC,Ne.symm hAB,Ne.symm hBC,Ne.symm hAC]

private theorem order_is_quad_packing {H : Hypergraph} {Q U : List Nat}
    (h : Q∈canonicalThreeQuads H) (hU : U∈sixOrders Q) :
    QuadPacking H U ∧ U.length=3 := by
  have hP := six_orders_perm hU
  have ⟨hLen,hs⟩ := canonical_three_quads_are_packed h
  exact ⟨⟨fun a ha=>hs.1 a (hP.mem_iff.mp ha),hP.symm.pairwise hs.2 (fun h=>disj_symm h)⟩,
    hP.length_eq.trans hLen⟩

private theorem canonical_matches_ordered {H : Hypergraph} (hH : H.Valid) :
    ((canonicalThreeQuads H).flatMap sixOrders).Perm (orderedTriangleCensus H) := by
  have hN : ((canonicalThreeQuads H).flatMap sixOrders).Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (canonical_three_quads_nodup hH)
    · exact fun _ h=>canon_six_orders_nodup h
    · intro p hp q hq hn t htp htq
      have hP := (six_orders_perm htp).symm.trans (six_orders_perm htq)
      exact hn (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂=>Nat.le_antisymm h₁ h₂)
        (canon_sorted hp) (canon_sorted hq) hP)
  apply (List.perm_ext_iff_of_nodup hN (ordered_triangle_nodup hH)).mpr
  intro t
  constructor
  · intro ht
    obtain ⟨Q,hQ,hQ'⟩ := List.mem_flatMap.mp ht
    have ⟨hU,hU3⟩ := order_is_quad_packing hQ hQ'
    have ht3 : ∃ a b c,t=[a,b,c] := by
      cases t with
      | nil => simp at hU3
      | cons a R =>
        have hR : R.length=2 := by simpa using hU3
        obtain ⟨b,c,rfl⟩ := length_two_as_pair R hR
        exact ⟨a,b,c,rfl⟩
    obtain ⟨a,b,c,rfl⟩ := ht3
    apply (ordered_triangle_mem hH).mpr
    have hN := quad_packing_nodup hU
    have hne1 : a≠b := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
    have hne2 : a≠c := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
    have hne3 : b≠c := fun h=>(List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [h])
    have hMem (x : Nat) (hx : x∈([a,b,c] : List Nat)) : x∈quadPoints H :=
      quad_mem.mpr (hU.1 x hx)
    exact ⟨a,b,c,rfl,hMem _ (by simp),hMem _ (by simp),hMem _ (by simp),
      quad_packing_disjoint hU (by simp) (by simp) hne1,
      quad_packing_disjoint hU (by simp) (by simp) hne2,
      quad_packing_disjoint hU (by simp) (by simp) hne3⟩
  · intro ht
    obtain ⟨a,b,c,rfl,ha,hb,hc,hab,hac,hbc⟩ := (ordered_triangle_mem hH).mp ht
    have hne1 := adjacent_distinct ha (quad_mem_neighbor.mpr ⟨hb,hab⟩)
    have hne2 := adjacent_distinct ha (quad_mem_neighbor.mpr ⟨hc,hac⟩)
    have hne3 := adjacent_distinct hb (quad_mem_neighbor.mpr ⟨hc,hbc⟩)
    have hOrd : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
        (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
    rcases hOrd with h|h|h|h|h|h
    · exact List.mem_flatMap.mpr ⟨[a,b,c],canonical_three_quads_spec.mpr
        ⟨a,b,c,rfl,h.1,h.2,ha,hb,hc,hab,hac,hbc⟩,by simp [sixOrders]⟩
    · exact List.mem_flatMap.mpr ⟨[a,c,b],canonical_three_quads_spec.mpr
        ⟨a,c,b,rfl,h.1,h.2,ha,hc,hb,hac,hab,disj_symm hbc⟩,by simp [sixOrders]⟩
    · exact List.mem_flatMap.mpr ⟨[b,a,c],canonical_three_quads_spec.mpr
        ⟨b,a,c,rfl,h.1,h.2,hb,ha,hc,disj_symm hab,hbc,hac⟩,by simp [sixOrders]⟩
    · exact List.mem_flatMap.mpr ⟨[b,c,a],canonical_three_quads_spec.mpr
        ⟨b,c,a,rfl,h.1,h.2,hb,hc,ha,hbc,disj_symm hab,disj_symm hac⟩,by simp [sixOrders]⟩
    · exact List.mem_flatMap.mpr ⟨[c,a,b],canonical_three_quads_spec.mpr
        ⟨c,a,b,rfl,h.1,h.2,hc,ha,hb,disj_symm hac,disj_symm hbc,hab⟩,by simp [sixOrders]⟩
    · exact List.mem_flatMap.mpr ⟨[c,b,a],canonical_three_quads_spec.mpr
        ⟨c,b,a,rfl,h.1,h.2,hc,hb,ha,disj_symm hbc,disj_symm hac,disj_symm hab⟩,by simp [sixOrders]⟩

theorem common_neighbors_counts_triangles {H : Hypergraph} (hH : H.Valid) :
    ((disjointOrderedQuads H).map (fun p=>commonQuadNeighbors H p.1 p.2)).sum =
      6*(canonicalThreeQuads H).length := by
  have hP := (canonical_matches_ordered hH).length_eq
  rw [List.length_flatMap,orderedTriangleCensus,List.length_flatMap] at hP
  have hLen : ∀ Q∈canonicalThreeQuads H,(sixOrders Q).length=6 := by
    intro Q hQ
    obtain ⟨a,b,c,rfl,_,_,_,_,_,_,_,_⟩ := canonical_three_quads_spec.mp hQ
    rfl
  rw [List.map_congr_left hLen,sum_map_const] at hP
  have hR : ∀ p∈graphPairs H,
      ((commonNeighbors H p.1 p.2).map (fun c=>[p.1,p.2,c])).length=
      commonQuadNeighbors H p.1 p.2 := by
    intro _ _
    rw [List.length_map]
    rfl
  rw [List.map_congr_left hR,perm_nat_sum ((graph_pairs_perm hH).map _)] at hP
  omega

private theorem swapped_disjoint_pairs {H : Hypergraph} (hH : H.Valid) :
    ((disjointOrderedQuads H).map Prod.swap).Perm (disjointOrderedQuads H) := by
  have hQ : (quadPoints H).Nodup := List.filter_sublist.nodup hH.1
  have hN : (disjointOrderedQuads H).Nodup := List.filter_sublist.nodup (orderedUnequal_nodup hQ)
  have hSwapN : ((disjointOrderedQuads H).map Prod.swap).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hN).imp (fun h heq=>h (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))
  apply (List.perm_ext_iff_of_nodup hSwapN hN).mpr
  intro p
  obtain ⟨a,b⟩ := p
  have hSwap {a b : Nat} (hh : (a,b)∈disjointOrderedQuads H) : (b,a)∈disjointOrderedQuads H := by
    obtain ⟨ha,hb,hne,hAB⟩ := (mem_disjointOrderedQuads hH).mp hh
    exact (mem_disjointOrderedQuads hH).mpr ⟨hb,ha,Ne.symm hne,disj_symm hAB⟩
  constructor
  · intro hh
    obtain ⟨⟨c,d⟩,hP,hEq⟩ := List.mem_map.mp hh
    have h := hSwap hP
    change (d,c)=(a,b) at hEq
    exact hEq ▸ h
  · intro hh
    exact List.mem_map.mpr ⟨(b,a),hSwap hh,rfl⟩

private theorem left_degree_sum_eq_squares {H : Hypergraph} (hH : H.Valid) :
    ((disjointOrderedQuads H).map (fun p=>quadGraphDegree H p.1)).sum =
    ((quadPoints H).map (fun a=>quadGraphDegree H a * quadGraphDegree H a)).sum := by
  have sumFlat (L : List Nat) (f : Nat→List Nat) : (L.flatMap f).sum=(L.map (fun a=>(f a).sum)).sum := by
    induction L with
    | nil => rfl
    | cons a R ih => simp [List.sum_append,ih]
  rw [←perm_nat_sum ((graph_pairs_perm hH).map _),graphPairs,List.map_flatMap,sumFlat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [List.map_map]
  change ((quadNeighbors H a).map (fun _=>quadGraphDegree H a)).sum=_
  rw [sum_map_const]
  rfl

private theorem two_degree_sum_eq_squares {H : Hypergraph} (hH : H.Valid) :
    ((disjointOrderedQuads H).map (fun p=>quadGraphDegree H p.1+quadGraphDegree H p.2)).sum =
      2*((quadPoints H).map (fun a=>quadGraphDegree H a * quadGraphDegree H a)).sum := by
  rw [sum_map_add,left_degree_sum_eq_squares hH]
  have h := perm_nat_sum ((swapped_disjoint_pairs hH).map (fun p=>quadGraphDegree H p.1))
  rw [List.map_map] at h
  change ((disjointOrderedQuads H).map (fun p=>quadGraphDegree H p.2)).sum =
    ((disjointOrderedQuads H).map (fun p=>quadGraphDegree H p.1)).sum at h
  rw [h,left_degree_sum_eq_squares hH]
  omega

/-- The actual ordered common-neighbor counts finish the 1300 lower
    census bound from the one remaining directed cross-loss input. -/
theorem packing_census_ge_1300_from_cross_loss {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    (hLoss : ((disjointOrderedQuads H).map (fun p=>crossLoss H p.1 p.2)).sum≤2960) :
    1300≤(canonicalThreeQuads H).length := by
  have hN := original_quad_count_46 hH ht hA hm hd hn
  have hEq (p : Nat×Nat) (hp : p∈disjointOrderedQuads H) :
      commonQuadNeighbors H p.1 p.2+30+crossLoss H p.1 p.2=
      quadGraphDegree H p.1+quadGraphDegree H p.2 := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,_,hAB⟩ := (mem_disjointOrderedQuads hH).mp hp
    exact quad_common_count_identity hH hd hN ha hb hAB
  have hh := congrArg List.sum (List.map_congr_left (l:=disjointOrderedQuads H) hEq)
  rw [sum_map_add,sum_map_add,sum_map_const,common_neighbors_counts_triangles hH,
    ordered_disjoint_quad_count_950 hH ht hA hm hd hn,two_degree_sum_eq_squares hH] at hh
  have hs := quad_graph_degree_square_sum_bound hH ht hA hm hd hn
  omega

#print axioms common_neighbors_counts_triangles
#print axioms packing_census_ge_1300_from_cross_loss

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

private theorem no_common_quad_of_small {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hne : e≠f)
    {z : Nat} (hz : H.degree z<4) (hze : z∈e) (hzf : z∈f) :
    NoCommonQuad H e f := by
  intro x hxE hxF
  obtain ⟨hxQ,hxe⟩ := quad_in_line_iff.mp hxE
  have hxf := (quad_in_line_iff.mp hxF).2
  have hEq := at_most_one_common hH he hf hne hxe hze hxf hzf
  subst x
  have h4 := (quad_mem.mp hxQ).2
  omega

private theorem degree3_label_has_seven_quads {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) {e : List Nat} (he : e∈H.edges)
    {z : Nat} (hz : z∈e) (hz3 : H.degree z=3) : qdegree H e=7 := by
  have ⟨hT,hQ,_⟩ := original_26_quad_on_label hH ht hm hD he
  have hOne : 0<degreeCountOn H e 3 := List.countP_pos_iff.mpr ⟨z,hz,decide_eq_true hz3⟩
  omega

private theorem degree2_label_has_eight_quads {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) {e : List Nat} (he : e∈H.edges)
    {z : Nat} (hz : z∈e) (hz2 : H.degree z=2) : qdegree H e=8 := by
  have ⟨hT,hQ,hD2⟩ := original_26_quad_on_label hH ht hm hD he
  have hOne : 0<degreeCountOn H e 2 := List.countP_pos_iff.mpr ⟨z,hz,decide_eq_true hz2⟩
  omega

private theorem lists_intersection_size {α : Type} [DecidableEq α] {A B D : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hAD : A ⊆ D) (hBD : B ⊆ D)
    {I : List α} (hI : I.Nodup) (hIM : ∀ x, x∈I ↔ x∈A ∧ x∈B) :
    A.length+B.length≤D.length+I.length := by
  let J := B.filter (fun x=>decide (x∈A))
  let R := B.filter (fun x=>decide (x∉A))
  have hJ : J.Nodup := List.filter_sublist.nodup hB
  have hIJ : I.Perm J := (List.perm_ext_iff_of_nodup hI hJ).mpr (fun x=>by simp [hIM x,J,and_comm])
  have hN : (A++R).Nodup := by
    refine List.nodup_append.mpr ⟨hA,List.filter_sublist.nodup hB,?_⟩
    intro x hx y hy h
    exact (decide_eq_true_eq.mp (List.mem_filter.mp hy).2) (h ▸ hx)
  have hSub : A++R ⊆ D := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h=>hAD h) (fun h=>hBD (List.mem_filter.mp h).1)
  have hL := hN.length_le_of_subset hSub
  rw [List.length_append] at hL
  have hP := List.countP_eq_countP_filter_add B (fun _=>true) (fun x=>decide (x∈A))
  have hTrue (L : List α) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue] at hP
  have hBsplit : B.length=J.length+R.length := by
    change B.length=J.length+(B.filter (fun x=> !decide (x∈A))).length at hP
    have hRest : (B.filter (fun x=> !decide (x∈A)))=R := by
      apply List.filter_congr
      intro x _
      by_cases hx : x∈A <;> simp [hx]
    simpa only [hRest] using hP
  change A.length+B.length≤D.length+I.length
  have hEq := hIJ.length_eq
  omega

private theorem degree3_pair_direction_at_most_thirty {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) (hD : H.maxDegree=4)
    {e f g : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hg : g∈H.edges)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g)
    {z : Nat} (hz3 : H.degree z=3) (hze : z∈e) (hzf : z∈f) (hzg : z∈g) :
    (disjointOrderedQuads H).countP (crossDirection H e f)≤30 := by
  have hSmall : H.degree z<4 := by omega
  have hNo := no_common_quad_of_small hH he hf hef hSmall hze hzf
  have hEG := no_common_quad_of_small hH he hg heg hSmall hze hzg
  have hFG := no_common_quad_of_small hH hf hg hfg hSmall hzf hzg
  have hE := degree3_label_has_seven_quads hH ht hm hD he hze hz3
  have hF := degree3_label_has_seven_quads hH ht hm hD hf hzf hz3
  let D := ((H.edges.erase e).erase f).erase g
  have hDA : quadPencilSupport H e ⊆ D := by
    intro x hx
    obtain ⟨hX,hXE,hXF⟩ := pencil_support_avoids_both hH hNo hx
    have hXG := (pencil_support_avoids_both hH hEG hx).2.2
    exact (List.mem_erase_of_ne hXG).mpr
      ((List.mem_erase_of_ne hXF).mpr ((List.mem_erase_of_ne hXE).mpr hX))
  have hDB : quadPencilSupport H f ⊆ D := by
    intro x hx
    obtain ⟨hX,hXF,hXE⟩ := pencil_support_avoids_both hH (no_common_quad_symm hNo) hx
    have hXG := (pencil_support_avoids_both hH hFG hx).2.2
    exact (List.mem_erase_of_ne hXG).mpr
      ((List.mem_erase_of_ne hXF).mpr ((List.mem_erase_of_ne hXE).mpr hX))
  have hDL : D.length=23 := by
    unfold D
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hfg)).mpr
      ((List.mem_erase_of_ne (Ne.symm heg)).mpr hg)),
      List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hef)).mpr hf),
      List.length_erase_of_mem he]
    change H.m-1-1-1=23
    rw [hm]
  have hInt := lists_intersection_size (pencil_support_nodup hH he) (pencil_support_nodup hH hf) hDA hDB
    (I:=commonPencilSupport H e f) (List.filter_sublist.nodup (pencil_support_nodup hH he))
    (fun x=>by simp [commonPencilSupport])
  rw [pencil_support_len he,pencil_support_len hf,hE,hF,hDL] at hInt
  have hB := cross_direction_capacity hH he hNo
  rw [hE,hF] at hB
  omega

private theorem degree2_pair_direction_at_most_forty {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) (hD : H.maxDegree=4)
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hef : e≠f)
    {z : Nat} (hz2 : H.degree z=2) (hze : z∈e) (hzf : z∈f) :
    (disjointOrderedQuads H).countP (crossDirection H e f)≤40 := by
  have hNo := no_common_quad_of_degree_two hH he hf hef hz2 hze hzf
  have hLow := common_pencil_lower hH he hf hef hNo
  have hHigh := cross_direction_capacity hH he hNo
  have hE := degree2_label_has_eight_quads hH ht hm hD he hze hz2
  have hF := degree2_label_has_eight_quads hH ht hm hD hf hzf hz2
  rw [hE,hF,hm] at hLow
  rw [hE,hF] at hHigh
  omega

private theorem countP_or_le {α : Type} (L : List α) (p q : α→Bool) :
    L.countP (fun x=>p x || q x)≤L.countP p+L.countP q := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> cases h' : q x <;> simp [h,h'] <;> omega

private theorem three_cross_directions {H : Hypergraph} (hH : H.Valid) {z : Nat}
    {e f g : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hg : g∈H.edges)
    (hZ : H.star z=[e,f,g]) {p : Nat×Nat} (hp : p∈disjointOrderedQuads H) :
    crossesPairPoint H p z =
      (crossDirection H e f p || crossDirection H f e p ||
       crossDirection H e g p || crossDirection H g e p ||
       crossDirection H f g p || crossDirection H g f p) := by
  obtain ⟨a,b⟩ := p
  have hD := (mem_disjointOrderedQuads hH).mp hp
  have hE : ¬(a∈e ∧ b∈e) := fun h=>hD.2.2.2 e he h.1 h.2
  have hF : ¬(a∈f ∧ b∈f) := fun h=>hD.2.2.2 f hf h.1 h.2
  have hG : ¬(a∈g ∧ b∈g) := fun h=>hD.2.2.2 g hg h.1 h.2
  apply Bool.eq_iff_iff.mpr
  simp only [crossesPairPoint,hZ,List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,
    Bool.or_eq_true,crossDirection,decide_eq_true_eq]
  grind

private theorem ordered_crossing_degree_two {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) {z : Nat} (hz : H.degree z=2) :
    (disjointOrderedQuads H).countP (fun p=>crossesPairPoint H p z)≤80 := by
  obtain ⟨e,f,hS,he,hf,hef,hze,hzf⟩ := star_of_degree_two hH hz
  have h1 := degree2_pair_direction_at_most_forty hH ht hm hD he hf hef hz hze hzf
  have h2 := degree2_pair_direction_at_most_forty hH ht hm hD hf he (Ne.symm hef) hz hzf hze
  have hh := countP_or_le (disjointOrderedQuads H) (crossDirection H e f) (crossDirection H f e)
  have hEq : (disjointOrderedQuads H).countP (fun p=>crossesPairPoint H p z) =
      (disjointOrderedQuads H).countP (fun p=>crossDirection H e f p || crossDirection H f e p) := by
    apply List.countP_congr
    intro p hp
    rw [crossed_equiv_of_two hH he hf hS hp]
  rw [hEq]
  omega

private theorem ordered_crossing_degree_three {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) {z : Nat} (hzV : z∈H.vertices) (hz : H.degree z=3) :
    (disjointOrderedQuads H).countP (fun p=>crossesPairPoint H p z)≤180 := by
  obtain ⟨e,f,g,hS⟩ := links_have_size3 (H:=H) (a:=z) ⟨hzV,hz⟩
  have ⟨he,hze⟩ := star_iff.mp (show e∈H.star z by rw [hS]; simp)
  have ⟨hf,hzf⟩ := star_iff.mp (show f∈H.star z by rw [hS]; simp)
  have ⟨hg,hzg⟩ := star_iff.mp (show g∈H.star z by rw [hS]; simp)
  have hN : ([e,f,g] : List (List Nat)).Nodup :=
    hS ▸ (List.filter_sublist.nodup hH.2.1 : (H.star z).Nodup)
  have hef : e≠f := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
  have heg : e≠g := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
  have hfg : f≠g := fun h=>(List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [h])
  have h1 := degree3_pair_direction_at_most_thirty hH ht hm hD he hf hg hef heg hfg hz hze hzf hzg
  have h2 := degree3_pair_direction_at_most_thirty hH ht hm hD hf he hg (Ne.symm hef) hfg heg hz hzf hze hzg
  have h3 := degree3_pair_direction_at_most_thirty hH ht hm hD he hg hf heg hef (Ne.symm hfg) hz hze hzg hzf
  have h4 := degree3_pair_direction_at_most_thirty hH ht hm hD hg he hf (Ne.symm heg) (Ne.symm hfg) hef hz hzg hze hzf
  have h5 := degree3_pair_direction_at_most_thirty hH ht hm hD hf hg he hfg (Ne.symm hef) (Ne.symm heg) hz hzf hzg hze
  have h6 := degree3_pair_direction_at_most_thirty hH ht hm hD hg hf he (Ne.symm hfg) (Ne.symm heg) (Ne.symm hef) hz hzg hzf hze
  let V := disjointOrderedQuads H
  let A := crossDirection H e f
  let B := crossDirection H f e
  let C := crossDirection H e g
  let D := crossDirection H g e
  let E := crossDirection H f g
  let F := crossDirection H g f
  let AB := fun p=>A p || B p
  let ABC := fun p=>AB p || C p
  let ABCD := fun p=>ABC p || D p
  let ABCDE := fun p=>ABCD p || E p
  let ABCDEF := fun p=>ABCDE p || F p
  have u1 : V.countP A≤30 := h1
  have u2 : V.countP B≤30 := h2
  have u3 : V.countP C≤30 := h3
  have u4 : V.countP D≤30 := h4
  have u5 : V.countP E≤30 := h5
  have u6 : V.countP F≤30 := h6
  have k1 : V.countP AB≤V.countP A+V.countP B := countP_or_le V A B
  have k2 : V.countP ABC≤V.countP AB+V.countP C := countP_or_le V AB C
  have k3 : V.countP ABCD≤V.countP ABC+V.countP D := countP_or_le V ABC D
  have k4 : V.countP ABCDE≤V.countP ABCD+V.countP E := countP_or_le V ABCD E
  have k5 : V.countP ABCDEF≤V.countP ABCDE+V.countP F := countP_or_le V ABCDE F
  have heq : V.countP (fun p=>crossesPairPoint H p z)=V.countP ABCDEF := by
    apply List.countP_congr
    intro p hp
    rw [three_cross_directions hH he hf hg hS hp]
  change V.countP _≤180
  rw [heq]
  omega

theorem total_cross_loss_bound_2960 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hD : H.maxDegree=4) (hn : H.n=63) :
    ((disjointOrderedQuads H).map (fun p=>crossLoss H p.1 p.2)).sum≤2960 := by
  let V := disjointOrderedQuads H
  let R := fun (p : Nat×Nat) x=>bothMeet H p.1 p.2 x && decide (H.degree x<4)
  change (V.map (fun p=>H.vertices.countP (R p))).sum≤2960
  rw [transpose V H.vertices R]
  have hPoint (x : Nat) (hx : x∈H.vertices) :
      V.countP (fun p=>R p x)≤(if decide (H.degree x=2) then 80 else 0)+
        (if decide (H.degree x=3) then 180 else 0) := by
    have hp := hA x hx
    have hu := degree_le_maxDegree H hx
    have hOne : H.degree x≠1 := fun hh=>no_degree_one_of_tau_nine hH ht hh
    have hCases : H.degree x=2 ∨ H.degree x=3 ∨ H.degree x=4 := by omega
    have hLower (h : H.degree x<4) :
        V.countP (fun p=>R p x)=V.countP (fun p=>crossesPairPoint H p x) := by
      apply List.countP_congr
      intro p _
      rw [dual_pair_cross_mixed]
      simp [R,h,bothMeet]
    rcases hCases with h2|h3|h4
    · rw [hLower (by omega)]
      simpa [h2] using ordered_crossing_degree_two hH ht hm hD h2
    · rw [hLower (by omega)]
      simpa [h3] using ordered_crossing_degree_three hH ht hm hD hx h3
    · simp [R,h4]
  have hSum := sum_map_le H.vertices (fun x=>V.countP (fun p=>R p x)) _ hPoint
  rw [sum_map_add,mul_indicator_sum,mul_indicator_sum] at hSum
  change _≤80*degreeCountOn H H.vertices 2+180*degreeCountOn H H.vertices 3 at hSum
  have ⟨_,h2,h3,_⟩ := original_26_4_63_degrees hH ht hA hm hD hn
  rw [h2,h3] at hSum
  exact hSum

theorem packing_census_ge_1300 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hD : H.maxDegree=4) (hn : H.n=63) :
    1300≤(canonicalThreeQuads H).length :=
  packing_census_ge_1300_from_cross_loss hH ht hA hm hD hn
    (total_cross_loss_bound_2960 hH ht hA hm hD hn)

#print axioms total_cross_loss_bound_2960
#print axioms packing_census_ge_1300

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

private theorem pencil_meeting_count_exact {H : Hypergraph} (hH : H.Valid)
    {x : Nat} (hx : x∈quadPoints H) :
    (meetingQuadPoints H (quadPoints H) x).length =
      1+((H.star x).map (fun e=>qdegree H e-1)).sum := by
  let P := quadPoints H
  let W := (H.star x).flatMap (fun e=>(pencilsAt P e).erase x)
  have hP : P.Nodup := List.filter_sublist.nodup hH.1
  have hWN : W.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup hH.2.1)
    · exact fun _ _=> (List.filter_sublist.nodup hP).erase x
    · intro e he f hf hn y hye hyf
      have ⟨hyne,hyE⟩ := (List.filter_sublist.nodup hP :
        (pencilsAt P e).Nodup).mem_erase_iff.mp hye
      have hyF := ((List.filter_sublist.nodup hP :
        (pencilsAt P f).Nodup).mem_erase_iff.mp hyf).2
      have ⟨heH,hxe⟩ := star_iff.mp he
      have ⟨hfH,hxf⟩ := star_iff.mp hf
      exact hn (common_edge_unique hH (Ne.symm hyne) heH hfH hxe (pencil_info.mp hyE).2 hxf
        (pencil_info.mp hyF).2).symm
  have hX : x∉W := by
    intro hh
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hh
    exact ((List.filter_sublist.nodup hP : (pencilsAt P e).Nodup).mem_erase_iff.mp he).1 rfl
  have hB : (meetingQuadPoints H P x).Nodup := List.filter_sublist.nodup hP
  have hPerm : (meetingQuadPoints H P x).Perm (x::W) := by
    apply (List.perm_ext_iff_of_nodup hB (List.nodup_cons.mpr ⟨hX,hWN⟩)).mpr
    intro y
    constructor
    · intro hy
      by_cases h : y=x
      · exact List.mem_cons.mpr (Or.inl h)
      · obtain ⟨e,he,hxe,hye⟩ := mixedPoint_has_common.mp (List.mem_filter.mp hy).2
        have hY : y∈(pencilsAt P e).erase x :=
          (List.mem_erase_of_ne h).mpr (pencil_info.mpr ⟨(List.mem_filter.mp hy).1,hye⟩)
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,star_iff.mpr ⟨he,hxe⟩,hY⟩))
    · intro hy
      rcases List.mem_cons.mp hy with rfl|hy
      · have hPos : 0<H.degree y := by rw [(quad_mem.mp hx).2]; decide
        obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hPos
        have hxE := decide_eq_true_eq.mp hxe
        exact List.mem_filter.mpr ⟨hx,mixedPoint_has_common.mpr ⟨e,he,hxE,hxE⟩⟩
      · obtain ⟨e,he,hY⟩ := List.mem_flatMap.mp hy
        have ⟨hyP,hye⟩ := pencil_info.mp (List.mem_of_mem_erase hY)
        have ⟨heH,hxe⟩ := star_iff.mp he
        exact List.mem_filter.mpr ⟨hyP,mixedPoint_has_common.mpr ⟨e,heH,hxe,hye⟩⟩
  have hW : W.length=((H.star x).map (fun e=>qdegree H e-1)).sum := by
    unfold W
    rw [List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have hxE : x∈pencilsAt P e := pencil_info.mpr ⟨hx,(star_iff.mp he).2⟩
    rw [List.length_erase_of_mem hxE]
    change ((quadPoints H).filter (fun y=>decide (y∈e))).length-1=qdegree H e-1
    rw [←List.countP_eq_length_filter]
    rfl
  have hh := hPerm.length_eq
  rw [List.length_cons,hW] at hh
  change (meetingQuadPoints H P x).length=1+((H.star x).map (fun e=>qdegree H e-1)).sum
  omega

private theorem exceptional_quad_graph_degree_cap {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hAct : H.Active) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    {a z : Nat} (ha : a∈quadPoints H) (hz : H.degree z=2)
    {e : List Nat} (he : e∈H.star a) (hze : z∈e) : quadGraphDegree H a≤20 := by
  have hP := original_quad_count_46 hH ht hAct hm hd hn
  have hPart := complete_mixed_partition (H:=H) (quadPoints H) a
  have hQe := degree2_label_has_eight_quads hH ht hm hd (star_iff.mp he).1 hze hz
  have hMeet := pencil_meeting_count_exact hH ha
  have hs (f : List Nat) (hf : f∈H.star a) : 6+(if decide (f=e) then 1 else 0)≤qdegree H f-1 := by
    have hLocal := (original_26_quad_on_label hH ht hm hd (star_iff.mp hf).1).2.1
    by_cases hh : f=e
    · subst f
      simp [hQe]
    · simp [hh]
      omega
  have hSum := sum_map_le (H.star a) (fun f=>6+(if decide (f=e) then 1 else 0)) (fun f=>qdegree H f-1) hs
  have hE := count_eq_for_nodup (List.filter_sublist.nodup hH.2.1 : (H.star a).Nodup) he
  change (H.star a).countP (fun f=>decide (f=e))=1 at hE
  rw [sum_map_add,sum_map_const] at hSum
  change (H.star a).length*6+((H.star a).map (fun f=>if decide (f=e) then 1 else 0)).sum≤_ at hSum
  rw [mul_indicator_sum,Nat.one_mul,hE,star_len,(quad_mem.mp ha).2] at hSum
  change (quadPoints H).length=(meetingQuadPoints H (quadPoints H) a).length+quadGraphDegree H a at hPart
  omega

private theorem small_erased_covers_each_line {H : Hypergraph} {Q : List Nat} {z : Nat}
    (hz : smallErased H Q z=true) {e : List Nat} (he : e∈H.star z) :
    ∃ a∈Q, a∈e := by
  have hZero := (decide_eq_true_eq.mp hz).2
  have heH := star_iff.mp he
  classical
  by_cases hh : ∃ a∈Q,a∈e
  · exact hh
  · exfalso
    have hE : e∈(clear H Q).edges := (mem_clear_edges H Q e).mpr
      ⟨heH.1,fun a ha hae=>hh ⟨a,ha,hae⟩⟩
    have hPos : 0<(clear H Q).degree z := List.countP_pos_iff.mpr ⟨e,hE,decide_eq_true heH.2⟩
    omega

private theorem three_distinct_points_determine_canon {H : Hypergraph} {Q R : List Nat}
    (hQ : Q∈canonicalThreeQuads H) (hR : R∈canonicalThreeQuads H)
    {a b c : Nat} (hN : ([a,b,c] : List Nat).Nodup)
    (hSQ : ([a,b,c] : List Nat) ⊆ Q) (hSR : ([a,b,c] : List Nat) ⊆ R) : Q=R := by
  have ⟨hQ3,hQP⟩ := canonical_three_quads_are_packed hQ
  have ⟨hR3,hRP⟩ := canonical_three_quads_are_packed hR
  have hLQ : ([a,b,c] : List Nat).length=Q.length := hQ3.symm
  have hLR : ([a,b,c] : List Nat).length=R.length := hR3.symm
  have hP (L : List Nat) (hL : L.Nodup) (hS : ([a,b,c] : List Nat) ⊆ L)
      (hLen : ([a,b,c] : List Nat).length=L.length) : ([a,b,c] : List Nat).Perm L :=
    (List.perm_ext_iff_of_nodup hN hL).mpr
      (fun _=>⟨fun h=>hS h,fun h=>RainbowB49.reverse_subset_same_length hN hS hLen h⟩)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂=>Nat.le_antisymm h₁ h₂)
    (canon_sorted hQ) (canon_sorted hR)
    ((hP Q (quad_packing_nodup hQP) hSQ hLQ).symm.trans (hP R (quad_packing_nodup hRP) hSR hLR))

theorem pair_erasure_bound_checked {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hAct : H.Active) (hm : H.m=26) (hD : H.maxDegree=4) (hn : H.n=63) :
    PairErasureBound H := by
  intro z hz hz2
  obtain ⟨e,f,hStar,he,hf,hef,hze,hzf⟩ := star_of_degree_two hH hz2
  let L := (canonicalThreeQuads H).filter (fun Q=>smallErased H Q z)
  let V := (disjointOrderedQuads H).filter (crossDirection H e f)
  let Targets := V.flatMap (fun p=>(commonNeighbors H p.1 p.2).map (fun c=>(p.1,p.2,c)))
  have hL : L.Nodup := List.filter_sublist.nodup (canonical_three_quads_nodup hH)
  have hV40 : V.length≤40 := by
    rw [←List.countP_eq_length_filter]
    exact degree2_pair_direction_at_most_forty hH ht hm hD he hf hef hz2 hze hzf
  have hTarget (Q : List Nat) (hQ : Q∈L) : ∃ t∈Targets,
      ([t.1,t.2.1,t.2.2] : List Nat).Nodup ∧ ([t.1,t.2.1,t.2.2] : List Nat) ⊆ Q := by
    obtain ⟨hQin,hErase⟩ := List.mem_filter.mp hQ
    have ⟨hQ3,hQP⟩ := canonical_three_quads_are_packed hQin
    have hEs : e∈H.star z := by simp [hStar]
    have hFs : f∈H.star z := by simp [hStar]
    obtain ⟨a,ha,haE⟩ := small_erased_covers_each_line hErase hEs
    obtain ⟨b,hb,hbF⟩ := small_erased_covers_each_line hErase hFs
    have haQ := quad_mem.mpr (hQP.1 a ha)
    have hbQ := quad_mem.mpr (hQP.1 b hb)
    have hab : a≠b := fun h=>
      no_common_quad_of_degree_two hH he hf hef hz2 hze hzf a
        (quad_in_line_iff.mpr ⟨haQ,haE⟩) (quad_in_line_iff.mpr ⟨haQ,h.symm ▸ hbF⟩)
    have hAB := quad_packing_disjoint hQP ha hb hab
    have hC : ∃ c∈Q,c≠a ∧ c≠b := by
      classical
      by_cases h : ∃ c∈Q,c≠a ∧ c≠b
      · exact h
      · exfalso
        have hSub : Q ⊆ [a,b] := by
          intro y hy
          by_cases hA : y=a
          · simp [hA]
          by_cases hB : y=b
          · simp [hB]
          exact False.elim (h ⟨y,hy,hA,hB⟩)
        have hh := (quad_packing_nodup hQP).length_le_of_subset hSub
        rw [hQ3] at hh
        simp only [List.length_cons,List.length_nil] at hh
        omega
    obtain ⟨c,hc,hca,hcb⟩ := hC
    have hcQ := quad_mem.mpr (hQP.1 _ hc)
    have hAC := quad_packing_disjoint hQP ha hc (Ne.symm hca)
    have hBC := quad_packing_disjoint hQP hb hc (Ne.symm hcb)
    refine ⟨(a,b,c),?_,by simp [hab,Ne.symm hca,Ne.symm hcb],?_⟩
    · exact List.mem_flatMap.mpr
        ⟨(a,b),List.mem_filter.mpr ⟨(mem_disjointOrderedQuads hH).mpr ⟨haQ,hbQ,hab,hAB⟩,
          decide_eq_true ⟨haE,hbF⟩⟩,
          List.mem_map.mpr ⟨c,common_neighbors_mem.mpr ⟨hcQ,hAC,hBC⟩,rfl⟩⟩
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
  let pick (Q : List Nat) : Nat×Nat×Nat := if h : Q∈L then Classical.choose (hTarget Q h) else (0,0,0)
  have hPick (Q : List Nat) (hQ : Q∈L) :
      pick Q∈Targets ∧ ([ (pick Q).1,(pick Q).2.1,(pick Q).2.2] : List Nat).Nodup ∧
      ([ (pick Q).1,(pick Q).2.1,(pick Q).2.2] : List Nat) ⊆ Q := by
    simpa only [pick,dite_eq_left hQ] using Classical.choose_spec (hTarget Q hQ)
  have hPickN : (L.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hL).imp_of_mem
    intro Q R hQ hR hne heq
    have hQP := hPick Q hQ
    have hRP := hPick R hR
    rw [←heq] at hRP
    exact hne (three_distinct_points_determine_canon (List.mem_filter.mp hQ).1
      (List.mem_filter.mp hR).1 hQP.2.1 hQP.2.2 hRP.2.2)
  have hBound := hPickN.length_le_of_subset (l₂:=Targets) (fun _ h=>by
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
    exact (hPick Q hQ).1)
  rw [List.length_map] at hBound
  have hTL : Targets.length≤360 := by
    change (V.flatMap (fun p=>(commonNeighbors H p.1 p.2).map (fun c=>(p.1,p.2,c)))).length≤360
    rw [List.length_flatMap]
    have hM (p : Nat×Nat) (hp : p∈V) : commonQuadNeighbors H p.1 p.2≤9 := by
      obtain ⟨a,b⟩ := p
      change commonQuadNeighbors H a b≤9
      obtain ⟨ha,hb,_,hAB⟩ := (mem_disjointOrderedQuads hH).mp (List.mem_filter.mp hp).1
      have ⟨haE,hbF⟩ : a∈e ∧ b∈f := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      have hA20 := exceptional_quad_graph_degree_cap hH ht hAct hm hD hn ha hz2 (star_iff.mpr ⟨he,haE⟩) hze
      have hB20 := exceptional_quad_graph_degree_cap hH ht hAct hm hD hn hb hz2 (star_iff.mpr ⟨hf,hbF⟩) hzf
      have hN := original_quad_count_46 hH ht hAct hm hD hn
      have hEq := quad_common_count_identity hH hD hN ha hb hAB
      have hh : 0<crossLoss H a b :=
        List.countP_pos_iff.mpr ⟨z,hz,(Bool.and_eq_true _ _).mpr
          ⟨(Bool.and_eq_true _ _).mpr ⟨mixedPoint_has_common.mpr ⟨e,he,haE,hze⟩,
            mixedPoint_has_common.mpr ⟨f,hf,hbF,hzf⟩⟩,decide_eq_true (by omega)⟩⟩
      omega
    have hSum := sum_map_le V
      (fun p=>((commonNeighbors H p.1 p.2).map (fun c=>(p.1,p.2,c))).length) (fun _=>9)
      (fun p hp=>by rw [List.length_map]; exact hM p hp)
    rw [sum_map_const] at hSum
    omega
  rw [smallErasureMultiplicity,List.countP_eq_length_filter]
  exact Nat.le_trans hBound hTL

#print axioms pair_erasure_bound_checked

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

private def pencilAvoiding (H : Hypergraph) (a : Nat) (f : List Nat) : List Nat :=
  (lineQuadPoints H f).filter (fun b=> !(H.mixedPoint a b))

private def pencilContacts (H : Hypergraph) (a : Nat) (f : List Nat) : Nat :=
  (H.star a).countP (fun e=>decide (e∈quadPencilSupport H f))

private theorem pencil_contact_partition {H : Hypergraph} (hH : H.Valid)
    {a : Nat} {f : List Nat} (hf : f∈H.edges) (haf : a∉f) :
    pencilContacts H a f+(pencilAvoiding H a f).length=qdegree H f := by
  classical
  let G := (H.star a).filter (fun e=>decide (e∈quadPencilSupport H f))
  let M := (lineQuadPoints H f).filter (fun b=>H.mixedPoint a b)
  have hA (e : List Nat) (he : e∈G) : ∃ b∈M,b∈e := by
    obtain ⟨hE,hSup⟩ := List.mem_filter.mp he
    have ⟨b,hb,heH,_,hbe⟩ := pencil_support_owner hH (decide_eq_true_eq.mp hSup)
    exact ⟨b,List.mem_filter.mpr ⟨hb,mixedPoint_has_common.mpr ⟨e,heH,(star_iff.mp hE).2,hbe⟩⟩,hbe⟩
  let p (e : List Nat) : Nat := if he : e∈G then Classical.choose (hA e he) else 0
  have hP (e : List Nat) (he : e∈G) : p e∈M ∧ p e∈e := by
    simpa only [p,dite_eq_left he] using Classical.choose_spec (hA e he)
  have hG : G.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1)
  have hN : (G.map p).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hG).imp_of_mem
    intro e g he hg hn heq
    have hE := star_iff.mp (List.mem_filter.mp he).1
    have hF := star_iff.mp (List.mem_filter.mp hg).1
    have hpe := hP e he
    have hpg := hP g hg
    have hbF := (quad_in_line_iff.mp (List.mem_filter.mp hpe.1).1).2
    have hne : a≠p e := fun h=>haf (h ▸ hbF)
    exact hn (common_edge_unique hH hne hE.1 hF.1 hE.2 hpe.2 hF.2 (heq.symm ▸ hpg.2)).symm
  have hM : M.Nodup := List.filter_sublist.nodup (line_quad_points_nodup hH f)
  have hPerm : (G.map p).Perm M := by
    apply (List.perm_ext_iff_of_nodup hN hM).mpr
    intro b
    constructor
    · intro hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      exact (hP e he).1
    · intro hb
      obtain ⟨hbF,hbA⟩ := List.mem_filter.mp hb
      have hBF := (quad_in_line_iff.mp hbF).2
      obtain ⟨e,he,hae,hbe⟩ := mixedPoint_has_common.mp hbA
      have hne : e≠f := fun hh=>haf (hh ▸ hae)
      have hePS : e∈quadPencilSupport H f := by
        exact List.mem_flatMap.mpr ⟨b,hbF,(List.mem_erase_of_ne hne).mpr (star_iff.mpr ⟨he,hbe⟩)⟩
      have heG : e∈G := List.mem_filter.mpr ⟨star_iff.mpr ⟨he,hae⟩,decide_eq_true hePS⟩
      have hbq := (hP e heG).1
      have hbqF := (quad_in_line_iff.mp (List.mem_filter.mp hbq).1).2
      have hEq := at_most_one_common hH he hf hne (hP e heG).2 hbe hbqF hBF
      exact List.mem_map.mpr ⟨e,heG,hEq⟩
  have hp := hPerm.length_eq
  rw [List.length_map] at hp
  have hGcount : G.length=pencilContacts H a f := List.countP_eq_length_filter.symm
  have hPart := List.countP_eq_countP_filter_add (lineQuadPoints H f) (fun _=>true) (H.mixedPoint a)
  have hTrue (L : List Nat) : L.countP (fun _=>true)=L.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rw [hTrue,hTrue,hTrue] at hPart
  change (lineQuadPoints H f).length=M.length+(pencilAvoiding H a f).length at hPart
  rw [←hp,hGcount] at hPart
  change ((quadPoints H).filter (fun x=>decide (x∈f))).length=_ at hPart
  rw [←List.countP_eq_length_filter] at hPart
  exact hPart.symm

private def pencilDeficit (H : Hypergraph) (a : Nat) (f : List Nat) : Nat :=
  3-pencilContacts H a f

private theorem pencil_contact_at_most_three {H : Hypergraph} (hH : H.Valid) {a : Nat}
    {e f : List Nat} (he : e∈H.edges) (ha : a∈lineQuadPoints H e) (hNo : NoCommonQuad H e f) :
    pencilContacts H a f≤3 := by
  have hAE : e∈H.star a := star_iff.mpr ⟨he,(quad_in_line_iff.mp ha).2⟩
  have hE : e∉quadPencilSupport H f := fun h=>
    (pencil_support_avoids_both hH (no_common_quad_symm hNo) h).2.2 rfl
  have hPL : ((H.star a).erase e).length=3 := by
    rw [List.length_erase_of_mem hAE,star_len,(quad_mem.mp (quad_in_line_iff.mp ha).1).2]
  have hZ := countP_erase_irrelevant (fun l=>decide (l∈quadPencilSupport H f)) hAE (decide_eq_false hE)
  unfold pencilContacts
  rw [←hZ]
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq hPL)

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common

private theorem degree3_pair_overlap_at_least_nineteen {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) (hD : H.maxDegree=4)
    {e f g : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (hg : g∈H.edges)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g)
    {z : Nat} (hz3 : H.degree z=3) (hze : z∈e) (hzf : z∈f) (hzg : z∈g) :
    19≤(commonPencilSupport H e f).length := by
  have hSmall : H.degree z<4 := by omega
  have hNo := no_common_quad_of_small hH he hf hef hSmall hze hzf
  have hEG := no_common_quad_of_small hH he hg heg hSmall hze hzg
  have hFG := no_common_quad_of_small hH hf hg hfg hSmall hzf hzg
  have hE := degree3_label_has_seven_quads hH ht hm hD he hze hz3
  have hF := degree3_label_has_seven_quads hH ht hm hD hf hzf hz3
  let D := ((H.edges.erase e).erase f).erase g
  have hDA : quadPencilSupport H e ⊆ D := by
    intro x hx
    obtain ⟨hX,hXE,hXF⟩ := pencil_support_avoids_both hH hNo hx
    have hXG := (pencil_support_avoids_both hH hEG hx).2.2
    exact (List.mem_erase_of_ne hXG).mpr
      ((List.mem_erase_of_ne hXF).mpr ((List.mem_erase_of_ne hXE).mpr hX))
  have hDB : quadPencilSupport H f ⊆ D := by
    intro x hx
    obtain ⟨hX,hXF,hXE⟩ := pencil_support_avoids_both hH (no_common_quad_symm hNo) hx
    have hXG := (pencil_support_avoids_both hH hFG hx).2.2
    exact (List.mem_erase_of_ne hXG).mpr
      ((List.mem_erase_of_ne hXF).mpr ((List.mem_erase_of_ne hXE).mpr hX))
  have hDL : D.length=23 := by
    unfold D
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hfg)).mpr
      ((List.mem_erase_of_ne (Ne.symm heg)).mpr hg)),
      List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hef)).mpr hf),
      List.length_erase_of_mem he]
    change H.m-1-1-1=23
    rw [hm]
  have hh := lists_intersection_size (pencil_support_nodup hH he)
    (pencil_support_nodup hH hf) hDA hDB (I:=commonPencilSupport H e f)
    (List.filter_sublist.nodup (pencil_support_nodup hH he))
    (fun _=>by simp [commonPencilSupport])
  rw [pencil_support_len he,pencil_support_len hf,hE,hF,hDL] at hh
  omega

private theorem pencil_deficit_sum_at_most_two {H : Hypergraph} (hH : H.Valid)
    {e f : List Nat} (he : e∈H.edges) (hNo : NoCommonQuad H e f) (he7 : qdegree H e=7)
    (hOverlap : 19≤(commonPencilSupport H e f).length) :
    ((lineQuadPoints H e).map (fun a=>pencilDeficit H a f)).sum≤2 := by
  let P := lineQuadPoints H e
  have hP7 : P.length=7 := by
    change ((quadPoints H).filter (fun a=>decide (a∈e))).length=7
    rw [←List.countP_eq_length_filter]
    exact he7
  have hSym := no_common_quad_symm hNo
  have hE : e∉quadPencilSupport H f := fun h=>(pencil_support_avoids_both hH hSym h).2.2 rfl
  have hInt : (commonPencilSupport H e f).length=((P.map (fun a=>pencilContacts H a f))).sum := by
    rw [commonPencilSupport,←List.countP_eq_length_filter]
    change (P.flatMap (fun a=>(H.star a).erase e)).countP (fun g=>decide (g∈quadPencilSupport H f))=_
    rw [List.countP_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    change ((H.star a).erase e).countP (fun k=>decide (k∈quadPencilSupport H f))=pencilContacts H a f
    have hAE : e∈H.star a := star_iff.mpr ⟨he,(quad_in_line_iff.mp ha).2⟩
    exact countP_erase_irrelevant _ hAE (decide_eq_false hE)
  have hPer (a : Nat) (ha : a∈P) : pencilDeficit H a f+pencilContacts H a f=3 := by
    have hCap := pencil_contact_at_most_three hH he ha hNo
    unfold pencilDeficit
    omega
  have hh := congrArg List.sum (List.map_congr_left (l:=P) hPer)
  rw [sum_map_add,sum_map_const,←hInt,hP7] at hh
  exact (show ((P.map (fun a=>pencilDeficit H a f))).sum≤2 by omega)

private theorem avoiding_pencil_exact {H : Hypergraph} (hH : H.Valid) {a : Nat}
    {e f : List Nat} (he : e∈H.edges) (hf : f∈H.edges) (ha : a∈lineQuadPoints H e)
    (hNo : NoCommonQuad H e f) (hf7 : qdegree H f=7) :
    (pencilAvoiding H a f).length=4+pencilDeficit H a f := by
  have haf : a∉f := fun h=>hNo a ha (quad_in_line_iff.mpr ⟨(quad_in_line_iff.mp ha).1,h⟩)
  have hEq := pencil_contact_partition hH hf haf
  have hCap := pencil_contact_at_most_three hH he ha hNo
  rw [hf7] at hEq
  unfold pencilDeficit
  omega

private theorem sum_prod_le_prod_sums {α : Type} (L : List α) (p q : α→Nat) :
    (L.map (fun x=>p x*q x)).sum≤(L.map p).sum*(L.map q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
    omega

theorem triple_erasure_bound_checked {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hD : H.maxDegree=4) : TripleErasureBound H := by
  intro z hz hz3
  obtain ⟨e,f,g,hStar⟩ := links_have_size3 (H:=H) (a:=z) ⟨hz,hz3⟩
  have ⟨he,hze⟩ := star_iff.mp (show e∈H.star z by rw [hStar]; simp)
  have ⟨hf,hzf⟩ := star_iff.mp (show f∈H.star z by rw [hStar]; simp)
  have ⟨hg,hzg⟩ := star_iff.mp (show g∈H.star z by rw [hStar]; simp)
  have hN : ([e,f,g] : List (List Nat)).Nodup :=
    hStar ▸ (List.filter_sublist.nodup hH.2.1 : (H.star z).Nodup)
  have hef : e≠f := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
  have heg : e≠g := fun h=>(List.nodup_cons.mp hN).1 (by simp [h])
  have hfg : f≠g := fun h=>(List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [h])
  have hSmall : H.degree z<4 := by omega
  have hNoEF := no_common_quad_of_small hH he hf hef hSmall hze hzf
  have hNoEG := no_common_quad_of_small hH he hg heg hSmall hze hzg
  have hNoFG := no_common_quad_of_small hH hf hg hfg hSmall hzf hzg
  have hE7 := degree3_label_has_seven_quads hH ht hm hD he hze hz3
  have hF7 := degree3_label_has_seven_quads hH ht hm hD hf hzf hz3
  have hG7 := degree3_label_has_seven_quads hH ht hm hD hg hzg hz3
  have hEF := degree3_pair_overlap_at_least_nineteen hH ht hm hD he hf hg hef heg hfg hz3 hze hzf hzg
  have hEG := degree3_pair_overlap_at_least_nineteen hH ht hm hD he hg hf heg hef (Ne.symm hfg) hz3 hze hzg hzf
  let P := lineQuadPoints H e
  let L := (canonicalThreeQuads H).filter (fun Q=>smallErased H Q z)
  let Targets := P.flatMap (fun a=>(pencilAvoiding H a f).flatMap
    (fun b=>(pencilAvoiding H a g).map (fun c=>(a,b,c))))
  have hL : L.Nodup := List.filter_sublist.nodup (canonical_three_quads_nodup hH)
  have hTarget (Q : List Nat) (hQ : Q∈L) : ∃ t∈Targets,
      ([t.1,t.2.1,t.2.2] : List Nat).Nodup ∧ ([t.1,t.2.1,t.2.2] : List Nat) ⊆ Q := by
    obtain ⟨hQin,hErase⟩ := List.mem_filter.mp hQ
    have ⟨hQ3,hQP⟩ := canonical_three_quads_are_packed hQin
    have hEs : e∈H.star z := by simp [hStar]
    have hFs : f∈H.star z := by simp [hStar]
    have hGs : g∈H.star z := by simp [hStar]
    obtain ⟨a,ha,haE⟩ := small_erased_covers_each_line hErase hEs
    obtain ⟨b,hb,hbF⟩ := small_erased_covers_each_line hErase hFs
    obtain ⟨c,hc,hcG⟩ := small_erased_covers_each_line hErase hGs
    have haQ := quad_mem.mpr (hQP.1 a ha)
    have hbQ := quad_mem.mpr (hQP.1 b hb)
    have hcQ := quad_mem.mpr (hQP.1 c hc)
    have hab : a≠b := fun h=>hNoEF a (quad_in_line_iff.mpr ⟨haQ,haE⟩)
      (quad_in_line_iff.mpr ⟨haQ,h.symm ▸ hbF⟩)
    have hac : a≠c := fun h=>hNoEG a (quad_in_line_iff.mpr ⟨haQ,haE⟩)
      (quad_in_line_iff.mpr ⟨haQ,h.symm ▸ hcG⟩)
    have hbc : b≠c := fun h=>hNoFG b (quad_in_line_iff.mpr ⟨hbQ,hbF⟩)
      (quad_in_line_iff.mpr ⟨hbQ,h.symm ▸ hcG⟩)
    have hAB := quad_packing_disjoint hQP ha hb hab
    have hAC := quad_packing_disjoint hQP ha hc hac
    have hB : b∈pencilAvoiding H a f := List.mem_filter.mpr
      ⟨quad_in_line_iff.mpr ⟨hbQ,hbF⟩,by simp [no_mix_iff.mpr hAB]⟩
    have hC : c∈pencilAvoiding H a g := List.mem_filter.mpr
      ⟨quad_in_line_iff.mpr ⟨hcQ,hcG⟩,by simp [no_mix_iff.mpr hAC]⟩
    refine ⟨(a,b,c),List.mem_flatMap.mpr ⟨a,quad_in_line_iff.mpr ⟨haQ,haE⟩,
      List.mem_flatMap.mpr ⟨b,hB,List.mem_map.mpr ⟨c,hC,rfl⟩⟩⟩,by simp [hab,hac,hbc],?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  let pick (Q : List Nat) : Nat×Nat×Nat := if h : Q∈L then Classical.choose (hTarget Q h) else (0,0,0)
  have hPick (Q : List Nat) (hQ : Q∈L) :
      pick Q∈Targets ∧ ([ (pick Q).1,(pick Q).2.1,(pick Q).2.2] : List Nat).Nodup ∧
      ([ (pick Q).1,(pick Q).2.1,(pick Q).2.2] : List Nat) ⊆ Q := by
    simpa only [pick,dite_eq_left hQ] using Classical.choose_spec (hTarget Q hQ)
  have hPickN : (L.map pick).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hL).imp_of_mem
    intro Q R hQ hR hne heq
    have hQP := hPick Q hQ
    have hRP := hPick R hR
    rw [←heq] at hRP
    exact hne (three_distinct_points_determine_canon (List.mem_filter.mp hQ).1
      (List.mem_filter.mp hR).1 hQP.2.1 hQP.2.2 hRP.2.2)
  have hBound := hPickN.length_le_of_subset (l₂:=Targets) (fun _ h=>by
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
    exact (hPick Q hQ).1)
  rw [List.length_map] at hBound
  let E := fun a=>pencilDeficit H a f
  let G := fun a=>pencilDeficit H a g
  have hE2 : (P.map E).sum≤2 := pencil_deficit_sum_at_most_two hH he hNoEF hE7 hEF
  have hG2 : (P.map G).sum≤2 := pencil_deficit_sum_at_most_two hH he hNoEG hE7 hEG
  have hP7 : P.length=7 := by
    change ((quadPoints H).filter (fun a=>decide (a∈e))).length=7
    rw [←List.countP_eq_length_filter]
    exact hE7
  have hProd := sum_prod_le_prod_sums P E G
  have hProd4 : (P.map (fun a=>E a*G a)).sum≤4 :=
    Nat.le_trans hProd (Nat.mul_le_mul hE2 hG2)
  have hTargetLength : Targets.length=(P.map (fun a=>(4+E a)*(4+G a))).sum := by
    unfold Targets
    rw [List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [List.length_flatMap]
    have hMap : ∀ b∈pencilAvoiding H a f,
        ((pencilAvoiding H a g).map (fun c=>(a,b,c))).length=(pencilAvoiding H a g).length := by
      intro _ _
      rw [List.length_map]
    rw [List.map_congr_left hMap,sum_map_const,avoiding_pencil_exact hH he hf ha hNoEF hF7,
      avoiding_pencil_exact hH he hg ha hNoEG hG7]
  have hTL : Targets.length≤132 := by
    rw [hTargetLength]
    have hExpand (a : Nat) (_ : a∈P) :
        (4+E a)*(4+G a)=16+4*E a+4*G a+E a*G a := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
      omega
    rw [List.map_congr_left hExpand,sum_map_add,sum_map_add,sum_map_add,sum_map_const,
      sum_map_mul_left,sum_map_mul_left,hP7]
    omega
  rw [smallErasureMultiplicity,List.countP_eq_length_filter]
  exact Nat.le_trans hBound hTL

theorem dense_packing_averages_checked {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hA : H.Active) (hm : H.m=26) (hD : H.maxDegree=4) (hn : H.n=63) :
    DensePackingAverages H :=
  dense_packing_averages_of_census hH ht hA hm hD hn (packing_census_ge_1300 hH ht hA hm hD hn)
    (pair_erasure_bound_checked hH ht hA hm hD hn) (triple_erasure_bound_checked hH ht hm hD)

#print axioms triple_erasure_bound_checked
#print axioms dense_packing_averages_checked

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry

/-- Only the original no-four-quad packing obstruction and the
    independent dense14 matcher remain as named inputs. -/
theorem eliminate_26_4_63_from_no_four_and_dense14 (hMatcher : Dense14Matcher) {H : Hypergraph}
    (hH : H.Valid) (hA : H.Active) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4) (hn : H.n=63)
    (hNo : B50Common.NoFourQuadPacking H) : False :=
  eliminate_26_4_63_from_averages hMatcher hH ht hm hd hn hNo (dense_packing_averages_checked hH ht hA hm hd hn)

#print axioms eliminate_26_4_63_from_no_four_and_dense14
end ShanRankNineArithmetic.B51Geometry
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
def triples7 (K : Hypergraph) := K.vertices.filter (fun x=>decide (K.degree x=3))
theorem mem_triples7 {K : Hypergraph} {x : Nat} : x∈triples7 K ↔ x∈K.vertices ∧ K.degree x=3 := by simp [triples7]
theorem residual_10_degree_le_three {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    let K := clear H Q
    K.Valid ∧ K.m=10 ∧ (∀ x,K.degree x≤3) := by
  let K := clear H Q
  have hK := clear_valid hH Q
  have hmK : K.m=10 := by
    have hh := quad_clear_count hH hQ
    change K.m+4*Q.length=H.m at hh
    omega
  obtain ⟨t,htK⟩ := exists_tau hK
  have hL := cover_lift_clear hH ht (fun x hx=>(hQ.1 x hx).1) htK
  refine ⟨hK,hmK,?_⟩
  intro x
  by_cases hD : K.degree x≤3
  · exact hD
  · exfalso
    have hp : 0<K.degree x := by omega
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hp
    have hxK := (hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)
    have hBound := tau_le_delete_pairing hK htK hxK
    change t≤1+(K.m-K.degree x+1)/2 at hBound
    change 9≤t+Q.length at hL
    omega
theorem residual_10_degree_balance {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (hD : ∀ x,K.degree x≤3) {e : List Nat} (he : e∈K.edges) :
    degreeCountOn K e 3=degreeCountOn K e 1 := by
  have hB : ∀ x∈e,1≤K.degree x ∧ K.degree x≤5 := by
    intro x hx
    have hp : 0<K.degree x := List.countP_pos_iff.mpr ⟨e,he,decide_eq_true hx⟩
    have hu := hD x
    omega
  have hg {p : Nat} (hp : 3<p) : degreeCountOn K e p=0 := by
    apply List.countP_eq_zero.mpr
    intro x _ heq
    have hh := hD x
    have hE : K.degree x=p := decide_eq_true_eq.mp heq
    omega
  have h0 := degree_weight_1_to_5 K e (fun _=>1) hB
  have h1 := degree_weight_1_to_5 K e (fun x=>x) hB
  rw [sum_map_const,Nat.mul_one,(hK.2.2.1 e he).2.1,hg (by decide : 3<4),hg (by decide : 3<5)] at h0
  rw [degree_sum_on_edge hK he,hmK,hg (by decide : 3<4),hg (by decide : 3<5)] at h1
  omega
theorem residual_10_triples_intersect {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {x y : Nat} (hx : x∈triples7 (clear H Q)) (hy : y∈triples7 (clear H Q)) :
    ∃ e∈(clear H Q).edges, x∈e ∧ y∈e := by
  let K := clear H Q
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have hx3 : K.degree x=3 := (mem_triples7.mp hx).2
  have hy3 : K.degree y=3 := (mem_triples7.mp hy).2
  apply Classical.byContradiction
  intro hNone
  let W := Q.flatMap H.star
  let V := K.star x ++ K.star y
  let S := x::y::Q
  have hW := quad_packing_stars_perm_outside hH hQ
  have hWV : ∀ e∈W,e∈H.edges ∧ e∉K.edges := fun _ he => outside_line_info.mp (hW.subset he)
  have hWN : W.Nodup := (hW.nodup_iff).mpr (List.filter_sublist.nodup hH.2.1)
  have hWL : W.length=16 := by
    rw [List.length_flatMap]
    have h : ∀ a∈Q,(H.star a).length=4 := fun a ha => (star_len H a).trans (hQ.1 a ha).2
    rw [(List.map_congr_left h),sum_map_const,hQ4]
  have hVN : V.Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,List.filter_sublist.nodup hK.2.1,?_⟩
    intro e he f hf hh
    subst f
    exact hNone ⟨e,(star_iff.mp he).1,(star_iff.mp he).2,(star_iff.mp hf).2⟩
  have hVL : V.length=6 := by simp [V,star_len,hx3,hy3]
  have hVK : V ⊆ K.edges := fun e h => (List.mem_append.mp h).elim
    (fun p => (star_iff.mp p).1) (fun p => (star_iff.mp p).1)
  have hCN : (W++V).Nodup := by
    refine List.nodup_append.mpr ⟨hWN,hVN,?_⟩
    intro e he f hf hh
    exact (hWV e he).2 (hh ▸ hVK hf)
  have hSV : S ⊆ H.vertices := by
    intro z hz
    have hxPos : 0<K.degree x := by omega
    have hyPos : 0<K.degree y := by omega
    obtain ⟨e,he,he'⟩ := List.countP_pos_iff.mp hxPos
    obtain ⟨f,hf,hf'⟩ := List.countP_pos_iff.mp hyPos
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (hH.2.2.1 e (hSub he)).2.2 (decide_eq_true_eq.mp he')
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (hH.2.2.1 f (hSub hf)).2.2 (decide_eq_true_eq.mp hf')
    · exact (hQ.1 _ hz).1
  have hHit (e : List Nat) (he : e∈W++V) : ∃ z∈S,z∈e := by
    rcases List.mem_append.mp he with he|he
    · obtain ⟨a,ha,hA⟩ := List.mem_flatMap.mp he
      exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),(star_iff.mp hA).2⟩
    · rcases List.mem_append.mp he with he|he
      · exact ⟨x,List.mem_cons_self,(star_iff.mp he).2⟩
      · exact ⟨y,List.mem_cons_of_mem _ List.mem_cons_self,(star_iff.mp he).2⟩
  have hBound := picked_lines_cover_bound hH ht S hSV hCN
    (fun e he => (List.mem_append.mp he).elim (fun p => (hWV e p).1) (fun p => hSub (hVK p))) hHit
  rw [List.length_append,hWL,hVL,hm] at hBound
  simp [S,hQ4] at hBound
#print axioms residual_10_degree_le_three
#print axioms residual_10_degree_balance
#print axioms residual_10_triples_intersect

def triplesOn (K : Hypergraph) (e : List Nat) := (triples7 K).filter (fun x=>decide (x∈e))
theorem mem_triplesOn {K : Hypergraph} {e : List Nat} {x : Nat} :
    x∈triplesOn K e ↔ x∈triples7 K ∧ x∈e := by simp [triplesOn]
theorem seven_triples_not_concurrent {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (h7 : (triples7 K).length=7) {e : List Nat} (he : e∈K.edges) :
    ∃ x∈triples7 K, x∉e := by
  classical
  apply Classical.byContradiction
  intro hh
  let T := triples7 K
  let A := T.flatMap (fun x => (K.star x).erase e)
  have hAll (x : Nat) (hx : x∈T) : x∈e := by
    apply Classical.byContradiction
    exact fun h => hh ⟨x,hx,h⟩
  have hN : A.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup hK.1)
    · exact fun _ _ => (List.filter_sublist.nodup hK.2.1).erase _
    · intro x hx y hy hn f hf hg
      have hfx := List.mem_of_mem_erase hf
      have hfy := List.mem_of_mem_erase hg
      have hN' : f≠e := ((List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).mem_erase_iff.mp hf).1
      exact hn (at_most_one_common hK he (star_iff.mp hfx).1 (Ne.symm hN')
        (hAll x hx) (hAll y hy) (star_iff.mp hfx).2 (star_iff.mp hfy).2)
  have hA : A ⊆ K.edges := by
    intro f hf
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hf
    exact (star_iff.mp (List.mem_of_mem_erase h)).1
  have hl : A.length=14 := by
    rw [List.length_flatMap]
    have hg : ∀ x∈T,((K.star x).erase e).length=2 := by
      intro x hx
      rw [List.length_erase_of_mem (star_iff.mpr ⟨he,hAll x hx⟩),star_len,(mem_triples7.mp hx).2]
    rw [List.map_congr_left hg,sum_map_const,h7]
  have hc := hN.length_le_of_subset hA
  change A.length≤K.m at hc
  omega
theorem triplesOn_le_three {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (h7 : (triples7 K).length=7)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {e : List Nat} (he : e∈K.edges) : (triplesOn K e).length≤3 := by
  classical
  obtain ⟨x,hx,hxe⟩ := seven_triples_not_concurrent hK hmK h7 he
  let E := triplesOn K e
  have hPick (y : Nat) (hy : y∈E) : ∃ f∈K.star x,y∈f := by
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (mem_triplesOn.mp hy).1
    exact ⟨f,star_iff.mpr ⟨hf,hxf⟩,hyf⟩
  let F (y : Nat) := if hy : y∈E then Classical.choose (hPick y hy) else []
  have hF (y : Nat) (hy : y∈E) : F y∈K.star x ∧ y∈F y := by
    simpa only [F,dite_eq_left hy] using Classical.choose_spec (hPick y hy)
  have hN : (E.map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hEN : E.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hK.1)
    apply (List.nodup_iff_pairwise_ne.mp hEN).imp_of_mem
    intro y z hy hz hn eq
    have hxy := star_iff.mp (hF y hy).1
    have hne : e≠F y := fun h=>hxe (h ▸ hxy.2)
    exact hn (at_most_one_common hK he hxy.1 hne (mem_triplesOn.mp hy).2
      (mem_triplesOn.mp hz).2 (hF y hy).2 (eq.symm ▸ (hF z hz).2))
  have hbound := hN.length_le_of_subset (l₂:=K.star x) (fun _ h=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (hF y hy).1)
  rw [List.length_map,star_len,(mem_triples7.mp hx).2] at hbound
  exact hbound
theorem triplesOn_three_or_zero {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (h7 : (triples7 K).length=7)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {e : List Nat} (he : e∈K.edges) : (triplesOn K e).length=3 ∨ triplesOn K e=[] := by
  classical
  by_cases hn : triplesOn K e=[]
  · exact Or.inr hn
  left
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨hxT,hxe⟩ := mem_triplesOn.mp hx
  let F := fun f => (triplesOn K f).erase x
  let L := (K.star x).flatMap F
  have hS : triples7 K ⊆ x::L := by
    intro y hy
    by_cases h : y=x
    · simp [h]
    · obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hxT y hy
      have hm : y∈F f := (List.mem_erase_of_ne h).mpr (mem_triplesOn.mpr ⟨hy,hyf⟩)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,star_iff.mpr ⟨hf,hxf⟩,hm⟩)
  have hN : (triples7 K).Nodup := List.filter_sublist.nodup hK.1
  have hs := hN.length_le_of_subset hS
  rw [h7,List.length_cons] at hs
  have hMax := triplesOn_le_three hK hmK h7 hMeet he
  apply Nat.le_antisymm hMax
  apply Classical.byContradiction
  intro hlt
  have hfe : e∈K.star x := star_iff.mpr ⟨he,hxe⟩
  have hF0 : (F e).length≤1 := by
    dsimp [F]
    rw [List.length_erase_of_mem hx]
    omega
  have hP := List.perm_cons_erase hfe
  have hL : L.length=(F e).length+(((K.star x).erase e).flatMap F).length := by
    have h := perm_nat_sum (hP.map (fun f => (F f).length))
    simpa only [L,List.length_flatMap,List.map_cons,List.sum_cons] using h
  have hRest : (((K.star x).erase e).flatMap F).length≤4 := by
    rw [List.length_flatMap]
    have hB := sum_map_le ((K.star x).erase e) (fun f => (F f).length) (fun _ => 2) (fun f hf => by
      obtain ⟨hfk,hfx⟩ := star_iff.mp (List.mem_of_mem_erase hf)
      have hh := triplesOn_le_three hK hmK h7 hMeet hfk
      dsimp [F]
      rw [List.length_erase_of_mem (mem_triplesOn.mpr ⟨hxT,hfx⟩)]
      omega)
    rw [sum_map_const,List.length_erase_of_mem hfe,star_len,(mem_triples7.mp hxT).2] at hB
    exact hB
  omega
#print axioms triplesOn_three_or_zero

def fanoSupport (K : Hypergraph) := K.edges.filter (fun e=> !(triplesOn K e).isEmpty)
theorem mem_fanoSupport {K : Hypergraph} {e : List Nat} :
    e∈fanoSupport K ↔ e∈K.edges ∧ triplesOn K e≠[] := by
  simp [fanoSupport]
theorem seven_support_exact {K : Hypergraph} (hK : K.Valid) (hm : K.m=10)
    (h7 : (triples7 K).length=7)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f) :
    (fanoSupport K).length=7 := by
  have hp := transpose (triples7 K) K.edges (fun x e => decide (x∈e))
  have hl : ((triples7 K).map (fun x => K.edges.countP (fun e=>decide (x∈e)))).sum=21 := by
    have h : ∀ x∈triples7 K, K.edges.countP (fun e=>decide (x∈e))=3 :=
      fun _ hx => (mem_triples7.mp hx).2
    rw [List.map_congr_left h,sum_map_const,h7]
  have hr : ∀ e∈K.edges, (triples7 K).countP (fun x=>decide (x∈e)) =
      if !(triplesOn K e).isEmpty then 3 else 0 := by
    intro e he
    rw [List.countP_eq_length_filter]
    change (triplesOn K e).length = _
    rcases triplesOn_three_or_zero hK hm h7 hMeet he with h|h
    · cases hh : triplesOn K e with
      | nil => simp [hh] at h
      | cons x xs =>
      change (x::xs).length=3
      exact hh ▸ h
    · simp [h]
  rw [hl,List.map_congr_left hr,mul_indicator_sum] at hp
  rw [fanoSupport,←List.countP_eq_length_filter]
  omega
#print axioms seven_support_exact

theorem fano_support_pair {K : Hypergraph} (hK : K.Valid) (hm : K.m=10)
    (h7 : (triples7 K).length=7)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {e f : List Nat} (he : e∈fanoSupport K) (hf : f∈fanoSupport K) (hne : e≠f) :
    ∃ x∈triples7 K,x∈e ∧ x∈f := by
  let A := (triplesOn K e).flatMap (fun x => (K.star x).erase e)
  have he' := mem_fanoSupport.mp he
  have hOn : (triplesOn K e).length=3 :=
    (triplesOn_three_or_zero hK hm h7 hMeet he'.1).resolve_right he'.2
  have hN : A.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup (List.filter_sublist.nodup hK.1))
    · exact fun _ _ => (List.filter_sublist.nodup hK.2.1).erase _
    · intro x hx y hy hxy g hg hg'
      have px := star_iff.mp (List.mem_of_mem_erase hg)
      have py := star_iff.mp (List.mem_of_mem_erase hg')
      have hneq := ((List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).mem_erase_iff.mp hg).1
      exact hxy (at_most_one_common hK he'.1 px.1 (Ne.symm hneq)
        (mem_triplesOn.mp hx).2 (mem_triplesOn.mp hy).2 px.2 py.2)
  have hL : A.length=6 := by
    rw [List.length_flatMap]
    have hh : ∀ x∈triplesOn K e, ((K.star x).erase e).length=2 := by
      intro x hx
      obtain ⟨hxt,hxe⟩ := mem_triplesOn.mp hx
      rw [List.length_erase_of_mem (star_iff.mpr ⟨he'.1,hxe⟩),star_len,(mem_triples7.mp hxt).2]
    rw [List.map_congr_left hh,sum_map_const,hOn]
  have hEA : e∉A := by
    intro h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    exact (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).not_mem_erase hx
  have hSub : e::A ⊆ fanoSupport K := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact he
    obtain ⟨x,hx,hx'⟩ := List.mem_flatMap.mp hg
    obtain ⟨hgK,hxg⟩ := star_iff.mp (List.mem_of_mem_erase hx')
    exact mem_fanoSupport.mpr ⟨hgK,fun hh => by
      have h := mem_triplesOn.mpr ⟨(mem_triplesOn.mp hx).1,hxg⟩
      simp [hh] at h⟩
  have hF : f∈e::A := by
    apply Classical.byContradiction
    intro hh
    have hNd : (f::e::A).Nodup := by simp [hh,hEA,hN]
    have hEd : f::e::A ⊆ fanoSupport K := fun _ hg => (List.mem_cons.mp hg).elim (fun heq=>heq ▸ hf) (fun ht=>hSub ht)
    have hB := hNd.length_le_of_subset hEd
    rw [seven_support_exact hK hm h7 hMeet,List.length_cons,List.length_cons,hL] at hB
    omega
  have hFA := (List.mem_cons.mp hF).resolve_left (Ne.symm hne)
  obtain ⟨x,hx,hxf⟩ := List.mem_flatMap.mp hFA
  exact ⟨x,(mem_triplesOn.mp hx).1,(mem_triplesOn.mp hx).2,(star_iff.mp (List.mem_of_mem_erase hxf)).2⟩
#print axioms fano_support_pair

def fanoOutside (K : Hypergraph) := K.edges.filter (fun e => !(fanoSupport K).contains e)
structure PhysicalFanoConfiguration (K : Hypergraph) : Prop where
  sevenTriples : (triples7 K).length=7
  sevenLabels : (fanoSupport K).length=7
  threeOutside : (fanoOutside K).length=3
  onThree : ∀ e∈fanoSupport K, (triplesOn K e).length=3
  noOutsideSingleton : ∀ e∈fanoOutside K, degreeCountOn K e 1=0
  exactlyOne : ∀ e∈fanoSupport K, ∀ f∈fanoSupport K, e≠f →
    ∃ x∈triples7 K, x∈e ∧ x∈f ∧ (∀ y∈triples7 K,y∈e → y∈f → y=x)
theorem four_quad_seven_physical_configuration {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h7 : degreeCountOn (clear H Q) (clear H Q).vertices 3=7) :
    PhysicalFanoConfiguration (clear H Q) := by
  let K := clear H Q
  have hLen : (triples7 K).length=7 := by simpa only [degreeCountOn,List.countP_eq_length_filter,triples7] using h7
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  change K.m=10 at hmK
  have hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f :=
    fun _ hx _ hy => residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  have hF := seven_support_exact hK hmK hLen hMeet
  have hPart : ((fanoSupport K) ++ fanoOutside K).Perm K.edges := by
    apply (List.perm_ext_iff_of_nodup _ hK.2.1).mpr
    · intro e
      simp only [List.mem_append]
      constructor
      · intro he
        exact he.elim (fun he => (mem_fanoSupport.mp he).1)
          (fun he => (List.mem_filter.mp he).1)
      · intro he
        by_cases hh : e∈fanoSupport K
        · exact Or.inl hh
        · exact Or.inr (List.mem_filter.mpr ⟨he,by simp [hh]⟩)
    · refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,
        List.filter_sublist.nodup hK.2.1,?_⟩
      intro e he f hf eq
      rw [← eq] at hf
      have hh := (List.mem_filter.mp hf).2
      simp [he] at hh
  have hOut : (fanoOutside K).length=3 := by
    have hp := hPart.length_eq
    rw [List.length_append,hF] at hp
    change 7+(fanoOutside K).length=K.m at hp
    omega
  refine ⟨hLen,hF,hOut,?_,?_,?_⟩
  · intro e he
    have h := mem_fanoSupport.mp he
    exact (triplesOn_three_or_zero hK hmK hLen hMeet h.1).resolve_right h.2
  · intro e he
    have heK : e∈K.edges := (List.mem_filter.mp he).1
    have heN : e∉fanoSupport K := by simpa using (List.mem_filter.mp he).2
    have hEmpty : triplesOn K e=[] := by
      apply Classical.byContradiction
      exact fun h => heN (mem_fanoSupport.mpr ⟨heK,h⟩)
    have hNo : degreeCountOn K e 3=0 := by
      apply List.countP_eq_zero.mpr
      intro x hx hh
      have hX : x∈triplesOn K e := mem_triplesOn.mpr
        ⟨mem_triples7.mpr ⟨(hK.2.2.1 e heK).2.2 hx,decide_eq_true_eq.mp hh⟩,hx⟩
      simp [hEmpty] at hX
    exact (residual_10_degree_balance hK hmK hD heK).symm.trans hNo
  · intro e he f hf hne
    obtain ⟨x,hx,hxe,hxf⟩ := fano_support_pair hK hmK hLen hMeet he hf hne
    exact ⟨x,hx,hxe,hxf,fun y _ hye hyf => at_most_one_common hK
      (mem_fanoSupport.mp he).1 (mem_fanoSupport.mp hf).1 hne hye hxe hyf hxf⟩
#print axioms four_quad_seven_physical_configuration
end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49

/-- The t₃=0 endpoint. Its finite lemma is only about four pairwise
    edge-separate perfect matchings on a common ten-element ground set.
    There are no switch or other t₃ assumptions. -/
def PerfectRainbow10Physical : Prop :=
  ∀ (U : List (List Nat)), U.Nodup → U.length=10 →
  ∀ (A B C D : Matching (List Nat)),
    A.support ⊆ U → B.support ⊆ U → C.support ⊆ U → D.support ⊆ U →
    A.blocks.length=5 → B.blocks.length=5 → C.blocks.length=5 → D.blocks.length=5 →
    EdgeSeparate A B → EdgeSeparate A C → EdgeSeparate A D →
    EdgeSeparate B C → EdgeSeparate B D → EdgeSeparate C D →
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s

private theorem four_quad_zero_residue {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h0 : degreeCountOn (clear H Q) (clear H Q).vertices 3=0) :
    let K := clear H Q
    K.Valid ∧ K.m=10 ∧ (∀ x,K.degree x≤2) ∧ (∀ x,K.degree x≠1) := by
  let K := clear H Q
  have hK := clear_valid hH Q
  have hKm : K.m=10 := by
    have hh := quad_clear_count hH hQ
    change K.m+4*Q.length=H.m at hh
    omega
  obtain ⟨u,hu⟩ := exists_tau hK
  have hTau := cover_lift_clear hH ht (fun x hx=>(hQ.1 x hx).1) hu
  have hNo3 : ∀ x,K.degree x≠3 := by
    intro x hx
    have hPos : 0<K.degree x := by rw [hx]; decide
    obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hPos
    have hxV := (hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)
    exact List.countP_eq_zero.mp h0 x hxV (decide_eq_true hx)
  have hD (x : Nat) : K.degree x≤2 := by
    by_cases hh : K.degree x≤2
    · exact hh
    · exfalso
      have hPos : 0<K.degree x := by omega
      obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hPos
      have hxV := (hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hxe)
      have hP := tau_le_delete_pairing hK hu hxV
      change u≤1+(K.m-K.degree x+1)/2 at hP
      have h3 := hNo3 x
      omega
  refine ⟨hK,hKm,hD,?_⟩
  intro x hx
  have hPos : 0<K.degree x := by rw [hx]; decide
  obtain ⟨e,he,hxE⟩ := List.countP_pos_iff.mp hPos
  have hxe : x∈e := decide_eq_true_eq.mp hxE
  let L := e.erase x
  have hN := (hK.2.2.1 e he).1
  have hLen : L.length=8 := by
    rw [List.length_erase_of_mem hxe,(hK.2.2.1 e he).2.1]
  have hBound := sum_map_le L K.degree (fun _=>2) (fun y _=>hD y)
  rw [sum_map_const,hLen] at hBound
  have hS := degree_sum_on_edge hK he
  change (e.map K.degree).sum=K.m+8 at hS
  have hh := perm_nat_sum ((List.perm_cons_erase hxe).map K.degree)
  change (e.map K.degree).sum=((x::L).map K.degree).sum at hh
  rw [List.map_cons,List.sum_cons,hx] at hh
  omega

private theorem exterior_perfect_after_four_zero {H : Hypergraph} (hH : H.Valid)
    {Q : List Nat} (hK10 : (clear H Q).m=10) (hD : ∀ x,(clear H Q).degree x≤2)
    (hNoOne : ∀ x,(clear H Q).degree x≠1)
    {e : List Nat} (he : e∈outsideLines H (clear H Q)) :
    let K := clear H Q
    let hK := clear_valid hH Q
    let hSub := (clear_edges_sublist H Q).subset
    (outerMatching hH hK hSub e he).blocks.length=5 ∧
      (outerMatching hH hK hSub e he).support ⊆ K.edges := by
  dsimp only
  let K := clear H Q
  let hK := clear_valid hH Q
  let hSub := (clear_edges_sublist H Q).subset
  let M := outerMatching hH hK hSub e he
  have hCount := exterior_incidence_identity hH hSub hD he
  have hZero : oneHits K e=0 := List.countP_eq_zero.mpr
    (fun x _ h=>hNoOne x (decide_eq_true_eq.mp h))
  change oneHits K e+2*twoHits K e=K.m at hCount
  change K.m=10 at hK10
  have hLen : M.blocks.length=5 := by
    rw [outer_matching_length]
    change twoHits K e=5
    omega
  refine ⟨hLen,?_⟩
  intro l hl
  obtain ⟨r,hr,hlr⟩ := support_mem.mp hl
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  exact (star_iff.mp hlr).1

private theorem original_26_rainbow_four_forbidden {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat} (he : e∈H.star a) (hf : f∈H.star a)
    (hg : g∈H.star a) (hd : d∈H.star a) (hLines : ([e,f,g,d] : List (List Nat)).Nodup)
    {x y z w : Nat} (hx : x∈outerPairPts (clear H Q) e) (hy : y∈outerPairPts (clear H Q) f)
    (hz : z∈outerPairPts (clear H Q) g) (hw : w∈outerPairPts (clear H Q) d)
    (hxy : Disjoint ((clear H Q).star x) ((clear H Q).star y))
    (hxz : Disjoint ((clear H Q).star x) ((clear H Q).star z))
    (hxw : Disjoint ((clear H Q).star x) ((clear H Q).star w))
    (hyz : Disjoint ((clear H Q).star y) ((clear H Q).star z))
    (hyw : Disjoint ((clear H Q).star y) ((clear H Q).star w))
    (hzw : Disjoint ((clear H Q).star z) ((clear H Q).star w)) : False := by
  let K := clear H Q
  let hK := clear_valid hH Q
  have hxE : x∈e := (outer_point_info.mp hx).1
  have hyE : y∈f := (outer_point_info.mp hy).1
  have hzE : z∈g := (outer_point_info.mp hz).1
  have hwE : w∈d := (outer_point_info.mp hw).1
  have hX2 : K.degree x=2 := (outer_point_info.mp hx).2
  have hY2 : K.degree y=2 := (outer_point_info.mp hy).2
  have hZ2 : K.degree z=2 := (outer_point_info.mp hz).2
  have hW2 : K.degree w=2 := (outer_point_info.mp hw).2
  let S := x::y::z::w::Q.erase a
  let W := (Q.erase a).flatMap H.star
  let U := [e,f,g,d] ++ W
  let R := ((K.star x++K.star y)++K.star z)++K.star w
  have hS : S ⊆ H.vertices := by
    intro v hv
    change v∈x::y::z::w::Q.erase a at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|rfl|hv
    · exact (hH.2.2.1 e (star_iff.mp he).1).2.2 hxE
    · exact (hH.2.2.1 f (star_iff.mp hf).1).2.2 hyE
    · exact (hH.2.2.1 g (star_iff.mp hg).1).2.2 hzE
    · exact (hH.2.2.1 d (star_iff.mp hd).1).2.2 hwE
    · exact (hQ.1 v (List.mem_of_mem_erase hv)).1
  have hS7 : S.length=7 := by simp [S,List.length_erase_of_mem ha,hQ4]
  have hW12 : W.length=12 := by
    unfold W
    rw [List.length_flatMap]
    have hs : ∀ b∈Q.erase a,(H.star b).length=4 :=
      fun b hb=>(star_len H b).trans (hQ.1 b (List.mem_of_mem_erase hb)).2
    rw [List.map_congr_left hs,sum_map_const,List.length_erase_of_mem ha,hQ4]
  have hR8 : R.length=8 := by simp [R,List.length_append,star_len,hX2,hY2,hZ2,hW2]
  have hRSub : R ⊆ K.edges := by
    intro v hv
    simp only [R,List.mem_append] at hv
    rcases hv with ((h|h)|h)|h <;> exact (star_iff.mp h).1
  have hOut : ∀ v∈U,v∈H.edges ∧ v∉K.edges := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact outside_line_info.mp (star_anchor_outer ha he)
      · exact outside_line_info.mp (star_anchor_outer ha hf)
      · exact outside_line_info.mp (star_anchor_outer ha hg)
      · exact outside_line_info.mp (star_anchor_outer ha hd)
    · obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp h
      exact outside_line_info.mp (star_anchor_outer (List.mem_of_mem_erase hb) hv)
  have hWn : W.Nodup := quad_stars_nodup hH (quad_erase_packing hQ a)
  have hUn : U.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hLines,hWn,?_⟩
    intro v hv u hu hh
    subst u
    obtain ⟨b,hb,hvb⟩ := List.mem_flatMap.mp hu
    have hbn : b≠a := ((quad_packing_nodup hQ).mem_erase_iff.mp hb).1
    have hba := quad_packing_disjoint hQ ha (List.mem_of_mem_erase hb) (Ne.symm hbn)
    have hvA : v∈H.star a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> assumption
    exact hba v (star_iff.mp hvA).1 (star_iff.mp hvA).2 (star_iff.mp hvb).2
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
        rcases hb with rfl|rfl|rfl|rfl
        · exact ⟨x,by simp [S],hxE⟩
        · exact ⟨y,by simp [S],hyE⟩
        · exact ⟨z,by simp [S],hzE⟩
        · exact ⟨w,by simp [S],hwE⟩
      · obtain ⟨v,hv,hV⟩ := List.mem_flatMap.mp hb
        exact ⟨v,by simp [S,hv],(star_iff.mp hV).2⟩
    · simp only [R,List.mem_append] at hb
      rcases hb with ((h|h)|h)|h
      · exact ⟨x,by simp [S],(star_iff.mp h).2⟩
      · exact ⟨y,by simp [S],(star_iff.mp h).2⟩
      · exact ⟨z,by simp [S],(star_iff.mp h).2⟩
      · exact ⟨w,by simp [S],(star_iff.mp h).2⟩
  have hB := picked_lines_cover_bound hH ht S hS hC hCH hHit
  have hC24 : (U++R).length=24 := by simp [U,List.length_append,hW12,hR8]
  omega

theorem exclude_four_quad_zero_from_rainbow (hRainbow : PerfectRainbow10Physical) {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q)
    (hQ4 : Q.length=4) : degreeCountOn (clear H Q) (clear H Q).vertices 3≠0 := by
  intro h0
  let K := clear H Q
  obtain ⟨hK,hKm,hKD,hNoOne⟩ := four_quad_zero_residue hH ht hm hQ hQ4 h0
  have hQn : Q≠[] := by intro hh; simp [hh] at hQ4
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hQn
  have hA4 := (star_len H a).trans (hQ.1 a ha).2
  obtain ⟨e,f,g,d,hE⟩ := ShanLoFaroSevenChecker.quadruple_of_length_four (H.star a) hA4
  have he : e∈H.star a := by rw [hE]; simp
  have hf : f∈H.star a := by rw [hE]; simp
  have hg : g∈H.star a := by rw [hE]; simp
  have hd : d∈H.star a := by rw [hE]; simp
  have hN : ([e,f,g,d] : List (List Nat)).Nodup := hE ▸
    (List.filter_sublist.nodup hH.2.1 : (H.star a).Nodup)
  have hN₁ := List.nodup_cons.mp hN
  have hN₂ := List.nodup_cons.mp hN₁.2
  have hN₃ := List.nodup_cons.mp hN₂.2
  have hef : e≠f := fun h=>hN₁.1 (by simp [h])
  have heg : e≠g := fun h=>hN₁.1 (by simp [h])
  have hed : e≠d := fun h=>hN₁.1 (by simp [h])
  have hfg : f≠g := fun h=>hN₂.1 (by simp [h])
  have hfd : f≠d := fun h=>hN₂.1 (by simp [h])
  have hgd : g≠d := fun h=>hN₃.1 (by simp [h])
  let hSub := (clear_edges_sublist H Q).subset
  let A := outerMatching hH hK hSub e (star_anchor_outer ha he)
  let B := outerMatching hH hK hSub f (star_anchor_outer ha hf)
  let C := outerMatching hH hK hSub g (star_anchor_outer ha hg)
  let D := outerMatching hH hK hSub d (star_anchor_outer ha hd)
  have ⟨hAL,hAS⟩ := exterior_perfect_after_four_zero hH hKm hKD hNoOne (star_anchor_outer ha he)
  have ⟨hBL,hBS⟩ := exterior_perfect_after_four_zero hH hKm hKD hNoOne (star_anchor_outer ha hf)
  have ⟨hCL,hCS⟩ := exterior_perfect_after_four_zero hH hKm hKD hNoOne (star_anchor_outer ha hg)
  have ⟨hDL,hDS⟩ := exterior_perfect_after_four_zero hH hKm hKD hNoOne (star_anchor_outer ha hd)
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hPQ,hPR,hPS,hQR,hQS,hRS⟩ := hRainbow K.edges hK.2.1 hKm A B C D
    hAS hBS hCS hDS hAL hBL hCL hDL
    (outer_matching_separated hH ha he hf hef) (outer_matching_separated hH ha he hg heg)
    (outer_matching_separated hH ha he hd hed) (outer_matching_separated hH ha hf hg hfg)
    (outer_matching_separated hH ha hf hd hfd) (outer_matching_separated hH ha hg hd hgd)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact original_26_rainbow_four_forbidden hH ht hm hQ hQ4 ha he hf hg hd hN hx hy hz hw
    hPQ hPR hPS hQR hQS hRS

#print axioms four_quad_zero_residue
#print axioms original_26_rainbow_four_forbidden
#print axioms exclude_four_quad_zero_from_rainbow

end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
def threeHits (K : Hypergraph) (e : List Nat) : Nat :=
  e.countP (fun x=>decide (K.degree x=3))
theorem exterior_incidence_with_triples {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges⊆H.edges) (hD : ∀ x,K.degree x≤3) {e : List Nat}
    (he : e∈outsideLines H K) :
    oneHits K e+2*twoHits K e+3*threeHits K e=K.m := by
  have ⟨heH,heK⟩ := outside_line_info.mp he
  have hLocal : ∀ f∈K.edges,e.countP (fun x=>decide (x∈f))=1 := by
    intro f hf
    rw [List.countP_eq_length_filter]
    exact hH.2.2.2 e heH f (hSub hf) (fun hh=>heK (hh ▸ hf))
  have hSum : (e.map K.degree).sum=K.m := by
    unfold Hypergraph.degree
    rw [transpose e K.edges (fun x f=>decide (x∈f)),List.map_congr_left hLocal,sum_map_const,Nat.mul_one]
    rfl
  have hExpanded : ∀ x∈e,K.degree x=(if decide (K.degree x=1) then 1 else 0)+
      (if decide (K.degree x=2) then 2 else 0)+(if decide (K.degree x=3) then 3 else 0) := by
    intro x _
    have h := hD x
    have hh : K.degree x=0 ∨ K.degree x=1 ∨ K.degree x=2 ∨ K.degree x=3 := by omega
    rcases hh with hh|hh|hh|hh <;> simp [hh]
  rw [List.map_congr_left hExpanded,sum_map_add,sum_map_add,
    mul_indicator_sum,mul_indicator_sum,mul_indicator_sum,Nat.one_mul] at hSum
  exact hSum
private theorem star_outside_sum_le_four {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hd : H.maxDegree=4)
    {x : Nat} (hV : x∈H.vertices) :
    K.degree x + (outsideLines H K).countP (fun e=>decide (x∈e))≤4 := by
  let O := (outsideLines H K).filter (fun e=>decide (x∈e))
  have hCN : (K.star x ++ O).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,
      List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1),?_⟩
    intro f hf g hg eq
    exact (outside_line_info.mp (List.mem_filter.mp hg).1).2 (eq ▸ (star_iff.mp hf).1)
  have hSub' : K.star x++O ⊆ H.star x := by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact star_iff.mpr ⟨hSub (star_iff.mp hf).1,(star_iff.mp hf).2⟩
    · exact star_iff.mpr ⟨(outside_line_info.mp (List.mem_filter.mp hf).1).1,
        decide_eq_true_eq.mp (List.mem_filter.mp hf).2⟩
  have hb := hCN.length_le_of_subset hSub'
  rw [List.length_append,star_len,star_len] at hb
  have hUp := degree_le_maxDegree H hV
  rw [hd] at hUp
  rw [List.countP_eq_length_filter]
  change K.degree x+O.length≤4
  omega
def pointsAtDegree (K : Hypergraph) (d : Nat) :=
  K.vertices.filter (fun x=>decide (K.degree x=d))
private theorem degree_point_count_identity {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (d : Nat) (hd : 0<d) {e : List Nat} (he : e∈H.edges) :
    degreeCountOn K e d=(pointsAtDegree K d).countP (fun x=>decide (x∈e)) := by
  have hLeaf : (H.vertices.filter (fun x=>decide (K.degree x=d))).Perm (pointsAtDegree K d) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hH.1)
      (List.filter_sublist.nodup hK.1)).mpr
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,h⟩
      have hb : 0<K.degree x := h.symm ▸ hd
      obtain ⟨e,he,hX⟩ := List.countP_pos_iff.mp hb
      exact ⟨(hK.2.2.1 e he).2.2 (decide_eq_true_eq.mp hX),h⟩
    · rintro ⟨h,h'⟩
      have hb : 0<K.degree x := h'.symm ▸ hd
      obtain ⟨e,he,hX⟩ := List.countP_pos_iff.mp hb
      exact ⟨(hH.2.2.1 e (hSub he)).2.2 (decide_eq_true_eq.mp hX),h'⟩
  rw [←hLeaf.countP_eq,List.countP_filter,degreeCountOn,←(vertex_filter_perm_edge hH he).countP_eq,List.countP_filter]
  apply List.countP_congr
  intro a _
  simp [and_comm]
theorem degree_count_sum_total {K : Hypergraph} (hK : K.Valid) (d : Nat) (hd : 0<d) :
    (K.edges.map (fun e=>degreeCountOn K e d)).sum=(pointsAtDegree K d).length*d := by
  rw [List.map_congr_left (fun e he=>degree_point_count_identity hK hK (fun _ h=>h) d hd he),
    transpose K.edges (pointsAtDegree K d) (fun e x=>decide (x∈e))]
  have hk (x : Nat) (hx : x∈pointsAtDegree K d) : K.edges.countP (fun e=>decide (x∈e))=d :=
    decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  rw [List.map_congr_left hk,sum_map_const]
theorem exterior_degree_count_bound {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hMax : H.maxDegree=4) (d : Nat) (hd : 0<d) :
    ((outsideLines H K).map (fun e=>degreeCountOn K e d)).sum≤(pointsAtDegree K d).length*(4-d) := by
  rw [List.map_congr_left (fun e he=>degree_point_count_identity hH hK hSub d hd (outside_line_info.mp he).1),
    transpose (outsideLines H K) (pointsAtDegree K d) (fun e x=>decide (x∈e))]
  have hb := sum_map_le (pointsAtDegree K d) (fun x=>(outsideLines H K).countP (fun e=>decide (x∈e)))
    (fun _=>4-d) (fun x hx=>by
      have heq := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      have hpos : 0<K.degree x := heq.symm ▸ hd
      obtain ⟨e,he,hxE⟩ := List.countP_pos_iff.mp hpos
      have hV := (hH.2.2.1 e (hSub he)).2.2 (decide_eq_true_eq.mp hxE)
      have hB := star_outside_sum_le_four hH hK hSub hMax hV
      rw [heq] at hB
      omega)
  rwa [sum_map_const] at hb
#print axioms exterior_incidence_with_triples
#print axioms exterior_degree_count_bound

private theorem sum_flatmap_nat {α : Type} (F : α→List Nat) (L : List α) :
    (L.flatMap F).sum=(L.map (fun a=>(F a).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [List.flatMap_cons,List.sum_append,ih]
theorem one_triple_quad_group_at_least_nineteen {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h1 : degreeCountOn (clear H Q) (clear H Q).vertices 3=1) :
    ∃ a∈Q,19≤((H.star a).map (twoHits (clear H Q))).sum := by
  let K := clear H Q
  let O := outsideLines H K
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  change K.m=10 at hmK
  have hSub := (clear_edges_sublist H Q).subset
  have ht3 : (pointsAtDegree K 3).length=1 := by
    simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using h1
  have ht1 : (pointsAtDegree K 1).length=3 := by
    have ha := degree_count_sum_total hK 3 (by decide)
    have hb := degree_count_sum_total hK 1 (by decide)
    calc
      (pointsAtDegree K 1).length = (K.edges.map (fun e=>degreeCountOn K e 1)).sum := by
        simpa only [Nat.mul_one] using hb.symm
      _ = (K.edges.map (fun e=>degreeCountOn K e 3)).sum :=
        congrArg List.sum (List.map_congr_left (fun e he=>(residual_10_degree_balance hK hmK hD he).symm))
      _ = 3 := by rw [ha,ht3]
  have hOne := exterior_degree_count_bound hH hK hSub hd 1 (by decide)
  have hThree := exterior_degree_count_bound hH hK hSub hd 3 (by decide)
  rw [ht1] at hOne
  rw [ht3] at hThree
  change (O.map (oneHits K)).sum≤9 at hOne
  change (O.map (threeHits K)).sum≤1 at hThree
  have hO := outside_lines_length hH hK hSub
  change K.m+O.length=H.m at hO
  have hO₁ : O.length=16 := by omega
  have hTot : (O.map (fun e=>oneHits K e+2*twoHits K e+3*threeHits K e)).sum=160 := by
    rw [List.map_congr_left (fun e he=>(exterior_incidence_with_triples hH hSub hD he).trans hmK),sum_map_const,hO₁]
  rw [sum_map_add,sum_map_add,sum_map_mul_left,sum_map_mul_left] at hTot
  have hT : 74≤(O.map (twoHits K)).sum := by omega
  have hP := (quad_packing_stars_perm_outside hH hQ).map (twoHits K)
  have hEq := perm_nat_sum hP
  rw [List.map_flatMap,sum_flatmap_nat] at hEq
  change ((Q.map (fun a=>((H.star a).map (twoHits K)).sum))).sum=(O.map (twoHits K)).sum at hEq
  apply Classical.byContradiction
  intro hn
  have hC := sum_map_le Q (fun a=>((H.star a).map (twoHits K)).sum) (fun _=>18) (fun a ha=>by
    by_cases hu : 19≤((H.star a).map (twoHits K)).sum
    · exact False.elim (hn ⟨a,ha,hu⟩)
    · omega)
  rw [sum_map_const,hQ4] at hC
  omega
#print axioms one_triple_quad_group_at_least_nineteen
end ShanRankNineArithmetic.B51Geometry
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49

def physicalHole (K : Hypergraph) (e f : List Nat) : Bool :=
  !((outerPairPts K e).any (fun x=>decide (f∈K.star x)))
def physicalHoleList (K : Hypergraph) (e : List Nat) : List (List Nat) :=
  K.edges.filter (physicalHole K e)

theorem physicalHole_spec {K : Hypergraph} {e f : List Nat} :
    f∈physicalHoleList K e ↔ f∈K.edges ∧ ¬∃ x∈e,K.degree x=2 ∧ f∈K.star x := by
  constructor
  · intro h
    obtain ⟨hf,hx⟩ := List.mem_filter.mp h
    refine ⟨hf,?_⟩
    rintro ⟨x,hxe,hx2,hxf⟩
    have hh : (outerPairPts K e).any (fun x=>decide (f∈K.star x))=true :=
      List.any_eq_true.mpr ⟨x,outer_point_info.mpr ⟨hxe,hx2⟩,decide_eq_true hxf⟩
    change (!(outerPairPts K e).any (fun x=>decide (f∈K.star x)))=true at hx
    rw [hh] at hx
    contradiction
  · rintro ⟨hf,hn⟩
    apply List.mem_filter.mpr
    refine ⟨hf,?_⟩
    change (!(outerPairPts K e).any (fun x=>decide (f∈K.star x)))=true
    apply Eq.mpr (Bool.not_eq_true' _)
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,hxf⟩ := List.any_eq_true.mp hh
    exact hn ⟨x,(outer_point_info.mp hx).1,(outer_point_info.mp hx).2,decide_eq_true_eq.mp hxf⟩

theorem physicalHole_label_count {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e : List Nat} (he : e∈outsideLines H K) :
    (physicalHoleList K e).length+2*twoHits K e=K.m := by
  let M := outerMatching hH hK hSub e he
  let L := physicalHoleList K e
  have hM (f : List Nat) : f∈M.support ↔ ∃ x∈e,K.degree x=2 ∧ f∈K.star x := by
    constructor
    · intro hh
      obtain ⟨p,hp,hfp⟩ := List.mem_flatMap.mp hh
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ⟨x,(outer_point_info.mp hx).1,(outer_point_info.mp hx).2,hfp⟩
    · rintro ⟨x,hxe,hx2,hfx⟩
      exact List.mem_flatMap.mpr ⟨K.star x,List.mem_map.mpr ⟨x,outer_point_info.mpr ⟨hxe,hx2⟩,rfl⟩,hfx⟩
  have hN : (L++M.support).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,M.support_nodup,?_⟩
    intro p hp q hq heq
    exact (physicalHole_spec.mp hp).2 ((hM _).mp (heq ▸ hq))
  have hP : (L++M.support).Perm K.edges := by
    apply (List.perm_ext_iff_of_nodup hN hK.2.1).mpr
    intro f
    constructor
    · intro hh
      rcases List.mem_append.mp hh with h|h
      · exact (physicalHole_spec.mp h).1
      · obtain ⟨x,_,_,hx⟩ := (hM f).mp h
        exact (star_iff.mp hx).1
    · intro hh
      classical
      by_cases h : f∈M.support
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ (physicalHole_spec.mpr ⟨hh,fun hh=>h ((hM f).mpr hh)⟩)
  have h := hP.length_eq
  rw [List.length_append] at h
  change L.length+M.support.length=K.m at h
  rw [Matching.support_length] at h
  have hm : M.blocks.length=twoHits K e := outer_matching_length hH hK hSub he
  rwa [hm] at h

theorem physicalHole_is_singleton_label {H K : Hypergraph} (hH : H.Valid) (_hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hD : ∀ x,K.degree x≤3)
    {e f : List Nat} (he : e∈outsideLines H K) (h0 : threeHits K e=0)
    (hf : f∈physicalHoleList K e) :
    0<degreeCountOn K f 1 := by
  have hfK := (physicalHole_spec.mp hf).1
  obtain ⟨x,hxe,hxf⟩ := commonPoint hH (outside_line_info.mp he).1 (hSub hfK)
  have hxpos : 0<K.degree x := List.countP_pos_iff.mpr ⟨f,hfK,decide_eq_true hxf⟩
  have hx3 : K.degree x≠3 := fun h=>List.countP_eq_zero.mp h0 x hxe (decide_eq_true h)
  have hx2 : K.degree x≠2 := fun h=>(physicalHole_spec.mp hf).2 ⟨x,hxe,h,star_iff.mpr ⟨hfK,hxf⟩⟩
  have hb := hD x
  have hx1 : K.degree x=1 := by omega
  exact List.countP_pos_iff.mpr ⟨x,hxf,decide_eq_true hx1⟩

theorem lift_free_anchor_of_two_triples {H : Hypergraph} (hH : H.Valid)
    (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2) :
    ∃ a∈Q, ∀ e∈H.star a, threeHits (clear H Q) e=0 := by
  classical
  let K := clear H Q
  let F := fun a => ((H.star a).map (threeHits K)).sum
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have ht3 : (pointsAtDegree K 3).length=2 := by
    simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using h2
  have hThree := exterior_degree_count_bound hH hK hSub hMax 3 (by decide)
  rw [ht3] at hThree
  change ((outsideLines H K).map (threeHits K)).sum≤2 at hThree
  have heq := perm_nat_sum ((quad_packing_stars_perm_outside hH hQ).map (threeHits K))
  rw [List.map_flatMap,sum_flatmap_nat] at heq
  change (Q.map F).sum=((outsideLines H K).map (threeHits K)).sum at heq
  apply Classical.byContradiction
  intro hn
  have hs : ∀ a∈Q,1≤F a := by
    intro a ha
    by_cases hh : 1≤F a
    · exact hh
    have hF : F a=0 := by omega
    apply False.elim
    apply hn
    refine ⟨a,ha,?_⟩
    intro e he
    have hp := perm_nat_sum ((List.perm_cons_erase he).map (threeHits K))
    rw [List.map_cons,List.sum_cons] at hp
    change F a=threeHits K e+(((H.star a).erase e).map (threeHits K)).sum at hp
    change threeHits K e=0
    omega
  have hb := sum_map_le Q (fun _=>1) F hs
  rw [sum_map_const,hQ4] at hb
  omega
#print axioms physicalHole_label_count
#print axioms physicalHole_is_singleton_label
#print axioms lift_free_anchor_of_two_triples

theorem two_triple_hole_support_small {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2) :
    let K := clear H Q
    ∃ W : List (List Nat), W.length=5 ∧ ∀ f∈K.edges,0<degreeCountOn K f 1 → f∈W := by
  let K := clear H Q
  have hLen : (triples7 K).length=2 := by
    simpa only [triples7,degreeCountOn,List.countP_eq_length_filter] using h2
  obtain ⟨x,y,hxy⟩ := LoFaroGeometry.length_two_as_pair _ hLen
  have hx : x∈triples7 K := by rw [hxy]; simp
  have hy : y∈triples7 K := by rw [hxy]; simp
  obtain ⟨e,he,hxe,hye⟩ := residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  let W := K.star x ++ (K.star y).erase e
  have hE : e∈K.star y := star_iff.mpr ⟨he,hye⟩
  have hWL : W.length=5 := by
    rw [List.length_append,List.length_erase_of_mem hE,star_len,star_len,
      (mem_triples7.mp hx).2,(mem_triples7.mp hy).2]
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  refine ⟨W,hWL,?_⟩
  intro f hf hpos
  have hP : 0<degreeCountOn K f 3 := by rw [residual_10_degree_balance hK hmK hD hf]; exact hpos
  obtain ⟨z,hzf,hz3⟩ := List.countP_pos_iff.mp hP
  have hZ : z∈triples7 K := mem_triples7.mpr ⟨(hK.2.2.1 f hf).2.2 hzf,decide_eq_true_eq.mp hz3⟩
  have eZ : z=x∨z=y := by simpa [hxy] using hZ
  rcases eZ with rfl|rfl
  · exact List.mem_append_left _ (star_iff.mpr ⟨hf,hzf⟩)
  · by_cases hh : f=e
    · subst f
      exact List.mem_append_left _ (star_iff.mpr ⟨he,hxe⟩)
    · exact List.mem_append_right _ ((List.mem_erase_of_ne hh).mpr (star_iff.mpr ⟨hf,hzf⟩))

theorem lift_free_group_has_shared_hole {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    (hGroup : ∀ a∈Q,((H.star a).map (twoHits (clear H Q))).sum=17) :
    let K := clear H Q
    ∃ a∈Q, (∀ e∈H.star a, threeHits K e=0) ∧
      ∃ e∈H.star a, ∃ f∈H.star a, e≠f ∧ ∃ w∈physicalHoleList K e,w∈physicalHoleList K f := by
  classical
  let K := clear H Q
  obtain ⟨a,ha,hFree⟩ := lift_free_anchor_of_two_triples hH hMax hQ hQ4 h2
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let Z := H.star a
  let W := Z.flatMap (physicalHoleList K)
  have hZ4 : Z.length=4 := (star_len H a).trans (hQ.1 a ha).2
  have hF := hGroup a ha
  change (Z.map (twoHits K)).sum=17 at hF
  have hN : (Z.map (fun e=>(physicalHoleList K e).length + 2*twoHits K e)).sum=40 := by
    have hSub := (clear_edges_sublist H Q).subset
    have hs : ∀ e∈Z, (physicalHoleList K e).length+2*twoHits K e=10 :=
      fun e he => (physicalHole_label_count hH hK hSub (star_anchor_outer ha he)).trans hmK
    rw [List.map_congr_left hs,sum_map_const,hZ4]
  rw [sum_map_add,sum_map_mul_left] at hN
  have hWL : W.length=6 := by
    rw [List.length_flatMap]
    omega
  refine ⟨a,ha,hFree,?_⟩
  apply Classical.byContradiction
  intro hNo
  have hNd : W.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup hH.2.1)
    · exact fun _ _=>List.filter_sublist.nodup hK.2.1
    · intro e he f hf hn w hwe hwf
      exact hNo ⟨e,he,f,hf,hn,w,hwe,hwf⟩
  obtain ⟨L,hL,hCover⟩ := two_triple_hole_support_small hH ht hm hQ hQ4 h2
  have hSub : W⊆L := by
    intro w hw
    obtain ⟨e,he,hew⟩ := List.mem_flatMap.mp hw
    have hK' := (physicalHole_spec.mp hew).1
    exact hCover w hK' (physicalHole_is_singleton_label hH hK (clear_edges_sublist H Q).subset hD
      (star_anchor_outer ha he) (hFree e he) hew)
  have hb := hNd.length_le_of_subset hSub
  omega
#print axioms two_triple_hole_support_small
#print axioms lift_free_group_has_shared_hole

theorem hole_not_in_outer_support {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e f : List Nat} (he : e∈outsideLines H K)
    (hf : f∈physicalHoleList K e) :
    f∉(outerMatching hH hK hSub e he).support := by
  intro hb
  obtain ⟨p,hp,hfp⟩ := List.mem_flatMap.mp hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact (physicalHole_spec.mp hf).2 ⟨x,(outer_point_info.mp hx).1,(outer_point_info.mp hx).2,hfp⟩
#print axioms hole_not_in_outer_support

theorem hole_edge_is_not_full {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) (hm : K.m=10)
    {e f : List Nat} (he : e∈outsideLines H K) (hf : f∈physicalHoleList K e) :
    twoHits K e≤4 := by
  have hpos := List.length_pos_of_mem hf
  have hL := physicalHole_label_count hH hK hSub he
  omega
theorem lift_free_group_excludes_5552 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    (hGroup : ∀ a∈Q,((H.star a).map (twoHits (clear H Q))).sum=17) :
    let K := clear H Q
    ∃ a∈Q, (∀ e∈H.star a, threeHits K e=0) ∧
      ¬∃ r s t u, (H.star a).Perm [r,s,t,u] ∧
        twoHits K r=5 ∧ twoHits K s=5 ∧ twoHits K t=5 ∧ twoHits K u=2 := by
  let K := clear H Q
  obtain ⟨a,ha,hF,e,he,f,hf,hef,w,hwe,hwf⟩ :=
    lift_free_group_has_shared_hole hH ht hm hMax hQ hQ4 h2 hGroup
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hSub := (clear_edges_sublist H Q).subset
  have e2 := hole_edge_is_not_full hH hK hSub hmK (star_anchor_outer ha he) hwe
  have f2 := hole_edge_is_not_full hH hK hSub hmK (star_anchor_outer ha hf) hwf
  refine ⟨a,ha,hF,?_⟩
  rintro ⟨r,s,t,u,hP,hr,hs,ht',_⟩
  have hOnly (l : List Nat) (hl : l∈H.star a) (hL : twoHits K l≤4) : l=u := by
    have hU := hP.subset hl
    have h : l=r∨l=s∨l=t∨l=u := by simpa using hU
    rcases h with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : ¬ 5≤4) (hr ▸ hL))
    · exact False.elim ((by decide : ¬ 5≤4) (hs ▸ hL))
    · exact False.elim ((by decide : ¬ 5≤4) (ht' ▸ hL))
    · rfl
  exact hef ((hOnly e he e2).trans (hOnly f hf f2).symm)
#print axioms lift_free_group_excludes_5552

theorem physicalHole_singleton_point {H K : Hypergraph} (hH : H.Valid)
    (hSub : K.edges⊆H.edges) (hD : ∀ x,K.degree x≤3)
    {e f : List Nat} (he : e∈outsideLines H K) (h0 : threeHits K e=0)
    (hf : f∈physicalHoleList K e) :
    ∃ x∈e,x∈f ∧ K.degree x=1 := by
  have hfK := (physicalHole_spec.mp hf).1
  obtain ⟨x,hxe,hxf⟩ := commonPoint hH (outside_line_info.mp he).1 (hSub hfK)
  have hxpos : 0<K.degree x := List.countP_pos_iff.mpr ⟨f,hfK,decide_eq_true hxf⟩
  have hx3 : K.degree x≠3 := fun h=>List.countP_eq_zero.mp h0 x hxe (decide_eq_true h)
  have hx2 : K.degree x≠2 := fun h=>(physicalHole_spec.mp hf).2 ⟨x,hxe,h,star_iff.mpr ⟨hfK,hxf⟩⟩
  have hb := hD x
  exact ⟨x,hxe,hxf,by omega⟩

theorem no_three_lift_free_holes {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g)
    (h0e : threeHits (clear H Q) e=0) (h0f : threeHits (clear H Q) f=0)
    (h0g : threeHits (clear H Q) g=0)
    {w : List Nat} (hwe : w∈physicalHoleList (clear H Q) e)
    (hwf : w∈physicalHoleList (clear H Q) f) (hwg : w∈physicalHoleList (clear H Q) g) : False := by
  let K := clear H Q
  let hSub := (clear_edges_sublist H Q).subset
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨x,hxe,hxw,hx1⟩ := physicalHole_singleton_point hH hSub hD (star_anchor_outer ha he) h0e hwe
  obtain ⟨y,hyf,hyw,hy1⟩ := physicalHole_singleton_point hH hSub hD (star_anchor_outer ha hf) h0f hwf
  obtain ⟨z,hzg,hzw,hz1⟩ := physicalHole_singleton_point hH hSub hD (star_anchor_outer ha hg) h0g hwg
  have hw : w∈K.edges := (physicalHole_spec.mp hwe).1
  have haw : a∉w := (mem_clear_edges H Q w |>.mp hw).2 a ha
  have hDistinct {p q : List Nat} (hp : p∈H.star a) (hq : q∈H.star a) (hn : p≠q)
      {u v : Nat} (hu : u∈p) (hv : v∈q) (huw : u∈w) : u≠v := by
    intro eq
    subst v
    obtain ⟨hpH,hpa⟩ := star_iff.mp hp
    obtain ⟨hqH,hqa⟩ := star_iff.mp hq
    have hh := at_most_one_common hH hpH hqH hn hu hpa hv hqa
    exact haw (hh ▸ huw)
  have hnxy := hDistinct he hf hef hxe hyf hxw
  have hnxz := hDistinct he hg heg hxe hzg hxw
  have hnyz := hDistinct hf hg hfg hyf hzg hyw
  have hN : ([x,y,z] : List Nat).Nodup := by simp [hnxy,hnxz,hnyz]
  have hh1 : 3≤degreeCountOn K w 1 := by
    rw [degreeCountOn,List.countP_eq_length_filter]
    apply hN.length_le_of_subset
    intro u hu
    have hh : u=x ∨ u=y ∨ u=z := by simpa using hu
    rcases hh with rfl|rfl|rfl
    · exact List.mem_filter.mpr ⟨hxw,decide_eq_true hx1⟩
    · exact List.mem_filter.mpr ⟨hyw,decide_eq_true hy1⟩
    · exact List.mem_filter.mpr ⟨hzw,decide_eq_true hz1⟩
  have hEq : degreeCountOn K w 3=degreeCountOn K w 1 := residual_10_degree_balance hK hmK hD hw
  have hUpper : degreeCountOn K w 3 ≤ 2 := by
    rw [degree_point_count_identity hK hK (fun _ h=>h) 3 (by decide) hw]
    have hL : (pointsAtDegree K 3).length=2 := by
      simpa only [degreeCountOn,List.countP_eq_length_filter,pointsAtDegree] using h2
    exact Nat.le_trans (List.countP_le_length) (Nat.le_of_eq hL)
  rw [hEq] at hUpper
  exact (by decide : ¬3≤2) (Nat.le_trans hh1 hUpper)

theorem hole_iff_outside_support {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e f : List Nat} (he : e∈outsideLines H K) (hf : f∈K.edges) :
    f∈physicalHoleList K e ↔ f∉(outerMatching hH hK hSub e he).support := by
  refine ⟨hole_not_in_outer_support hH hK hSub he,?_⟩
  intro hN
  refine physicalHole_spec.mpr ⟨hf,?_⟩
  rintro ⟨x,hxe,hx2,hxf⟩
  exact hN (List.mem_flatMap.mpr ⟨K.star x,List.mem_map.mpr
    ⟨x,outer_point_info.mpr ⟨hxe,hx2⟩,rfl⟩,hxf⟩)

theorem lift_free_outer_supports_cover {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hef : e≠f) (heg : e≠g) (hfg : f≠g)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0) :
    let K := clear H Q
    let hK := clear_valid hH Q
    let hs := (clear_edges_sublist H Q).subset
    ∀ w∈K.edges,
      w∈(outerMatching hH hK hs e (star_anchor_outer ha he)).support ∨
      w∈(outerMatching hH hK hs f (star_anchor_outer ha hf)).support ∨
      w∈(outerMatching hH hK hs g (star_anchor_outer ha hg)).support := by
  intro K hK hs w hw
  classical
  apply Classical.byContradiction
  intro h
  have hwe := (hole_iff_outside_support hH hK hs (star_anchor_outer ha he) hw).mpr (fun he=>h (Or.inl he))
  have hwf := (hole_iff_outside_support hH hK hs (star_anchor_outer ha hf) hw).mpr (fun hf=>h (Or.inr (Or.inl hf)))
  have hwg := (hole_iff_outside_support hH hK hs (star_anchor_outer ha hg) hw).mpr (fun hg=>h (Or.inr (Or.inr hg)))
  exact no_three_lift_free_holes hH ht hm hQ hQ4 h2 ha he hf hg hef heg hfg
    (hFree e he) (hFree f hf) (hFree g hg) hwe hwf hwg
#print axioms no_three_lift_free_holes
#print axioms lift_free_outer_supports_cover
end ShanRankNineArithmetic.B51Geometry
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51Zero
def pairs : List Nat := (List.range 10).flatMap fun i => ((List.range i).map fun j => 2^i + 2^j)
def sep (a b : Nat) : Bool := (a &&& b) == 0
def hit (v d : Nat) : Bool := (d &&& (2^v)) != 0
def admiss (A B C : List Nat) (d : Nat) : Bool := !(A.contains d || B.contains d || C.contains d)
def triple (A B C : List Nat) (d : Nat) : Bool :=
  A.any fun p => sep p d && B.any fun q => sep p q && sep q d && C.any fun r => sep p r && sep q r && sep r d
def cert (A B C : List Nat) (v : Nat) : Bool := pairs.all fun d => !(hit v d && admiss A B C d) || triple A B C d
theorem sound {A B C D : List Nat} {v : Nat} (h : cert A B C v = true)
    (hD : ∃ d ∈ D, d ∈ pairs ∧ hit v d = true ∧ admiss A B C d = true) :
    ∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ C, ∃ d ∈ D,
      sep p q = true ∧ sep p r = true ∧ sep p d = true ∧ sep q r = true ∧ sep q d = true ∧ sep r d = true := by
  obtain ⟨d,hd,hpair,hv,ha⟩ := hD
  have hd' := List.all_eq_true.mp h d hpair
  simp only [hv, ha, Bool.and_self, Bool.not_true, Bool.false_or] at hd'
  obtain ⟨p,hp,hp'⟩ := List.any_eq_true.mp hd'
  simp only [Bool.and_eq_true] at hp'
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp hp'.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  exact ⟨p,hp,q,hq,r,hr,d,hd,hq'.1.1,hr'.1.1,hp'.1,hr'.1.2,hq'.1.2,hr'.2⟩
def a : List Nat := [3,12,48,192,768]
def b10 : List Nat := [6,24,96,384,513]
def b46 : List Nat := [6,9,96,384,528]
def matchings : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | n+1, i::vs => vs.flatMap fun j => (matchings n (vs.erase j)).map fun rest => (2^i+2^j)::rest
  | _, _ => []
def eligible (B : List Nat) : List (List Nat) :=
  (matchings 5 (List.range 10)).filter fun C => C.all fun x => !(a.contains x || B.contains x)
def rowOK (B : List Nat) (s : List Nat × Nat) := decide (s.2 < 10) && cert a B s.1 s.2
theorem table_sound {B : List Nat} {T : List (List Nat × Nat)}
    (hc : T.map Prod.fst = eligible B) (ht : T.all (rowOK B) = true) :
    ∀ C ∈ eligible B, ∃ v, v < 10 ∧ cert a B C v = true := by
  intro C hC
  rw [← hc, List.mem_map] at hC
  obtain ⟨⟨K,v⟩, hk, rfl⟩ := hC
  have hz := List.all_eq_true.mp ht _ hk
  simpa only [rowOK, Bool.and_eq_true, decide_eq_true_eq] using (show ∃ w, (decide (w < 10) && cert a B K w) = true from ⟨v, hz⟩)
def b10_0 : List (List Nat × Nat) := [([5,10,80,288,640],0),([5,10,144,288,576],0),([5,10,144,544,320],0),([5,10,272,160,576],0),([5,10,528,160,320],0),([5,18,40,320,640],0),([5,18,72,288,640],0),([5,18,136,288,576],0),([5,18,136,544,320],0),([5,18,264,160,576],0),([5,18,520,160,320],0),([5,34,72,272,640],0)]
theorem b10_0_pass : b10_0.all (rowOK b10) = true := by decide +kernel
def b10_12 : List (List Nat × Nat) := [([5,34,136,272,576],0),([5,34,136,528,320],0),([5,34,264,80,640],0),([5,34,264,144,576],0),([5,34,520,144,320],0),([5,66,40,272,640],0),([5,66,136,272,544],0),([5,66,136,528,288],0),([5,66,264,144,544],0),([5,66,264,528,160],0),([5,66,520,144,288],0),([5,66,520,272,160],0)]
theorem b10_12_pass : b10_12.all (rowOK b10) = true := by decide +kernel
def b10_24 : List (List Nat × Nat) := [([5,130,40,272,576],0),([5,130,40,528,320],0),([5,130,72,272,544],0),([5,130,72,528,288],0),([5,130,264,80,544],0),([5,130,520,80,288],0),([5,258,40,80,640],0),([5,258,40,144,576],0),([5,258,72,144,544],0),([5,258,72,528,160],0),([5,258,136,80,544],0),([5,258,520,80,160],0)]
theorem b10_24_pass : b10_24.all (rowOK b10) = true := by decide +kernel
def b10_36 : List (List Nat × Nat) := [([5,514,40,144,320],0),([5,514,72,144,288],0),([5,514,72,272,160],0),([5,514,136,80,288],0),([5,514,264,80,160],0),([9,18,36,320,640],0),([9,18,68,288,640],0),([9,18,132,288,576],0),([9,18,132,544,320],0),([9,18,260,160,576],0),([9,18,516,160,320],0),([9,34,20,320,640],1)]
theorem b10_36_pass : b10_36.all (rowOK b10) = true := by decide +kernel
def b10_48 : List (List Nat × Nat) := [([9,34,68,272,640],0),([9,34,132,272,576],0),([9,34,132,528,320],0),([9,34,260,80,640],0),([9,34,260,144,576],0),([9,34,516,144,320],0),([9,66,20,288,640],0),([9,66,36,272,640],0),([9,66,132,272,544],0),([9,66,132,528,288],0),([9,66,260,144,544],0),([9,66,260,528,160],0)]
theorem b10_48_pass : b10_48.all (rowOK b10) = true := by decide +kernel
def b10_60 : List (List Nat × Nat) := [([9,66,516,144,288],0),([9,66,516,272,160],0),([9,130,20,288,576],0),([9,130,20,544,320],0),([9,130,36,272,576],0),([9,130,36,528,320],0),([9,130,68,272,544],0),([9,130,68,528,288],0),([9,130,260,80,544],0),([9,130,516,80,288],0),([9,258,20,160,576],0),([9,258,36,80,640],0)]
theorem b10_60_pass : b10_60.all (rowOK b10) = true := by decide +kernel
def b10_72 : List (List Nat × Nat) := [([9,258,36,144,576],0),([9,258,68,144,544],0),([9,258,68,528,160],0),([9,258,132,80,544],0),([9,258,516,80,160],0),([9,514,20,160,320],0),([9,514,36,144,320],0),([9,514,68,144,288],0),([9,514,68,272,160],0),([9,514,132,80,288],0),([9,514,260,80,160],0),([17,10,36,320,640],1)]
theorem b10_72_pass : b10_72.all (rowOK b10) = true := by decide +kernel
def b10_84 : List (List Nat × Nat) := [([17,10,68,288,640],0),([17,10,132,288,576],0),([17,10,132,544,320],0),([17,10,260,160,576],0),([17,10,516,160,320],0),([17,34,68,264,640],0),([17,34,132,264,576],0),([17,34,132,520,320],0),([17,34,260,72,640],0),([17,34,260,136,576],0),([17,34,516,136,320],0),([17,66,36,264,640],0)]
theorem b10_84_pass : b10_84.all (rowOK b10) = true := by decide +kernel
def b10_96 : List (List Nat × Nat) := [([17,66,132,264,544],0),([17,66,132,520,288],0),([17,66,260,40,640],0),([17,66,260,136,544],0),([17,66,260,520,160],0),([17,66,516,136,288],0),([17,66,516,264,160],0),([17,130,36,264,576],0),([17,130,36,520,320],0),([17,130,68,264,544],0),([17,130,68,520,288],0),([17,130,260,40,576],0)]
theorem b10_96_pass : b10_96.all (rowOK b10) = true := by decide +kernel
def b10_108 : List (List Nat × Nat) := [([17,130,260,72,544],0),([17,130,516,40,320],0),([17,130,516,72,288],0),([17,258,36,72,640],0),([17,258,36,136,576],0),([17,258,68,40,640],0),([17,258,68,136,544],0),([17,258,68,520,160],0),([17,258,132,40,576],0),([17,258,132,72,544],0),([17,258,516,72,160],0),([17,514,36,136,320],0)]
theorem b10_108_pass : b10_108.all (rowOK b10) = true := by decide +kernel
def b10_120 : List (List Nat × Nat) := [([17,514,68,136,288],0),([17,514,68,264,160],0),([17,514,132,40,320],0),([17,514,132,72,288],0),([17,514,260,72,160],0),([33,10,20,320,640],0),([33,10,68,272,640],0),([33,10,132,272,576],0),([33,10,132,528,320],0),([33,10,260,80,640],0),([33,10,260,144,576],0),([33,10,516,144,320],0)]
theorem b10_120_pass : b10_120.all (rowOK b10) = true := by decide +kernel
def b10_132 : List (List Nat × Nat) := [([33,18,68,264,640],0),([33,18,132,264,576],0),([33,18,132,520,320],0),([33,18,260,72,640],0),([33,18,260,136,576],0),([33,18,516,136,320],0),([33,66,20,264,640],0),([33,66,132,264,528],0),([33,66,132,520,272],0),([33,66,260,136,528],0),([33,66,260,520,144],0),([33,66,516,136,272],0)]
theorem b10_132_pass : b10_132.all (rowOK b10) = true := by decide +kernel
def b10_144 : List (List Nat × Nat) := [([33,66,516,264,144],0),([33,130,20,264,576],0),([33,130,20,520,320],0),([33,130,68,264,528],0),([33,130,68,520,272],0),([33,130,260,72,528],0),([33,130,260,520,80],0),([33,130,516,72,272],0),([33,130,516,264,80],0),([33,258,20,72,640],0),([33,258,20,136,576],0),([33,258,68,136,528],0)]
theorem b10_144_pass : b10_144.all (rowOK b10) = true := by decide +kernel
def b10_156 : List (List Nat × Nat) := [([33,258,68,520,144],0),([33,258,132,72,528],0),([33,258,132,520,80],0),([33,258,516,72,144],0),([33,258,516,136,80],0),([33,514,20,136,320],0),([33,514,68,136,272],0),([33,514,68,264,144],0),([33,514,132,72,272],0),([33,514,132,264,80],0),([33,514,260,72,144],0),([33,514,260,136,80],0)]
theorem b10_156_pass : b10_156.all (rowOK b10) = true := by decide +kernel
def b10_168 : List (List Nat × Nat) := [([65,10,20,288,640],1),([65,10,36,272,640],0),([65,10,132,272,544],0),([65,10,132,528,288],0),([65,10,260,144,544],0),([65,10,260,528,160],0),([65,10,516,144,288],0),([65,10,516,272,160],0),([65,18,36,264,640],0),([65,18,132,264,544],0),([65,18,132,520,288],0),([65,18,260,40,640],0)]
theorem b10_168_pass : b10_168.all (rowOK b10) = true := by decide +kernel
def b10_180 : List (List Nat × Nat) := [([65,18,260,136,544],0),([65,18,260,520,160],0),([65,18,516,136,288],0),([65,18,516,264,160],0),([65,34,20,264,640],0),([65,34,132,264,528],0),([65,34,132,520,272],0),([65,34,260,136,528],0),([65,34,260,520,144],0),([65,34,516,136,272],0),([65,34,516,264,144],0),([65,130,20,264,544],0)]
theorem b10_180_pass : b10_180.all (rowOK b10) = true := by decide +kernel
def b10_192 : List (List Nat × Nat) := [([65,130,20,520,288],0),([65,130,36,264,528],0),([65,130,36,520,272],0),([65,130,260,40,528],0),([65,130,516,40,272],0),([65,258,20,40,640],0),([65,258,20,136,544],0),([65,258,20,520,160],0),([65,258,36,136,528],0),([65,258,36,520,144],0),([65,258,132,40,528],0),([65,258,516,40,144],0)]
theorem b10_192_pass : b10_192.all (rowOK b10) = true := by decide +kernel
def b10_204 : List (List Nat × Nat) := [([65,514,20,136,288],0),([65,514,20,264,160],0),([65,514,36,136,272],0),([65,514,36,264,144],0),([65,514,132,40,272],0),([65,514,260,40,144],0),([129,10,20,288,576],0),([129,10,20,544,320],1),([129,10,36,272,576],0),([129,10,36,528,320],0),([129,10,68,272,544],0),([129,10,68,528,288],0)]
theorem b10_204_pass : b10_204.all (rowOK b10) = true := by decide +kernel
def b10_216 : List (List Nat × Nat) := [([129,10,260,80,544],0),([129,10,516,80,288],0),([129,18,36,264,576],0),([129,18,36,520,320],0),([129,18,68,264,544],0),([129,18,68,520,288],0),([129,18,260,40,576],0),([129,18,260,72,544],0),([129,18,516,40,320],0),([129,18,516,72,288],0),([129,34,20,264,576],0),([129,34,20,520,320],0)]
theorem b10_216_pass : b10_216.all (rowOK b10) = true := by decide +kernel
def b10_228 : List (List Nat × Nat) := [([129,34,68,264,528],0),([129,34,68,520,272],0),([129,34,260,72,528],0),([129,34,260,520,80],0),([129,34,516,72,272],0),([129,34,516,264,80],0),([129,66,20,264,544],0),([129,66,20,520,288],0),([129,66,36,264,528],0),([129,66,36,520,272],0),([129,66,260,40,528],0),([129,66,516,40,272],0)]
theorem b10_228_pass : b10_228.all (rowOK b10) = true := by decide +kernel
def b10_240 : List (List Nat × Nat) := [([129,258,20,40,576],0),([129,258,20,72,544],0),([129,258,36,72,528],0),([129,258,36,520,80],0),([129,258,68,40,528],0),([129,258,516,40,80],0),([129,514,20,40,320],0),([129,514,20,72,288],0),([129,514,36,72,272],0),([129,514,36,264,80],0),([129,514,68,40,272],0),([129,514,260,40,80],0)]
theorem b10_240_pass : b10_240.all (rowOK b10) = true := by decide +kernel
def b10_252 : List (List Nat × Nat) := [([257,10,20,160,576],0),([257,10,36,80,640],0),([257,10,36,144,576],0),([257,10,68,144,544],0),([257,10,68,528,160],0),([257,10,132,80,544],0),([257,10,516,80,160],0),([257,18,36,72,640],0),([257,18,36,136,576],0),([257,18,68,40,640],0),([257,18,68,136,544],0),([257,18,68,520,160],0)]
theorem b10_252_pass : b10_252.all (rowOK b10) = true := by decide +kernel
def b10_264 : List (List Nat × Nat) := [([257,18,132,40,576],0),([257,18,132,72,544],0),([257,18,516,72,160],0),([257,34,20,72,640],0),([257,34,20,136,576],0),([257,34,68,136,528],0),([257,34,68,520,144],0),([257,34,132,72,528],0),([257,34,132,520,80],0),([257,34,516,72,144],0),([257,34,516,136,80],0),([257,66,20,40,640],0)]
theorem b10_264_pass : b10_264.all (rowOK b10) = true := by decide +kernel
def b10_276 : List (List Nat × Nat) := [([257,66,20,136,544],0),([257,66,20,520,160],0),([257,66,36,136,528],0),([257,66,36,520,144],0),([257,66,132,40,528],0),([257,66,516,40,144],0),([257,130,20,40,576],0),([257,130,20,72,544],0),([257,130,36,72,528],0),([257,130,36,520,80],0),([257,130,68,40,528],0),([257,130,516,40,80],0)]
theorem b10_276_pass : b10_276.all (rowOK b10) = true := by decide +kernel
def b10_288 : List (List Nat × Nat) := [([257,514,20,72,160],0),([257,514,36,72,144],0),([257,514,36,136,80],0),([257,514,68,40,144],0),([257,514,132,40,80],0)]
theorem b10_288_pass : b10_288.all (rowOK b10) = true := by decide +kernel
def all_b10 : List (List Nat × Nat) := b10_0 ++ b10_12 ++ b10_24 ++ b10_36 ++ b10_48 ++ b10_60 ++ b10_72 ++ b10_84 ++ b10_96 ++ b10_108 ++ b10_120 ++ b10_132 ++ b10_144 ++ b10_156 ++ b10_168 ++ b10_180 ++ b10_192 ++ b10_204 ++ b10_216 ++ b10_228 ++ b10_240 ++ b10_252 ++ b10_264 ++ b10_276 ++ b10_288
theorem coverage_b10 : all_b10.map Prod.fst = eligible b10 := by decide +kernel
theorem all_b10_pass : all_b10.all (rowOK b10) = true := by
  simp only [all_b10, List.all_append, b10_0_pass, b10_12_pass, b10_24_pass, b10_36_pass, b10_48_pass, b10_60_pass, b10_72_pass, b10_84_pass, b10_96_pass, b10_108_pass, b10_120_pass, b10_132_pass, b10_144_pass, b10_156_pass, b10_168_pass, b10_180_pass, b10_192_pass, b10_204_pass, b10_216_pass, b10_228_pass, b10_240_pass, b10_252_pass, b10_264_pass, b10_276_pass, b10_288_pass, Bool.and_self]
theorem canonical_b10 : ∀ C ∈ eligible b10, ∃ v, v < 10 ∧ cert a b10 C v = true := @table_sound b10 all_b10 coverage_b10 all_b10_pass
#print axioms canonical_b10
def b46_0 : List (List Nat × Nat) := [([5,10,80,288,640],0),([5,10,144,288,576],0),([5,10,144,544,320],0),([5,10,272,160,576],0),([5,18,40,320,640],0),([5,18,72,288,640],0),([5,18,136,288,576],0),([5,18,136,544,320],0),([5,18,264,160,576],0),([5,18,520,160,320],0),([5,34,24,320,640],0),([5,34,72,272,640],0)]
theorem b46_0_pass : b46_0.all (rowOK b46) = true := by decide +kernel
def b46_12 : List (List Nat × Nat) := [([5,34,136,272,576],0),([5,34,264,80,640],0),([5,34,264,144,576],0),([5,34,520,144,320],0),([5,66,24,288,640],0),([5,66,40,272,640],0),([5,66,136,272,544],0),([5,66,264,144,544],0),([5,66,520,144,288],0),([5,66,520,272,160],0),([5,130,24,288,576],0),([5,130,24,544,320],0)]
theorem b46_12_pass : b46_12.all (rowOK b46) = true := by decide +kernel
def b46_24 : List (List Nat × Nat) := [([5,130,40,272,576],0),([5,130,72,272,544],0),([5,130,264,80,544],0),([5,130,520,80,288],0),([5,258,24,160,576],0),([5,258,40,80,640],0),([5,258,40,144,576],0),([5,258,72,144,544],0),([5,258,136,80,544],0),([5,258,520,80,160],0),([5,514,24,160,320],0),([5,514,40,144,320],0)]
theorem b46_24_pass : b46_24.all (rowOK b46) = true := by decide +kernel
def b46_36 : List (List Nat × Nat) := [([5,514,72,144,288],0),([5,514,72,272,160],0),([5,514,136,80,288],0),([5,514,264,80,160],0),([17,10,36,320,640],0),([17,10,68,288,640],0),([17,10,132,288,576],0),([17,10,132,544,320],0),([17,10,260,160,576],0),([17,10,516,160,320],0),([17,34,68,264,640],0),([17,34,132,264,576],0)]
theorem b46_36_pass : b46_36.all (rowOK b46) = true := by decide +kernel
def b46_48 : List (List Nat × Nat) := [([17,34,132,520,320],0),([17,34,260,72,640],0),([17,34,260,136,576],0),([17,34,516,136,320],0),([17,66,36,264,640],0),([17,66,132,264,544],0),([17,66,132,520,288],0),([17,66,260,40,640],0),([17,66,260,136,544],0),([17,66,260,520,160],0),([17,66,516,136,288],0),([17,66,516,264,160],0)]
theorem b46_48_pass : b46_48.all (rowOK b46) = true := by decide +kernel
def b46_60 : List (List Nat × Nat) := [([17,130,36,264,576],0),([17,130,36,520,320],0),([17,130,68,264,544],0),([17,130,68,520,288],0),([17,130,260,40,576],0),([17,130,260,72,544],0),([17,130,516,40,320],0),([17,130,516,72,288],0),([17,258,36,72,640],0),([17,258,36,136,576],0),([17,258,68,40,640],0),([17,258,68,136,544],0)]
theorem b46_60_pass : b46_60.all (rowOK b46) = true := by decide +kernel
def b46_72 : List (List Nat × Nat) := [([17,258,68,520,160],0),([17,258,132,40,576],0),([17,258,132,72,544],0),([17,258,516,72,160],0),([17,514,36,136,320],0),([17,514,68,136,288],0),([17,514,68,264,160],0),([17,514,132,40,320],0),([17,514,132,72,288],0),([17,514,260,72,160],0),([33,10,20,320,640],0),([33,10,68,272,640],0)]
theorem b46_72_pass : b46_72.all (rowOK b46) = true := by decide +kernel
def b46_84 : List (List Nat × Nat) := [([33,10,132,272,576],0),([33,10,260,80,640],0),([33,10,260,144,576],0),([33,10,516,144,320],0),([33,18,68,264,640],0),([33,18,132,264,576],0),([33,18,132,520,320],0),([33,18,260,72,640],0),([33,18,260,136,576],0),([33,18,516,136,320],0),([33,66,20,264,640],0),([33,66,132,520,272],0)]
theorem b46_84_pass : b46_84.all (rowOK b46) = true := by decide +kernel
def b46_96 : List (List Nat × Nat) := [([33,66,260,24,640],0),([33,66,260,520,144],0),([33,66,516,136,272],0),([33,66,516,264,144],0),([33,130,20,264,576],0),([33,130,20,520,320],0),([33,130,68,520,272],0),([33,130,260,24,576],0),([33,130,260,520,80],0),([33,130,516,24,320],0),([33,130,516,72,272],0),([33,130,516,264,80],0)]
theorem b46_96_pass : b46_96.all (rowOK b46) = true := by decide +kernel
def b46_108 : List (List Nat × Nat) := [([33,258,20,72,640],0),([33,258,20,136,576],0),([33,258,68,24,640],0),([33,258,68,520,144],0),([33,258,132,24,576],0),([33,258,132,520,80],0),([33,258,516,72,144],0),([33,258,516,136,80],0),([33,514,20,136,320],0),([33,514,68,136,272],0),([33,514,68,264,144],0),([33,514,132,24,320],0)]
theorem b46_108_pass : b46_108.all (rowOK b46) = true := by decide +kernel
def b46_120 : List (List Nat × Nat) := [([33,514,132,72,272],0),([33,514,132,264,80],0),([33,514,260,72,144],0),([33,514,260,136,80],0),([65,10,20,288,640],0),([65,10,36,272,640],0),([65,10,132,272,544],0),([65,10,260,144,544],0),([65,10,516,144,288],0),([65,10,516,272,160],0),([65,18,36,264,640],0),([65,18,132,264,544],0)]
theorem b46_120_pass : b46_120.all (rowOK b46) = true := by decide +kernel
def b46_132 : List (List Nat × Nat) := [([65,18,132,520,288],0),([65,18,260,40,640],0),([65,18,260,136,544],0),([65,18,260,520,160],0),([65,18,516,136,288],0),([65,18,516,264,160],0),([65,34,20,264,640],0),([65,34,132,520,272],0),([65,34,260,24,640],0),([65,34,260,520,144],0),([65,34,516,136,272],0),([65,34,516,264,144],0)]
theorem b46_132_pass : b46_132.all (rowOK b46) = true := by decide +kernel
def b46_144 : List (List Nat × Nat) := [([65,130,20,264,544],0),([65,130,20,520,288],0),([65,130,36,520,272],0),([65,130,260,24,544],0),([65,130,516,24,288],0),([65,130,516,40,272],0),([65,258,20,40,640],0),([65,258,20,136,544],0),([65,258,20,520,160],0),([65,258,36,24,640],0),([65,258,36,520,144],0),([65,258,132,24,544],0)]
theorem b46_144_pass : b46_144.all (rowOK b46) = true := by decide +kernel
def b46_156 : List (List Nat × Nat) := [([65,258,516,24,160],0),([65,258,516,40,144],0),([65,514,20,136,288],0),([65,514,20,264,160],0),([65,514,36,136,272],0),([65,514,36,264,144],0),([65,514,132,24,288],0),([65,514,132,40,272],0),([65,514,260,24,160],0),([65,514,260,40,144],0),([129,10,20,288,576],0),([129,10,20,544,320],0)]
theorem b46_156_pass : b46_156.all (rowOK b46) = true := by decide +kernel
def b46_168 : List (List Nat × Nat) := [([129,10,36,272,576],0),([129,10,68,272,544],0),([129,10,260,80,544],0),([129,10,516,80,288],0),([129,18,36,264,576],0),([129,18,36,520,320],0),([129,18,68,264,544],0),([129,18,68,520,288],0),([129,18,260,40,576],0),([129,18,260,72,544],0),([129,18,516,40,320],0),([129,18,516,72,288],0)]
theorem b46_168_pass : b46_168.all (rowOK b46) = true := by decide +kernel
def b46_180 : List (List Nat × Nat) := [([129,34,20,264,576],0),([129,34,20,520,320],0),([129,34,68,520,272],0),([129,34,260,24,576],0),([129,34,260,520,80],0),([129,34,516,24,320],0),([129,34,516,72,272],0),([129,34,516,264,80],0),([129,66,20,264,544],0),([129,66,20,520,288],0),([129,66,36,520,272],0),([129,66,260,24,544],0)]
theorem b46_180_pass : b46_180.all (rowOK b46) = true := by decide +kernel
def b46_192 : List (List Nat × Nat) := [([129,66,516,24,288],0),([129,66,516,40,272],0),([129,258,20,40,576],0),([129,258,20,72,544],0),([129,258,36,24,576],0),([129,258,36,520,80],0),([129,258,68,24,544],0),([129,258,516,40,80],0),([129,514,20,40,320],0),([129,514,20,72,288],0),([129,514,36,24,320],0),([129,514,36,72,272],0)]
theorem b46_192_pass : b46_192.all (rowOK b46) = true := by decide +kernel
def b46_204 : List (List Nat × Nat) := [([129,514,36,264,80],0),([129,514,68,24,288],0),([129,514,68,40,272],0),([129,514,260,40,80],0),([257,10,20,160,576],0),([257,10,36,80,640],0),([257,10,36,144,576],0),([257,10,68,144,544],0),([257,10,132,80,544],0),([257,10,516,80,160],0),([257,18,36,72,640],0),([257,18,36,136,576],0)]
theorem b46_204_pass : b46_204.all (rowOK b46) = true := by decide +kernel
def b46_216 : List (List Nat × Nat) := [([257,18,68,40,640],0),([257,18,68,136,544],0),([257,18,68,520,160],0),([257,18,132,40,576],0),([257,18,132,72,544],0),([257,18,516,72,160],0),([257,34,20,72,640],0),([257,34,20,136,576],0),([257,34,68,24,640],0),([257,34,68,520,144],0),([257,34,132,24,576],0),([257,34,132,520,80],0)]
theorem b46_216_pass : b46_216.all (rowOK b46) = true := by decide +kernel
def b46_228 : List (List Nat × Nat) := [([257,34,516,72,144],0),([257,34,516,136,80],0),([257,66,20,40,640],0),([257,66,20,136,544],0),([257,66,20,520,160],0),([257,66,36,24,640],0),([257,66,36,520,144],0),([257,66,132,24,544],0),([257,66,516,24,160],0),([257,66,516,40,144],0),([257,130,20,40,576],0),([257,130,20,72,544],0)]
theorem b46_228_pass : b46_228.all (rowOK b46) = true := by decide +kernel
def b46_240 : List (List Nat × Nat) := [([257,130,36,24,576],0),([257,130,36,520,80],0),([257,130,68,24,544],0),([257,130,516,40,80],0),([257,514,20,72,160],0),([257,514,36,72,144],0),([257,514,36,136,80],0),([257,514,68,24,160],0),([257,514,68,40,144],0),([257,514,132,40,80],0),([513,10,20,160,320],0),([513,10,36,144,320],0)]
theorem b46_240_pass : b46_240.all (rowOK b46) = true := by decide +kernel
def b46_252 : List (List Nat × Nat) := [([513,10,68,144,288],0),([513,10,68,272,160],0),([513,10,132,80,288],0),([513,10,260,80,160],0),([513,18,36,136,320],0),([513,18,68,136,288],0),([513,18,68,264,160],0),([513,18,132,40,320],0),([513,18,132,72,288],0),([513,18,260,72,160],0),([513,34,20,136,320],0),([513,34,68,136,272],0)]
theorem b46_252_pass : b46_252.all (rowOK b46) = true := by decide +kernel
def b46_264 : List (List Nat × Nat) := [([513,34,68,264,144],0),([513,34,132,24,320],0),([513,34,132,72,272],0),([513,34,132,264,80],0),([513,34,260,72,144],0),([513,34,260,136,80],0),([513,66,20,136,288],0),([513,66,20,264,160],0),([513,66,36,136,272],0),([513,66,36,264,144],0),([513,66,132,24,288],0),([513,66,132,40,272],0)]
theorem b46_264_pass : b46_264.all (rowOK b46) = true := by decide +kernel
def b46_276 : List (List Nat × Nat) := [([513,66,260,24,160],0),([513,66,260,40,144],0),([513,130,20,40,320],0),([513,130,20,72,288],0),([513,130,36,24,320],0),([513,130,36,72,272],0),([513,130,36,264,80],0),([513,130,68,24,288],0),([513,130,68,40,272],0),([513,130,260,40,80],0),([513,258,20,72,160],0),([513,258,36,72,144],0)]
theorem b46_276_pass : b46_276.all (rowOK b46) = true := by decide +kernel
def b46_288 : List (List Nat × Nat) := [([513,258,36,136,80],0),([513,258,68,24,160],0),([513,258,68,40,144],0),([513,258,132,40,80],0)]
theorem b46_288_pass : b46_288.all (rowOK b46) = true := by decide +kernel
def all_b46 : List (List Nat × Nat) := b46_0 ++ b46_12 ++ b46_24 ++ b46_36 ++ b46_48 ++ b46_60 ++ b46_72 ++ b46_84 ++ b46_96 ++ b46_108 ++ b46_120 ++ b46_132 ++ b46_144 ++ b46_156 ++ b46_168 ++ b46_180 ++ b46_192 ++ b46_204 ++ b46_216 ++ b46_228 ++ b46_240 ++ b46_252 ++ b46_264 ++ b46_276 ++ b46_288
theorem coverage_b46 : all_b46.map Prod.fst = eligible b46 := by decide +kernel
theorem all_b46_pass : all_b46.all (rowOK b46) = true := by
  simp only [all_b46, List.all_append, b46_0_pass, b46_12_pass, b46_24_pass, b46_36_pass, b46_48_pass, b46_60_pass, b46_72_pass, b46_84_pass, b46_96_pass, b46_108_pass, b46_120_pass, b46_132_pass, b46_144_pass, b46_156_pass, b46_168_pass, b46_180_pass, b46_192_pass, b46_204_pass, b46_216_pass, b46_228_pass, b46_240_pass, b46_252_pass, b46_264_pass, b46_276_pass, b46_288_pass, Bool.and_self]
theorem canonical_b46 : ∀ C ∈ eligible b46, ∃ v, v < 10 ∧ cert a b46 C v = true := @table_sound b46 all_b46 coverage_b46 all_b46_pass
#print axioms canonical_b46
theorem rainbow_canonical {B C D : List Nat} (hB : B = b10 ∨ B = b46) (hC : C ∈ eligible B)
    (hD : ∀ v, v < 10 →
      ∃ d ∈ D, d ∈ pairs ∧ hit v d = true ∧ admiss a B C d = true) :
    ∃ p ∈ a, ∃ q ∈ B, ∃ r ∈ C, ∃ d ∈ D,
      sep p q = true ∧ sep p r = true ∧ sep p d = true ∧ sep q r = true ∧ sep q d = true ∧ sep r d = true := by
  have hh : ∃ v, v < 10 ∧ cert a B C v = true := by
    rcases hB with rfl | rfl
    · exact canonical_b10 _ hC
    · exact canonical_b46 _ hC
  obtain ⟨v,hb,hv⟩ := hh
  exact sound hv (hD v hb)
#print axioms rainbow_canonical
def covers10 (D : List Nat) : Bool :=
  (List.range 10).all fun v => D.any fun d => pairs.contains d && hit v d
theorem all_matchings_cover : (matchings 5 (List.range 10)).all covers10 = true := by decide +kernel
theorem rainbow_canonical_D {B C D : List Nat} (hB : B = b10 ∨ B = b46) (hC : C ∈ eligible B)
    (hD : D ∈ matchings 5 (List.range 10)) (hf : ∀ d ∈ D, admiss a B C d = true) :
    ∃ p ∈ a, ∃ q ∈ B, ∃ r ∈ C, ∃ d ∈ D,
      sep p q = true ∧ sep p r = true ∧ sep p d = true ∧ sep q r = true ∧ sep q d = true ∧ sep r d = true := by
  apply rainbow_canonical hB hC
  intro v hv
  have hdc := List.all_eq_true.mp all_matchings_cover D hD
  have hw := List.all_eq_true.mp hdc v (List.mem_range.mpr hv)
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨d,hd,h.1,h.2,hf d hd⟩
#print axioms rainbow_canonical_D
theorem enumeration_complete (f : Nat → Nat) (k : Nat) (U : List Nat) (hu : U.Nodup) (hl : U.length = 2*k)
    (hf : ∀ x ∈ U, f x ∈ U ∧ f x ≠ x ∧ f (f x) = x) :
    ∃ M ∈ matchings k U, ∀ d, d ∈ M ↔ ∃ x ∈ U, d = 2^x + 2^(f x) := by
  induction k generalizing U with
  | zero =>
    have he : U = [] := List.length_eq_zero_iff.mp (by omega)
    subst U
    exact ⟨[],by simp [matchings],by simp⟩
  | succ k ih =>
    cases U with
    | nil => simp at hl
    | cons i vs =>
      have hi := hf i (by simp)
      have hj : f i ∈ vs := (List.mem_cons.mp hi.1).resolve_left hi.2.1
      have nd := List.nodup_cons.mp hu
      let w := vs.erase (f i)
      have hlen : w.length = 2*k := by
        dsimp [w]
        rw [List.length_erase_of_mem hj]
        simp only [List.length_cons] at hl
        omega
      have hw : ∀ x ∈ w, f x ∈ w ∧ f x ≠ x ∧ f (f x) = x := by
        intro x hx
        have hx' := nd.2.mem_erase_iff.mp hx
        have hxv : x ∈ i::vs := .tail _ hx'.2
        obtain ⟨hfmem, hne, hinv⟩ := hf x hxv
        refine ⟨nd.2.mem_erase_iff.mpr ⟨?_,?_⟩,hne,hinv⟩
        · intro he
          have hxi : x = i := by rw [← hinv, he, hi.2.2]
          exact nd.1 (hxi ▸ hx'.2)
        · apply (List.mem_cons.mp hfmem).resolve_left
          intro he
          exact hx'.1 (by rw [← hinv, he])
      obtain ⟨M,hm,he⟩ := ih w (nd.2.erase _) hlen hw
      refine ⟨(2^i+2^(f i))::M,List.mem_flatMap.mpr ⟨f i,hj,List.mem_map.mpr ⟨M,hm,rfl⟩⟩,?_⟩
      intro d
      constructor
      · intro hd
        rcases List.mem_cons.mp hd with hh | hh
        · exact ⟨i,by simp,hh⟩
        · obtain ⟨x,hx,h⟩ := (he d).mp hh
          exact ⟨x,.tail _ (List.mem_of_mem_erase hx),h⟩
      · rintro ⟨x,hx,rfl⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · simp
        · by_cases hh : x = f i
          · subst x
            simp [hi.2.2,Nat.add_comm]
          · exact .tail _ ((he _).mpr ⟨x,nd.2.mem_erase_iff.mpr ⟨hh,hxs⟩,rfl⟩)
open ShanRankNineArithmetic.RainbowB49
variable {α : Type}
def mateRel (M : Matching α) (x y : α) := ∃ e ∈ M.blocks, x ∈ e ∧ y ∈ e ∧ x ≠ y
theorem mate_symm {M : Matching α} {x y : α} (h : mateRel M x y) : mateRel M y x := by
  obtain ⟨e,he,hx,hy,hne⟩ := h
  exact ⟨e,he,hy,hx,hne.symm⟩
theorem pair_list {e : List α} (h : e.length=2) : ∃ x y, e=[x,y] := by
  match e with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h
theorem mate_exists {M : Matching α} {x : α} (hx : x ∈ M.support) : ∃ y, mateRel M x y := by
  obtain ⟨e,he,hxe⟩ := List.mem_flatMap.mp hx
  obtain ⟨a,b,h⟩ := pair_list (M.pair _ he).1
  have hne : a≠b := by simpa [h] using (M.pair _ he).2
  change x∈e at hxe
  rcases (show x=a ∨ x=b by simpa [h] using hxe) with rfl | rfl
  · exact ⟨b,e,he,by simp [h],by simp [h],hne⟩
  · exact ⟨a,e,he,by simp [h],by simp [h],hne.symm⟩
theorem mate_unique {M : Matching α} {x y z : α} (h1 : mateRel M x y) (h2 : mateRel M x z) : y=z := by
  obtain ⟨e,he,hxe,hye,hxy⟩ := h1
  obtain ⟨f,hf,hxf,hzf,hxz⟩ := h2
  have hh : e=f := by
    apply Classical.byContradiction
    intro hn
    exact M.apart e he f hf hn x hxe hxf
  subst f
  obtain ⟨a,b,hh⟩ := pair_list (M.pair _ he).1
  subst e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hxe hye hzf
  grind
theorem physical_covers {M : Matching α} {U : List α}
    (hs : M.support ⊆ U) (hm : M.blocks.length=5) (hU : U.length=10) : U ⊆ M.support := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hN := List.nodup_cons.mpr ⟨hn,M.support_nodup⟩
  have hs' : x::M.support ⊆ U := fun _ hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (fun h => hs h)
  have hb := hN.length_le_of_subset hs'
  rw [List.length_cons,M.support_length,hm,hU] at hb
  omega
noncomputable def partner (M : Matching α) (x : α) : α := by
  classical
  exact if h : ∃ y, mateRel M x y then Classical.choose h else x
theorem partner_good {M : Matching α} {x : α} (hx : x∈M.support) : mateRel M x (partner M x) := by
  classical
  have he := mate_exists hx
  simpa only [partner,dite_eq_left he] using Classical.choose_spec he
theorem mate_support {M : Matching α} {x y : α} (h : mateRel M x y) : x∈M.support ∧ y∈M.support := by
  obtain ⟨e,he,hx,hy,_⟩ := h
  exact ⟨List.mem_flatMap.mpr ⟨e,he,hx⟩,List.mem_flatMap.mpr ⟨e,he,hy⟩⟩
theorem partner_inv {M : Matching α} {x : α} (hx : x∈M.support) : partner M (partner M x) = x :=
  mate_unique (partner_good (mate_support (partner_good hx)).2) (mate_symm (partner_good hx))
def label [Inhabited α] (U : List α) (i : Nat) := U[i]?.getD default
theorem label_mem [Inhabited α] {U : List α} {i : Nat} (hi : i<U.length) : label U i ∈ U := by
  simp [label, List.getElem?_eq_getElem hi]
theorem label_idx [Inhabited α] [DecidableEq α] {U : List α} {x : α} (hx : x ∈ U) : label U (U.idxOf x)=x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  simp [label,List.getElem?_eq_getElem h]
theorem idx_label [Inhabited α] [DecidableEq α] {U : List α} {i : Nat} (hn : U.Nodup) (hi : i<U.length) : U.idxOf (label U i)=i := by
  simpa [label,List.getElem?_eq_getElem hi] using hn.idxOf_getElem i hi
def represents [DecidableEq α] (U : List α) (M : Matching α) (E : List Nat) : Prop :=
  ∀ d, d∈E ↔ ∃ x y, mateRel M x y ∧ d=2^(U.idxOf x)+2^(U.idxOf y)
theorem physical_enumeration [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α}
    (hn : U.Nodup) (hu : U.length=10) (hs : M.support ⊆ U) (hm : M.blocks.length=5) :
    ∃ E ∈ matchings 5 (List.range 10), represents U M E := by
  classical
  have hrev := physical_covers hs hm hu
  let f := fun i => U.idxOf (partner M (label U i))
  have hlt (i : Nat) (hi : i∈List.range 10) : i<U.length := by rw [hu]; exact List.mem_range.mp hi
  have hf : ∀ x ∈ List.range 10, f x ∈ List.range 10 ∧ f x ≠ x ∧ f (f x) = x := by
    intro x hx
    have hxu := label_mem (hlt x hx)
    have hxs := hrev hxu
    have hp := partner_good hxs
    have hpu := hs (mate_support hp).2
    have he : label U (f x)=partner M (label U x) := label_idx hpu
    refine ⟨List.mem_range.mpr (hu ▸ List.idxOf_lt_length_iff.mpr hpu),?_,?_⟩
    · intro hh
      rw [hh] at he
      obtain ⟨_,_,_,_,hne⟩ := hp
      exact hne he
    · change U.idxOf (partner M (label U (f x))) = x
      rw [he,partner_inv hxs,idx_label hn (hlt x hx)]
  obtain ⟨E,hE,hr⟩ := enumeration_complete f 5 (List.range 10) List.nodup_range (by decide) hf
  refine ⟨E,hE,?_⟩
  intro d
  rw [hr]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h := partner_good (hrev (label_mem (hlt i hi)))
    exact ⟨label U i,partner M (label U i),h,by rw [idx_label hn (hlt i hi)]⟩
  · rintro ⟨x,y,hxy,rfl⟩
    have hx := (mate_support hxy).1
    have hix := List.idxOf_lt_length_iff.mpr (hs hx)
    refine ⟨U.idxOf x,List.mem_range.mpr (hu ▸ hix),?_⟩
    have hp := mate_unique (partner_good hx) hxy
    simp only [f,label_idx (hs hx),hp]
theorem pair_bit {i j : Nat} (hn : i≠j) (k : Nat) :
    (2^i+2^j).testBit k = decide (i=k ∨ j=k) := by
  have aux {u v : Nat} (hlt : u<v) :
      (2^u+2^v).testBit k = decide (u=k ∨ v=k) := by
    rw [← Nat.or_two_pow_eq_add_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]
    simp [Nat.testBit_or,Nat.testBit_two_pow]
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · exact aux h
  · simpa only [Nat.add_comm (2^j) (2^i),@or_comm (j=k) (i=k)] using aux h
theorem ix_inj [Inhabited α] [DecidableEq α] {U : List α} {x y : α} (hx : x∈U) (hy : y∈U)
    (h : U.idxOf x = U.idxOf y) : x=y := by
  simpa only [label_idx hx,label_idx hy] using congrArg (label U) h
def BlockRep [DecidableEq α] (U : List α) (e : List α) (d : Nat) : Prop :=
  ∀ x ∈ U, x∈e ↔ d.testBit (U.idxOf x) = true
theorem lift_edge [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α} {L : List Nat}
    (hs : M.support ⊆ U) (hr : represents U M L) {d : Nat} (hd : d∈L) :
    ∃ e ∈ M.blocks, BlockRep U e d := by
  obtain ⟨x,y,hxy,rfl⟩ := (hr d).mp hd
  have hx := hs (mate_support hxy).1
  have hy := hs (mate_support hxy).2
  obtain ⟨e,he,hxe,hye,hne⟩ := hxy
  have hn : U.idxOf x ≠ U.idxOf y := fun h => hne (ix_inj hx hy h)
  obtain ⟨l,r,hh⟩ := pair_list (M.pair _ he).1
  subst e
  refine ⟨[l,r],he,?_⟩
  intro z hz
  rw [pair_bit hn, decide_eq_true_eq]
  have hix : U.idxOf x=U.idxOf z ↔ x=z := ⟨ix_inj hx hz, fun h => h ▸ rfl⟩
  have hiy : U.idxOf y=U.idxOf z ↔ y=z := ⟨ix_inj hy hz, fun h => h ▸ rfl⟩
  rw [hix,hiy]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at *
  grind
theorem lift_sep [DecidableEq α] {U : List α} {e f : List α} {p q : Nat}
    (he : BlockRep U e p) (hf : BlockRep U f q) (hes : e ⊆ U) (hs : sep p q=true) : Disjoint e f := by
  intro x hx hfx
  have h1 := (he x (hes hx)).mp hx
  have h2 := (hf x (hes hx)).mp hfx
  have h0 : p &&& q = 0 := beq_iff_eq.mp hs
  have h := congrArg (fun d : Nat => d.testBit (U.idxOf x)) h0
  simp [Nat.testBit_and,h1,h2] at h
def ends (d : Nat) : List Nat := (List.range 10).filter d.testBit
def remask (P : List Nat) (d : Nat) : Nat :=
  match ends d with
  | i::j::_ => 2^(P[i]?.getD 10)+2^(P[j]?.getD 10)
  | _ => 0
def sameSet (F G : List Nat) : Bool := F.all G.contains && G.all F.contains
def permOK (P : List Nat) : Bool := (((P.length == 10 && P.all (· < 10)) && (List.range 10).all P.contains) && decide P.Nodup)
def normOK (B P : List Nat) (type46 : Bool) : Bool :=
  permOK P &&
  sameSet (a.map (remask P)) a &&
  sameSet (B.map (remask P)) (if type46 then b46 else b10)
def eligibleB := (matchings 5 (List.range 10)).filter fun B => B.all fun d => !a.contains d
abbrev NormalRow := List Nat × Bool × List Nat
def nrowOK (t : NormalRow) : Bool := normOK t.1 t.2.2 t.2.1
def norm_0 : List NormalRow := [([5,10,80,288,640],true,[1,0,2,3,5,4,6,7,9,8]),([5,10,80,544,384],true,[1,0,2,3,5,4,6,7,8,9]),([5,10,144,288,576],true,[1,0,2,3,5,4,7,6,9,8]),([5,10,144,544,320],true,[1,0,2,3,5,4,7,6,8,9]),([5,10,272,96,640],true,[1,0,2,3,4,5,6,7,9,8]),([5,10,272,160,576],true,[1,0,2,3,4,5,7,6,9,8]),([5,10,528,96,384],true,[1,0,2,3,4,5,6,7,8,9]),([5,10,528,160,320],true,[1,0,2,3,4,5,7,6,8,9]),([5,18,40,320,640],true,[5,4,6,7,9,8,1,0,2,3]),([5,18,40,576,384],true,[5,4,6,7,9,8,0,1,2,3]),([5,18,72,288,640],false,[1,0,2,3,9,8,4,5,7,6]),([5,18,72,544,384],false,[1,0,2,3,9,8,4,5,6,7])]
theorem norm_0_ok : norm_0.all nrowOK = true := by decide +kernel
def norm_12 : List NormalRow := [([5,18,136,288,576],false,[1,0,2,3,9,8,5,4,7,6]),([5,18,136,544,320],false,[1,0,2,3,9,8,5,4,6,7]),([5,18,264,96,640],false,[1,0,2,3,9,8,7,6,4,5]),([5,18,264,160,576],false,[1,0,2,3,9,8,6,7,4,5]),([5,18,520,96,384],false,[1,0,2,3,9,8,7,6,5,4]),([5,18,520,160,320],false,[1,0,2,3,9,8,6,7,5,4]),([5,34,24,320,640],true,[5,4,6,7,8,9,1,0,2,3]),([5,34,24,576,384],true,[5,4,6,7,8,9,0,1,2,3]),([5,34,72,272,640],false,[1,0,2,3,8,9,4,5,7,6]),([5,34,72,528,384],false,[1,0,2,3,8,9,4,5,6,7]),([5,34,136,272,576],false,[1,0,2,3,8,9,5,4,7,6]),([5,34,136,528,320],false,[1,0,2,3,8,9,5,4,6,7])]
theorem norm_12_ok : norm_12.all nrowOK = true := by decide +kernel
def norm_24 : List NormalRow := [([5,34,264,80,640],false,[1,0,2,3,8,9,7,6,4,5]),([5,34,264,144,576],false,[1,0,2,3,8,9,6,7,4,5]),([5,34,520,80,384],false,[1,0,2,3,8,9,7,6,5,4]),([5,34,520,144,320],false,[1,0,2,3,8,9,6,7,5,4]),([5,66,24,288,640],false,[1,0,2,3,4,5,9,8,6,7]),([5,66,24,544,384],false,[1,0,2,3,4,5,9,8,7,6]),([5,66,40,272,640],false,[1,0,2,3,5,4,9,8,6,7]),([5,66,40,528,384],false,[1,0,2,3,5,4,9,8,7,6]),([5,66,136,272,544],true,[5,4,6,7,1,0,9,8,2,3]),([5,66,136,528,288],true,[5,4,6,7,0,1,9,8,2,3]),([5,66,264,144,544],false,[1,0,2,3,7,6,9,8,4,5]),([5,66,264,528,160],false,[1,0,2,3,6,7,9,8,4,5])]
theorem norm_24_ok : norm_24.all nrowOK = true := by decide +kernel
def norm_36 : List NormalRow := [([5,66,520,144,288],false,[1,0,2,3,7,6,9,8,5,4]),([5,66,520,272,160],false,[1,0,2,3,6,7,9,8,5,4]),([5,130,24,288,576],false,[1,0,2,3,4,5,8,9,6,7]),([5,130,24,544,320],false,[1,0,2,3,4,5,8,9,7,6]),([5,130,40,272,576],false,[1,0,2,3,5,4,8,9,6,7]),([5,130,40,528,320],false,[1,0,2,3,5,4,8,9,7,6]),([5,130,72,272,544],true,[5,4,6,7,1,0,8,9,2,3]),([5,130,72,528,288],true,[5,4,6,7,0,1,8,9,2,3]),([5,130,264,80,544],false,[1,0,2,3,7,6,8,9,4,5]),([5,130,264,528,96],false,[1,0,2,3,6,7,8,9,4,5]),([5,130,520,80,288],false,[1,0,2,3,7,6,8,9,5,4]),([5,130,520,272,96],false,[1,0,2,3,6,7,8,9,5,4])]
theorem norm_36_ok : norm_36.all nrowOK = true := by decide +kernel
def norm_48 : List NormalRow := [([5,258,24,96,640],false,[1,0,2,3,4,5,6,7,9,8]),([5,258,24,160,576],false,[1,0,2,3,4,5,7,6,9,8]),([5,258,40,80,640],false,[1,0,2,3,5,4,6,7,9,8]),([5,258,40,144,576],false,[1,0,2,3,5,4,7,6,9,8]),([5,258,72,144,544],false,[1,0,2,3,6,7,4,5,9,8]),([5,258,72,528,160],false,[1,0,2,3,7,6,4,5,9,8]),([5,258,136,80,544],false,[1,0,2,3,6,7,5,4,9,8]),([5,258,136,528,96],false,[1,0,2,3,7,6,5,4,9,8]),([5,258,520,80,160],true,[5,4,6,7,1,0,2,3,9,8]),([5,258,520,144,96],true,[5,4,6,7,0,1,2,3,9,8]),([5,514,24,96,384],false,[1,0,2,3,4,5,6,7,8,9]),([5,514,24,160,320],false,[1,0,2,3,4,5,7,6,8,9])]
theorem norm_48_ok : norm_48.all nrowOK = true := by decide +kernel
def norm_60 : List NormalRow := [([5,514,40,80,384],false,[1,0,2,3,5,4,6,7,8,9]),([5,514,40,144,320],false,[1,0,2,3,5,4,7,6,8,9]),([5,514,72,144,288],false,[1,0,2,3,6,7,4,5,8,9]),([5,514,72,272,160],false,[1,0,2,3,7,6,4,5,8,9]),([5,514,136,80,288],false,[1,0,2,3,6,7,5,4,8,9]),([5,514,136,272,96],false,[1,0,2,3,7,6,5,4,8,9]),([5,514,264,80,160],true,[5,4,6,7,1,0,2,3,8,9]),([5,514,264,144,96],true,[5,4,6,7,0,1,2,3,8,9]),([9,6,80,288,640],true,[0,1,2,3,5,4,6,7,9,8]),([9,6,80,544,384],true,[0,1,2,3,5,4,6,7,8,9]),([9,6,144,288,576],true,[0,1,2,3,5,4,7,6,9,8]),([9,6,144,544,320],true,[0,1,2,3,5,4,7,6,8,9])]
theorem norm_60_ok : norm_60.all nrowOK = true := by decide +kernel
def norm_72 : List NormalRow := [([9,6,272,96,640],true,[0,1,2,3,4,5,6,7,9,8]),([9,6,272,160,576],true,[0,1,2,3,4,5,7,6,9,8]),([9,6,528,96,384],true,[0,1,2,3,4,5,6,7,8,9]),([9,6,528,160,320],true,[0,1,2,3,4,5,7,6,8,9]),([9,18,36,320,640],true,[5,4,7,6,9,8,1,0,2,3]),([9,18,36,576,384],true,[5,4,7,6,9,8,0,1,2,3]),([9,18,68,288,640],false,[1,0,3,2,9,8,4,5,7,6]),([9,18,68,544,384],false,[1,0,3,2,9,8,4,5,6,7]),([9,18,132,288,576],false,[1,0,3,2,9,8,5,4,7,6]),([9,18,132,544,320],false,[1,0,3,2,9,8,5,4,6,7]),([9,18,260,96,640],false,[1,0,3,2,9,8,7,6,4,5]),([9,18,260,160,576],false,[1,0,3,2,9,8,6,7,4,5])]
theorem norm_72_ok : norm_72.all nrowOK = true := by decide +kernel
def norm_84 : List NormalRow := [([9,18,516,96,384],false,[1,0,3,2,9,8,7,6,5,4]),([9,18,516,160,320],false,[1,0,3,2,9,8,6,7,5,4]),([9,34,20,320,640],true,[5,4,7,6,8,9,1,0,2,3]),([9,34,20,576,384],true,[5,4,7,6,8,9,0,1,2,3]),([9,34,68,272,640],false,[1,0,3,2,8,9,4,5,7,6]),([9,34,68,528,384],false,[1,0,3,2,8,9,4,5,6,7]),([9,34,132,272,576],false,[1,0,3,2,8,9,5,4,7,6]),([9,34,132,528,320],false,[1,0,3,2,8,9,5,4,6,7]),([9,34,260,80,640],false,[1,0,3,2,8,9,7,6,4,5]),([9,34,260,144,576],false,[1,0,3,2,8,9,6,7,4,5]),([9,34,516,80,384],false,[1,0,3,2,8,9,7,6,5,4]),([9,34,516,144,320],false,[1,0,3,2,8,9,6,7,5,4])]
theorem norm_84_ok : norm_84.all nrowOK = true := by decide +kernel
def norm_96 : List NormalRow := [([9,66,20,288,640],false,[1,0,3,2,4,5,9,8,6,7]),([9,66,20,544,384],false,[1,0,3,2,4,5,9,8,7,6]),([9,66,36,272,640],false,[1,0,3,2,5,4,9,8,6,7]),([9,66,36,528,384],false,[1,0,3,2,5,4,9,8,7,6]),([9,66,132,272,544],true,[5,4,7,6,1,0,9,8,2,3]),([9,66,132,528,288],true,[5,4,7,6,0,1,9,8,2,3]),([9,66,260,144,544],false,[1,0,3,2,7,6,9,8,4,5]),([9,66,260,528,160],false,[1,0,3,2,6,7,9,8,4,5]),([9,66,516,144,288],false,[1,0,3,2,7,6,9,8,5,4]),([9,66,516,272,160],false,[1,0,3,2,6,7,9,8,5,4]),([9,130,20,288,576],false,[1,0,3,2,4,5,8,9,6,7]),([9,130,20,544,320],false,[1,0,3,2,4,5,8,9,7,6])]
theorem norm_96_ok : norm_96.all nrowOK = true := by decide +kernel
def norm_108 : List NormalRow := [([9,130,36,272,576],false,[1,0,3,2,5,4,8,9,6,7]),([9,130,36,528,320],false,[1,0,3,2,5,4,8,9,7,6]),([9,130,68,272,544],true,[5,4,7,6,1,0,8,9,2,3]),([9,130,68,528,288],true,[5,4,7,6,0,1,8,9,2,3]),([9,130,260,80,544],false,[1,0,3,2,7,6,8,9,4,5]),([9,130,260,528,96],false,[1,0,3,2,6,7,8,9,4,5]),([9,130,516,80,288],false,[1,0,3,2,7,6,8,9,5,4]),([9,130,516,272,96],false,[1,0,3,2,6,7,8,9,5,4]),([9,258,20,96,640],false,[1,0,3,2,4,5,6,7,9,8]),([9,258,20,160,576],false,[1,0,3,2,4,5,7,6,9,8]),([9,258,36,80,640],false,[1,0,3,2,5,4,6,7,9,8]),([9,258,36,144,576],false,[1,0,3,2,5,4,7,6,9,8])]
theorem norm_108_ok : norm_108.all nrowOK = true := by decide +kernel
def norm_120 : List NormalRow := [([9,258,68,144,544],false,[1,0,3,2,6,7,4,5,9,8]),([9,258,68,528,160],false,[1,0,3,2,7,6,4,5,9,8]),([9,258,132,80,544],false,[1,0,3,2,6,7,5,4,9,8]),([9,258,132,528,96],false,[1,0,3,2,7,6,5,4,9,8]),([9,258,516,80,160],true,[5,4,7,6,1,0,2,3,9,8]),([9,258,516,144,96],true,[5,4,7,6,0,1,2,3,9,8]),([9,514,20,96,384],false,[1,0,3,2,4,5,6,7,8,9]),([9,514,20,160,320],false,[1,0,3,2,4,5,7,6,8,9]),([9,514,36,80,384],false,[1,0,3,2,5,4,6,7,8,9]),([9,514,36,144,320],false,[1,0,3,2,5,4,7,6,8,9]),([9,514,68,144,288],false,[1,0,3,2,6,7,4,5,8,9]),([9,514,68,272,160],false,[1,0,3,2,7,6,4,5,8,9])]
theorem norm_120_ok : norm_120.all nrowOK = true := by decide +kernel
def norm_132 : List NormalRow := [([9,514,132,80,288],false,[1,0,3,2,6,7,5,4,8,9]),([9,514,132,272,96],false,[1,0,3,2,7,6,5,4,8,9]),([9,514,260,80,160],true,[5,4,7,6,1,0,2,3,8,9]),([9,514,260,144,96],true,[5,4,7,6,0,1,2,3,8,9]),([17,6,40,320,640],true,[4,5,6,7,9,8,1,0,2,3]),([17,6,40,576,384],true,[4,5,6,7,9,8,0,1,2,3]),([17,6,72,288,640],false,[0,1,2,3,9,8,4,5,7,6]),([17,6,72,544,384],false,[0,1,2,3,9,8,4,5,6,7]),([17,6,136,288,576],false,[0,1,2,3,9,8,5,4,7,6]),([17,6,136,544,320],false,[0,1,2,3,9,8,5,4,6,7]),([17,6,264,96,640],false,[0,1,2,3,9,8,7,6,4,5]),([17,6,264,160,576],false,[0,1,2,3,9,8,6,7,4,5])]
theorem norm_132_ok : norm_132.all nrowOK = true := by decide +kernel
def norm_144 : List NormalRow := [([17,6,520,96,384],false,[0,1,2,3,9,8,7,6,5,4]),([17,6,520,160,320],false,[0,1,2,3,9,8,6,7,5,4]),([17,10,36,320,640],true,[4,5,7,6,9,8,1,0,2,3]),([17,10,36,576,384],true,[4,5,7,6,9,8,0,1,2,3]),([17,10,68,288,640],false,[0,1,3,2,9,8,4,5,7,6]),([17,10,68,544,384],false,[0,1,3,2,9,8,4,5,6,7]),([17,10,132,288,576],false,[0,1,3,2,9,8,5,4,7,6]),([17,10,132,544,320],false,[0,1,3,2,9,8,5,4,6,7]),([17,10,260,96,640],false,[0,1,3,2,9,8,7,6,4,5]),([17,10,260,160,576],false,[0,1,3,2,9,8,6,7,4,5]),([17,10,516,96,384],false,[0,1,3,2,9,8,7,6,5,4]),([17,10,516,160,320],false,[0,1,3,2,9,8,6,7,5,4])]
theorem norm_144_ok : norm_144.all nrowOK = true := by decide +kernel
def norm_156 : List NormalRow := [([17,34,68,264,640],true,[1,0,5,4,2,3,6,7,9,8]),([17,34,68,520,384],true,[1,0,5,4,2,3,6,7,8,9]),([17,34,132,264,576],true,[1,0,5,4,2,3,7,6,9,8]),([17,34,132,520,320],true,[1,0,5,4,2,3,7,6,8,9]),([17,34,260,72,640],true,[1,0,4,5,2,3,6,7,9,8]),([17,34,260,136,576],true,[1,0,4,5,2,3,7,6,9,8]),([17,34,516,72,384],true,[1,0,4,5,2,3,6,7,8,9]),([17,34,516,136,320],true,[1,0,4,5,2,3,7,6,8,9]),([17,66,36,264,640],false,[1,0,4,5,2,3,9,8,6,7]),([17,66,36,520,384],false,[1,0,4,5,2,3,9,8,7,6]),([17,66,132,264,544],false,[1,0,7,6,2,3,9,8,5,4]),([17,66,132,520,288],false,[1,0,7,6,2,3,9,8,4,5])]
theorem norm_156_ok : norm_156.all nrowOK = true := by decide +kernel
def norm_168 : List NormalRow := [([17,66,260,40,640],false,[1,0,5,4,2,3,9,8,6,7]),([17,66,260,136,544],false,[1,0,6,7,2,3,9,8,5,4]),([17,66,260,520,160],true,[5,4,1,0,6,7,9,8,2,3]),([17,66,516,40,384],false,[1,0,5,4,2,3,9,8,7,6]),([17,66,516,136,288],false,[1,0,6,7,2,3,9,8,4,5]),([17,66,516,264,160],true,[5,4,0,1,6,7,9,8,2,3]),([17,130,36,264,576],false,[1,0,4,5,2,3,8,9,6,7]),([17,130,36,520,320],false,[1,0,4,5,2,3,8,9,7,6]),([17,130,68,264,544],false,[1,0,7,6,2,3,8,9,5,4]),([17,130,68,520,288],false,[1,0,7,6,2,3,8,9,4,5]),([17,130,260,40,576],false,[1,0,5,4,2,3,8,9,6,7]),([17,130,260,72,544],false,[1,0,6,7,2,3,8,9,5,4])]
theorem norm_168_ok : norm_168.all nrowOK = true := by decide +kernel
def norm_180 : List NormalRow := [([17,130,260,520,96],true,[5,4,1,0,6,7,8,9,2,3]),([17,130,516,40,320],false,[1,0,5,4,2,3,8,9,7,6]),([17,130,516,72,288],false,[1,0,6,7,2,3,8,9,4,5]),([17,130,516,264,96],true,[5,4,0,1,6,7,8,9,2,3]),([17,258,36,72,640],false,[1,0,4,5,2,3,6,7,9,8]),([17,258,36,136,576],false,[1,0,4,5,2,3,7,6,9,8]),([17,258,68,40,640],false,[1,0,5,4,2,3,6,7,9,8]),([17,258,68,136,544],true,[5,4,1,0,6,7,2,3,9,8]),([17,258,68,520,160],false,[1,0,6,7,2,3,5,4,9,8]),([17,258,132,40,576],false,[1,0,5,4,2,3,7,6,9,8]),([17,258,132,72,544],true,[5,4,0,1,6,7,2,3,9,8]),([17,258,132,520,96],false,[1,0,6,7,2,3,4,5,9,8])]
theorem norm_180_ok : norm_180.all nrowOK = true := by decide +kernel
def norm_192 : List NormalRow := [([17,258,516,72,160],false,[1,0,7,6,2,3,5,4,9,8]),([17,258,516,136,96],false,[1,0,7,6,2,3,4,5,9,8]),([17,514,36,72,384],false,[1,0,4,5,2,3,6,7,8,9]),([17,514,36,136,320],false,[1,0,4,5,2,3,7,6,8,9]),([17,514,68,40,384],false,[1,0,5,4,2,3,6,7,8,9]),([17,514,68,136,288],true,[5,4,1,0,6,7,2,3,8,9]),([17,514,68,264,160],false,[1,0,6,7,2,3,5,4,8,9]),([17,514,132,40,320],false,[1,0,5,4,2,3,7,6,8,9]),([17,514,132,72,288],true,[5,4,0,1,6,7,2,3,8,9]),([17,514,132,264,96],false,[1,0,6,7,2,3,4,5,8,9]),([17,514,260,72,160],false,[1,0,7,6,2,3,5,4,8,9]),([17,514,260,136,96],false,[1,0,7,6,2,3,4,5,8,9])]
theorem norm_192_ok : norm_192.all nrowOK = true := by decide +kernel
def norm_204 : List NormalRow := [([33,6,24,320,640],true,[4,5,6,7,8,9,1,0,2,3]),([33,6,24,576,384],true,[4,5,6,7,8,9,0,1,2,3]),([33,6,72,272,640],false,[0,1,2,3,8,9,4,5,7,6]),([33,6,72,528,384],false,[0,1,2,3,8,9,4,5,6,7]),([33,6,136,272,576],false,[0,1,2,3,8,9,5,4,7,6]),([33,6,136,528,320],false,[0,1,2,3,8,9,5,4,6,7]),([33,6,264,80,640],false,[0,1,2,3,8,9,7,6,4,5]),([33,6,264,144,576],false,[0,1,2,3,8,9,6,7,4,5]),([33,6,520,80,384],false,[0,1,2,3,8,9,7,6,5,4]),([33,6,520,144,320],false,[0,1,2,3,8,9,6,7,5,4]),([33,10,20,320,640],true,[4,5,7,6,8,9,1,0,2,3]),([33,10,20,576,384],true,[4,5,7,6,8,9,0,1,2,3])]
theorem norm_204_ok : norm_204.all nrowOK = true := by decide +kernel
def norm_216 : List NormalRow := [([33,10,68,272,640],false,[0,1,3,2,8,9,4,5,7,6]),([33,10,68,528,384],false,[0,1,3,2,8,9,4,5,6,7]),([33,10,132,272,576],false,[0,1,3,2,8,9,5,4,7,6]),([33,10,132,528,320],false,[0,1,3,2,8,9,5,4,6,7]),([33,10,260,80,640],false,[0,1,3,2,8,9,7,6,4,5]),([33,10,260,144,576],false,[0,1,3,2,8,9,6,7,4,5]),([33,10,516,80,384],false,[0,1,3,2,8,9,7,6,5,4]),([33,10,516,144,320],false,[0,1,3,2,8,9,6,7,5,4]),([33,18,68,264,640],true,[0,1,5,4,2,3,6,7,9,8]),([33,18,68,520,384],true,[0,1,5,4,2,3,6,7,8,9]),([33,18,132,264,576],true,[0,1,5,4,2,3,7,6,9,8]),([33,18,132,520,320],true,[0,1,5,4,2,3,7,6,8,9])]
theorem norm_216_ok : norm_216.all nrowOK = true := by decide +kernel
def norm_228 : List NormalRow := [([33,18,260,72,640],true,[0,1,4,5,2,3,6,7,9,8]),([33,18,260,136,576],true,[0,1,4,5,2,3,7,6,9,8]),([33,18,516,72,384],true,[0,1,4,5,2,3,6,7,8,9]),([33,18,516,136,320],true,[0,1,4,5,2,3,7,6,8,9]),([33,66,20,264,640],false,[1,0,4,5,3,2,9,8,6,7]),([33,66,20,520,384],false,[1,0,4,5,3,2,9,8,7,6]),([33,66,132,264,528],false,[1,0,7,6,3,2,9,8,5,4]),([33,66,132,520,272],false,[1,0,7,6,3,2,9,8,4,5]),([33,66,260,24,640],false,[1,0,5,4,3,2,9,8,6,7]),([33,66,260,136,528],false,[1,0,6,7,3,2,9,8,5,4]),([33,66,260,520,144],true,[5,4,1,0,7,6,9,8,2,3]),([33,66,516,24,384],false,[1,0,5,4,3,2,9,8,7,6])]
theorem norm_228_ok : norm_228.all nrowOK = true := by decide +kernel
def norm_240 : List NormalRow := [([33,66,516,136,272],false,[1,0,6,7,3,2,9,8,4,5]),([33,66,516,264,144],true,[5,4,0,1,7,6,9,8,2,3]),([33,130,20,264,576],false,[1,0,4,5,3,2,8,9,6,7]),([33,130,20,520,320],false,[1,0,4,5,3,2,8,9,7,6]),([33,130,68,264,528],false,[1,0,7,6,3,2,8,9,5,4]),([33,130,68,520,272],false,[1,0,7,6,3,2,8,9,4,5]),([33,130,260,24,576],false,[1,0,5,4,3,2,8,9,6,7]),([33,130,260,72,528],false,[1,0,6,7,3,2,8,9,5,4]),([33,130,260,520,80],true,[5,4,1,0,7,6,8,9,2,3]),([33,130,516,24,320],false,[1,0,5,4,3,2,8,9,7,6]),([33,130,516,72,272],false,[1,0,6,7,3,2,8,9,4,5]),([33,130,516,264,80],true,[5,4,0,1,7,6,8,9,2,3])]
theorem norm_240_ok : norm_240.all nrowOK = true := by decide +kernel
def norm_252 : List NormalRow := [([33,258,20,72,640],false,[1,0,4,5,3,2,6,7,9,8]),([33,258,20,136,576],false,[1,0,4,5,3,2,7,6,9,8]),([33,258,68,24,640],false,[1,0,5,4,3,2,6,7,9,8]),([33,258,68,136,528],true,[5,4,1,0,7,6,2,3,9,8]),([33,258,68,520,144],false,[1,0,6,7,3,2,5,4,9,8]),([33,258,132,24,576],false,[1,0,5,4,3,2,7,6,9,8]),([33,258,132,72,528],true,[5,4,0,1,7,6,2,3,9,8]),([33,258,132,520,80],false,[1,0,6,7,3,2,4,5,9,8]),([33,258,516,72,144],false,[1,0,7,6,3,2,5,4,9,8]),([33,258,516,136,80],false,[1,0,7,6,3,2,4,5,9,8]),([33,514,20,72,384],false,[1,0,4,5,3,2,6,7,8,9]),([33,514,20,136,320],false,[1,0,4,5,3,2,7,6,8,9])]
theorem norm_252_ok : norm_252.all nrowOK = true := by decide +kernel
def norm_264 : List NormalRow := [([33,514,68,24,384],false,[1,0,5,4,3,2,6,7,8,9]),([33,514,68,136,272],true,[5,4,1,0,7,6,2,3,8,9]),([33,514,68,264,144],false,[1,0,6,7,3,2,5,4,8,9]),([33,514,132,24,320],false,[1,0,5,4,3,2,7,6,8,9]),([33,514,132,72,272],true,[5,4,0,1,7,6,2,3,8,9]),([33,514,132,264,80],false,[1,0,6,7,3,2,4,5,8,9]),([33,514,260,72,144],false,[1,0,7,6,3,2,5,4,8,9]),([33,514,260,136,80],false,[1,0,7,6,3,2,4,5,8,9]),([65,6,24,288,640],false,[0,1,2,3,4,5,9,8,6,7]),([65,6,24,544,384],false,[0,1,2,3,4,5,9,8,7,6]),([65,6,40,272,640],false,[0,1,2,3,5,4,9,8,6,7]),([65,6,40,528,384],false,[0,1,2,3,5,4,9,8,7,6])]
theorem norm_264_ok : norm_264.all nrowOK = true := by decide +kernel
def norm_276 : List NormalRow := [([65,6,136,272,544],true,[4,5,6,7,1,0,9,8,2,3]),([65,6,136,528,288],true,[4,5,6,7,0,1,9,8,2,3]),([65,6,264,144,544],false,[0,1,2,3,7,6,9,8,4,5]),([65,6,264,528,160],false,[0,1,2,3,6,7,9,8,4,5]),([65,6,520,144,288],false,[0,1,2,3,7,6,9,8,5,4]),([65,6,520,272,160],false,[0,1,2,3,6,7,9,8,5,4]),([65,10,20,288,640],false,[0,1,3,2,4,5,9,8,6,7]),([65,10,20,544,384],false,[0,1,3,2,4,5,9,8,7,6]),([65,10,36,272,640],false,[0,1,3,2,5,4,9,8,6,7]),([65,10,36,528,384],false,[0,1,3,2,5,4,9,8,7,6]),([65,10,132,272,544],true,[4,5,7,6,1,0,9,8,2,3]),([65,10,132,528,288],true,[4,5,7,6,0,1,9,8,2,3])]
theorem norm_276_ok : norm_276.all nrowOK = true := by decide +kernel
def norm_288 : List NormalRow := [([65,10,260,144,544],false,[0,1,3,2,7,6,9,8,4,5]),([65,10,260,528,160],false,[0,1,3,2,6,7,9,8,4,5]),([65,10,516,144,288],false,[0,1,3,2,7,6,9,8,5,4]),([65,10,516,272,160],false,[0,1,3,2,6,7,9,8,5,4]),([65,18,36,264,640],false,[0,1,4,5,2,3,9,8,6,7]),([65,18,36,520,384],false,[0,1,4,5,2,3,9,8,7,6]),([65,18,132,264,544],false,[0,1,7,6,2,3,9,8,5,4]),([65,18,132,520,288],false,[0,1,7,6,2,3,9,8,4,5]),([65,18,260,40,640],false,[0,1,5,4,2,3,9,8,6,7]),([65,18,260,136,544],false,[0,1,6,7,2,3,9,8,5,4]),([65,18,260,520,160],true,[4,5,1,0,6,7,9,8,2,3]),([65,18,516,40,384],false,[0,1,5,4,2,3,9,8,7,6])]
theorem norm_288_ok : norm_288.all nrowOK = true := by decide +kernel
def norm_300 : List NormalRow := [([65,18,516,136,288],false,[0,1,6,7,2,3,9,8,4,5]),([65,18,516,264,160],true,[4,5,0,1,6,7,9,8,2,3]),([65,34,20,264,640],false,[0,1,4,5,3,2,9,8,6,7]),([65,34,20,520,384],false,[0,1,4,5,3,2,9,8,7,6]),([65,34,132,264,528],false,[0,1,7,6,3,2,9,8,5,4]),([65,34,132,520,272],false,[0,1,7,6,3,2,9,8,4,5]),([65,34,260,24,640],false,[0,1,5,4,3,2,9,8,6,7]),([65,34,260,136,528],false,[0,1,6,7,3,2,9,8,5,4]),([65,34,260,520,144],true,[4,5,1,0,7,6,9,8,2,3]),([65,34,516,24,384],false,[0,1,5,4,3,2,9,8,7,6]),([65,34,516,136,272],false,[0,1,6,7,3,2,9,8,4,5]),([65,34,516,264,144],true,[4,5,0,1,7,6,9,8,2,3])]
theorem norm_300_ok : norm_300.all nrowOK = true := by decide +kernel
def norm_312 : List NormalRow := [([65,130,20,264,544],true,[1,0,5,4,6,7,2,3,9,8]),([65,130,20,520,288],true,[1,0,5,4,6,7,2,3,8,9]),([65,130,36,264,528],true,[1,0,5,4,7,6,2,3,9,8]),([65,130,36,520,272],true,[1,0,5,4,7,6,2,3,8,9]),([65,130,260,24,544],true,[1,0,4,5,6,7,2,3,9,8]),([65,130,260,40,528],true,[1,0,4,5,7,6,2,3,9,8]),([65,130,516,24,288],true,[1,0,4,5,6,7,2,3,8,9]),([65,130,516,40,272],true,[1,0,4,5,7,6,2,3,8,9]),([65,258,20,40,640],true,[5,4,1,0,2,3,6,7,9,8]),([65,258,20,136,544],false,[1,0,5,4,6,7,2,3,9,8]),([65,258,20,520,160],false,[1,0,6,7,5,4,2,3,9,8]),([65,258,36,24,640],true,[5,4,0,1,2,3,6,7,9,8])]
theorem norm_312_ok : norm_312.all nrowOK = true := by decide +kernel
def norm_324 : List NormalRow := [([65,258,36,136,528],false,[1,0,5,4,7,6,2,3,9,8]),([65,258,36,520,144],false,[1,0,6,7,4,5,2,3,9,8]),([65,258,132,24,544],false,[1,0,4,5,6,7,2,3,9,8]),([65,258,132,40,528],false,[1,0,4,5,7,6,2,3,9,8]),([65,258,516,24,160],false,[1,0,7,6,5,4,2,3,9,8]),([65,258,516,40,144],false,[1,0,7,6,4,5,2,3,9,8]),([65,514,20,40,384],true,[5,4,1,0,2,3,6,7,8,9]),([65,514,20,136,288],false,[1,0,5,4,6,7,2,3,8,9]),([65,514,20,264,160],false,[1,0,6,7,5,4,2,3,8,9]),([65,514,36,24,384],true,[5,4,0,1,2,3,6,7,8,9]),([65,514,36,136,272],false,[1,0,5,4,7,6,2,3,8,9]),([65,514,36,264,144],false,[1,0,6,7,4,5,2,3,8,9])]
theorem norm_324_ok : norm_324.all nrowOK = true := by decide +kernel
def norm_336 : List NormalRow := [([65,514,132,24,288],false,[1,0,4,5,6,7,2,3,8,9]),([65,514,132,40,272],false,[1,0,4,5,7,6,2,3,8,9]),([65,514,260,24,160],false,[1,0,7,6,5,4,2,3,8,9]),([65,514,260,40,144],false,[1,0,7,6,4,5,2,3,8,9]),([129,6,24,288,576],false,[0,1,2,3,4,5,8,9,6,7]),([129,6,24,544,320],false,[0,1,2,3,4,5,8,9,7,6]),([129,6,40,272,576],false,[0,1,2,3,5,4,8,9,6,7]),([129,6,40,528,320],false,[0,1,2,3,5,4,8,9,7,6]),([129,6,72,272,544],true,[4,5,6,7,1,0,8,9,2,3]),([129,6,72,528,288],true,[4,5,6,7,0,1,8,9,2,3]),([129,6,264,80,544],false,[0,1,2,3,7,6,8,9,4,5]),([129,6,264,528,96],false,[0,1,2,3,6,7,8,9,4,5])]
theorem norm_336_ok : norm_336.all nrowOK = true := by decide +kernel
def norm_348 : List NormalRow := [([129,6,520,80,288],false,[0,1,2,3,7,6,8,9,5,4]),([129,6,520,272,96],false,[0,1,2,3,6,7,8,9,5,4]),([129,10,20,288,576],false,[0,1,3,2,4,5,8,9,6,7]),([129,10,20,544,320],false,[0,1,3,2,4,5,8,9,7,6]),([129,10,36,272,576],false,[0,1,3,2,5,4,8,9,6,7]),([129,10,36,528,320],false,[0,1,3,2,5,4,8,9,7,6]),([129,10,68,272,544],true,[4,5,7,6,1,0,8,9,2,3]),([129,10,68,528,288],true,[4,5,7,6,0,1,8,9,2,3]),([129,10,260,80,544],false,[0,1,3,2,7,6,8,9,4,5]),([129,10,260,528,96],false,[0,1,3,2,6,7,8,9,4,5]),([129,10,516,80,288],false,[0,1,3,2,7,6,8,9,5,4]),([129,10,516,272,96],false,[0,1,3,2,6,7,8,9,5,4])]
theorem norm_348_ok : norm_348.all nrowOK = true := by decide +kernel
def norm_360 : List NormalRow := [([129,18,36,264,576],false,[0,1,4,5,2,3,8,9,6,7]),([129,18,36,520,320],false,[0,1,4,5,2,3,8,9,7,6]),([129,18,68,264,544],false,[0,1,7,6,2,3,8,9,5,4]),([129,18,68,520,288],false,[0,1,7,6,2,3,8,9,4,5]),([129,18,260,40,576],false,[0,1,5,4,2,3,8,9,6,7]),([129,18,260,72,544],false,[0,1,6,7,2,3,8,9,5,4]),([129,18,260,520,96],true,[4,5,1,0,6,7,8,9,2,3]),([129,18,516,40,320],false,[0,1,5,4,2,3,8,9,7,6]),([129,18,516,72,288],false,[0,1,6,7,2,3,8,9,4,5]),([129,18,516,264,96],true,[4,5,0,1,6,7,8,9,2,3]),([129,34,20,264,576],false,[0,1,4,5,3,2,8,9,6,7]),([129,34,20,520,320],false,[0,1,4,5,3,2,8,9,7,6])]
theorem norm_360_ok : norm_360.all nrowOK = true := by decide +kernel
def norm_372 : List NormalRow := [([129,34,68,264,528],false,[0,1,7,6,3,2,8,9,5,4]),([129,34,68,520,272],false,[0,1,7,6,3,2,8,9,4,5]),([129,34,260,24,576],false,[0,1,5,4,3,2,8,9,6,7]),([129,34,260,72,528],false,[0,1,6,7,3,2,8,9,5,4]),([129,34,260,520,80],true,[4,5,1,0,7,6,8,9,2,3]),([129,34,516,24,320],false,[0,1,5,4,3,2,8,9,7,6]),([129,34,516,72,272],false,[0,1,6,7,3,2,8,9,4,5]),([129,34,516,264,80],true,[4,5,0,1,7,6,8,9,2,3]),([129,66,20,264,544],true,[0,1,5,4,6,7,2,3,9,8]),([129,66,20,520,288],true,[0,1,5,4,6,7,2,3,8,9]),([129,66,36,264,528],true,[0,1,5,4,7,6,2,3,9,8]),([129,66,36,520,272],true,[0,1,5,4,7,6,2,3,8,9])]
theorem norm_372_ok : norm_372.all nrowOK = true := by decide +kernel
def norm_384 : List NormalRow := [([129,66,260,24,544],true,[0,1,4,5,6,7,2,3,9,8]),([129,66,260,40,528],true,[0,1,4,5,7,6,2,3,9,8]),([129,66,516,24,288],true,[0,1,4,5,6,7,2,3,8,9]),([129,66,516,40,272],true,[0,1,4,5,7,6,2,3,8,9]),([129,258,20,40,576],true,[5,4,1,0,2,3,7,6,9,8]),([129,258,20,72,544],false,[1,0,5,4,6,7,3,2,9,8]),([129,258,20,520,96],false,[1,0,6,7,5,4,3,2,9,8]),([129,258,36,24,576],true,[5,4,0,1,2,3,7,6,9,8]),([129,258,36,72,528],false,[1,0,5,4,7,6,3,2,9,8]),([129,258,36,520,80],false,[1,0,6,7,4,5,3,2,9,8]),([129,258,68,24,544],false,[1,0,4,5,6,7,3,2,9,8]),([129,258,68,40,528],false,[1,0,4,5,7,6,3,2,9,8])]
theorem norm_384_ok : norm_384.all nrowOK = true := by decide +kernel
def norm_396 : List NormalRow := [([129,258,516,24,96],false,[1,0,7,6,5,4,3,2,9,8]),([129,258,516,40,80],false,[1,0,7,6,4,5,3,2,9,8]),([129,514,20,40,320],true,[5,4,1,0,2,3,7,6,8,9]),([129,514,20,72,288],false,[1,0,5,4,6,7,3,2,8,9]),([129,514,20,264,96],false,[1,0,6,7,5,4,3,2,8,9]),([129,514,36,24,320],true,[5,4,0,1,2,3,7,6,8,9]),([129,514,36,72,272],false,[1,0,5,4,7,6,3,2,8,9]),([129,514,36,264,80],false,[1,0,6,7,4,5,3,2,8,9]),([129,514,68,24,288],false,[1,0,4,5,6,7,3,2,8,9]),([129,514,68,40,272],false,[1,0,4,5,7,6,3,2,8,9]),([129,514,260,24,96],false,[1,0,7,6,5,4,3,2,8,9]),([129,514,260,40,80],false,[1,0,7,6,4,5,3,2,8,9])]
theorem norm_396_ok : norm_396.all nrowOK = true := by decide +kernel
def norm_408 : List NormalRow := [([257,6,24,96,640],false,[0,1,2,3,4,5,6,7,9,8]),([257,6,24,160,576],false,[0,1,2,3,4,5,7,6,9,8]),([257,6,40,80,640],false,[0,1,2,3,5,4,6,7,9,8]),([257,6,40,144,576],false,[0,1,2,3,5,4,7,6,9,8]),([257,6,72,144,544],false,[0,1,2,3,6,7,4,5,9,8]),([257,6,72,528,160],false,[0,1,2,3,7,6,4,5,9,8]),([257,6,136,80,544],false,[0,1,2,3,6,7,5,4,9,8]),([257,6,136,528,96],false,[0,1,2,3,7,6,5,4,9,8]),([257,6,520,80,160],true,[4,5,6,7,1,0,2,3,9,8]),([257,6,520,144,96],true,[4,5,6,7,0,1,2,3,9,8]),([257,10,20,96,640],false,[0,1,3,2,4,5,6,7,9,8]),([257,10,20,160,576],false,[0,1,3,2,4,5,7,6,9,8])]
theorem norm_408_ok : norm_408.all nrowOK = true := by decide +kernel
def norm_420 : List NormalRow := [([257,10,36,80,640],false,[0,1,3,2,5,4,6,7,9,8]),([257,10,36,144,576],false,[0,1,3,2,5,4,7,6,9,8]),([257,10,68,144,544],false,[0,1,3,2,6,7,4,5,9,8]),([257,10,68,528,160],false,[0,1,3,2,7,6,4,5,9,8]),([257,10,132,80,544],false,[0,1,3,2,6,7,5,4,9,8]),([257,10,132,528,96],false,[0,1,3,2,7,6,5,4,9,8]),([257,10,516,80,160],true,[4,5,7,6,1,0,2,3,9,8]),([257,10,516,144,96],true,[4,5,7,6,0,1,2,3,9,8]),([257,18,36,72,640],false,[0,1,4,5,2,3,6,7,9,8]),([257,18,36,136,576],false,[0,1,4,5,2,3,7,6,9,8]),([257,18,68,40,640],false,[0,1,5,4,2,3,6,7,9,8]),([257,18,68,136,544],true,[4,5,1,0,6,7,2,3,9,8])]
theorem norm_420_ok : norm_420.all nrowOK = true := by decide +kernel
def norm_432 : List NormalRow := [([257,18,68,520,160],false,[0,1,6,7,2,3,5,4,9,8]),([257,18,132,40,576],false,[0,1,5,4,2,3,7,6,9,8]),([257,18,132,72,544],true,[4,5,0,1,6,7,2,3,9,8]),([257,18,132,520,96],false,[0,1,6,7,2,3,4,5,9,8]),([257,18,516,72,160],false,[0,1,7,6,2,3,5,4,9,8]),([257,18,516,136,96],false,[0,1,7,6,2,3,4,5,9,8]),([257,34,20,72,640],false,[0,1,4,5,3,2,6,7,9,8]),([257,34,20,136,576],false,[0,1,4,5,3,2,7,6,9,8]),([257,34,68,24,640],false,[0,1,5,4,3,2,6,7,9,8]),([257,34,68,136,528],true,[4,5,1,0,7,6,2,3,9,8]),([257,34,68,520,144],false,[0,1,6,7,3,2,5,4,9,8]),([257,34,132,24,576],false,[0,1,5,4,3,2,7,6,9,8])]
theorem norm_432_ok : norm_432.all nrowOK = true := by decide +kernel
def norm_444 : List NormalRow := [([257,34,132,72,528],true,[4,5,0,1,7,6,2,3,9,8]),([257,34,132,520,80],false,[0,1,6,7,3,2,4,5,9,8]),([257,34,516,72,144],false,[0,1,7,6,3,2,5,4,9,8]),([257,34,516,136,80],false,[0,1,7,6,3,2,4,5,9,8]),([257,66,20,40,640],true,[4,5,1,0,2,3,6,7,9,8]),([257,66,20,136,544],false,[0,1,5,4,6,7,2,3,9,8]),([257,66,20,520,160],false,[0,1,6,7,5,4,2,3,9,8]),([257,66,36,24,640],true,[4,5,0,1,2,3,6,7,9,8]),([257,66,36,136,528],false,[0,1,5,4,7,6,2,3,9,8]),([257,66,36,520,144],false,[0,1,6,7,4,5,2,3,9,8]),([257,66,132,24,544],false,[0,1,4,5,6,7,2,3,9,8]),([257,66,132,40,528],false,[0,1,4,5,7,6,2,3,9,8])]
theorem norm_444_ok : norm_444.all nrowOK = true := by decide +kernel
def norm_456 : List NormalRow := [([257,66,516,24,160],false,[0,1,7,6,5,4,2,3,9,8]),([257,66,516,40,144],false,[0,1,7,6,4,5,2,3,9,8]),([257,130,20,40,576],true,[4,5,1,0,2,3,7,6,9,8]),([257,130,20,72,544],false,[0,1,5,4,6,7,3,2,9,8]),([257,130,20,520,96],false,[0,1,6,7,5,4,3,2,9,8]),([257,130,36,24,576],true,[4,5,0,1,2,3,7,6,9,8]),([257,130,36,72,528],false,[0,1,5,4,7,6,3,2,9,8]),([257,130,36,520,80],false,[0,1,6,7,4,5,3,2,9,8]),([257,130,68,24,544],false,[0,1,4,5,6,7,3,2,9,8]),([257,130,68,40,528],false,[0,1,4,5,7,6,3,2,9,8]),([257,130,516,24,96],false,[0,1,7,6,5,4,3,2,9,8]),([257,130,516,40,80],false,[0,1,7,6,4,5,3,2,9,8])]
theorem norm_456_ok : norm_456.all nrowOK = true := by decide +kernel
def norm_468 : List NormalRow := [([257,514,20,72,160],true,[1,0,5,4,6,7,9,8,2,3]),([257,514,20,136,96],true,[1,0,5,4,6,7,8,9,2,3]),([257,514,36,72,144],true,[1,0,5,4,7,6,9,8,2,3]),([257,514,36,136,80],true,[1,0,5,4,7,6,8,9,2,3]),([257,514,68,24,160],true,[1,0,4,5,6,7,9,8,2,3]),([257,514,68,40,144],true,[1,0,4,5,7,6,9,8,2,3]),([257,514,132,24,96],true,[1,0,4,5,6,7,8,9,2,3]),([257,514,132,40,80],true,[1,0,4,5,7,6,8,9,2,3]),([513,6,24,96,384],false,[0,1,2,3,4,5,6,7,8,9]),([513,6,24,160,320],false,[0,1,2,3,4,5,7,6,8,9]),([513,6,40,80,384],false,[0,1,2,3,5,4,6,7,8,9]),([513,6,40,144,320],false,[0,1,2,3,5,4,7,6,8,9])]
theorem norm_468_ok : norm_468.all nrowOK = true := by decide +kernel
def norm_480 : List NormalRow := [([513,6,72,144,288],false,[0,1,2,3,6,7,4,5,8,9]),([513,6,72,272,160],false,[0,1,2,3,7,6,4,5,8,9]),([513,6,136,80,288],false,[0,1,2,3,6,7,5,4,8,9]),([513,6,136,272,96],false,[0,1,2,3,7,6,5,4,8,9]),([513,6,264,80,160],true,[4,5,6,7,1,0,2,3,8,9]),([513,6,264,144,96],true,[4,5,6,7,0,1,2,3,8,9]),([513,10,20,96,384],false,[0,1,3,2,4,5,6,7,8,9]),([513,10,20,160,320],false,[0,1,3,2,4,5,7,6,8,9]),([513,10,36,80,384],false,[0,1,3,2,5,4,6,7,8,9]),([513,10,36,144,320],false,[0,1,3,2,5,4,7,6,8,9]),([513,10,68,144,288],false,[0,1,3,2,6,7,4,5,8,9]),([513,10,68,272,160],false,[0,1,3,2,7,6,4,5,8,9])]
theorem norm_480_ok : norm_480.all nrowOK = true := by decide +kernel
def norm_492 : List NormalRow := [([513,10,132,80,288],false,[0,1,3,2,6,7,5,4,8,9]),([513,10,132,272,96],false,[0,1,3,2,7,6,5,4,8,9]),([513,10,260,80,160],true,[4,5,7,6,1,0,2,3,8,9]),([513,10,260,144,96],true,[4,5,7,6,0,1,2,3,8,9]),([513,18,36,72,384],false,[0,1,4,5,2,3,6,7,8,9]),([513,18,36,136,320],false,[0,1,4,5,2,3,7,6,8,9]),([513,18,68,40,384],false,[0,1,5,4,2,3,6,7,8,9]),([513,18,68,136,288],true,[4,5,1,0,6,7,2,3,8,9]),([513,18,68,264,160],false,[0,1,6,7,2,3,5,4,8,9]),([513,18,132,40,320],false,[0,1,5,4,2,3,7,6,8,9]),([513,18,132,72,288],true,[4,5,0,1,6,7,2,3,8,9]),([513,18,132,264,96],false,[0,1,6,7,2,3,4,5,8,9])]
theorem norm_492_ok : norm_492.all nrowOK = true := by decide +kernel
def norm_504 : List NormalRow := [([513,18,260,72,160],false,[0,1,7,6,2,3,5,4,8,9]),([513,18,260,136,96],false,[0,1,7,6,2,3,4,5,8,9]),([513,34,20,72,384],false,[0,1,4,5,3,2,6,7,8,9]),([513,34,20,136,320],false,[0,1,4,5,3,2,7,6,8,9]),([513,34,68,24,384],false,[0,1,5,4,3,2,6,7,8,9]),([513,34,68,136,272],true,[4,5,1,0,7,6,2,3,8,9]),([513,34,68,264,144],false,[0,1,6,7,3,2,5,4,8,9]),([513,34,132,24,320],false,[0,1,5,4,3,2,7,6,8,9]),([513,34,132,72,272],true,[4,5,0,1,7,6,2,3,8,9]),([513,34,132,264,80],false,[0,1,6,7,3,2,4,5,8,9]),([513,34,260,72,144],false,[0,1,7,6,3,2,5,4,8,9]),([513,34,260,136,80],false,[0,1,7,6,3,2,4,5,8,9])]
theorem norm_504_ok : norm_504.all nrowOK = true := by decide +kernel
def norm_516 : List NormalRow := [([513,66,20,40,384],true,[4,5,1,0,2,3,6,7,8,9]),([513,66,20,136,288],false,[0,1,5,4,6,7,2,3,8,9]),([513,66,20,264,160],false,[0,1,6,7,5,4,2,3,8,9]),([513,66,36,24,384],true,[4,5,0,1,2,3,6,7,8,9]),([513,66,36,136,272],false,[0,1,5,4,7,6,2,3,8,9]),([513,66,36,264,144],false,[0,1,6,7,4,5,2,3,8,9]),([513,66,132,24,288],false,[0,1,4,5,6,7,2,3,8,9]),([513,66,132,40,272],false,[0,1,4,5,7,6,2,3,8,9]),([513,66,260,24,160],false,[0,1,7,6,5,4,2,3,8,9]),([513,66,260,40,144],false,[0,1,7,6,4,5,2,3,8,9]),([513,130,20,40,320],true,[4,5,1,0,2,3,7,6,8,9]),([513,130,20,72,288],false,[0,1,5,4,6,7,3,2,8,9])]
theorem norm_516_ok : norm_516.all nrowOK = true := by decide +kernel
def norm_528 : List NormalRow := [([513,130,20,264,96],false,[0,1,6,7,5,4,3,2,8,9]),([513,130,36,24,320],true,[4,5,0,1,2,3,7,6,8,9]),([513,130,36,72,272],false,[0,1,5,4,7,6,3,2,8,9]),([513,130,36,264,80],false,[0,1,6,7,4,5,3,2,8,9]),([513,130,68,24,288],false,[0,1,4,5,6,7,3,2,8,9]),([513,130,68,40,272],false,[0,1,4,5,7,6,3,2,8,9]),([513,130,260,24,96],false,[0,1,7,6,5,4,3,2,8,9]),([513,130,260,40,80],false,[0,1,7,6,4,5,3,2,8,9]),([513,258,20,72,160],true,[0,1,5,4,6,7,9,8,2,3]),([513,258,20,136,96],true,[0,1,5,4,6,7,8,9,2,3]),([513,258,36,72,144],true,[0,1,5,4,7,6,9,8,2,3]),([513,258,36,136,80],true,[0,1,5,4,7,6,8,9,2,3])]
theorem norm_528_ok : norm_528.all nrowOK = true := by decide +kernel
def norm_540 : List NormalRow := [([513,258,68,24,160],true,[0,1,4,5,6,7,9,8,2,3]),([513,258,68,40,144],true,[0,1,4,5,7,6,9,8,2,3]),([513,258,132,24,96],true,[0,1,4,5,6,7,8,9,2,3]),([513,258,132,40,80],true,[0,1,4,5,7,6,8,9,2,3])]
theorem norm_540_ok : norm_540.all nrowOK = true := by decide +kernel
def normAll : List NormalRow := norm_0 ++ norm_12 ++ norm_24 ++ norm_36 ++ norm_48 ++ norm_60 ++ norm_72 ++ norm_84 ++ norm_96 ++ norm_108 ++ norm_120 ++ norm_132 ++ norm_144 ++ norm_156 ++ norm_168 ++ norm_180 ++ norm_192 ++ norm_204 ++ norm_216 ++ norm_228 ++ norm_240 ++ norm_252 ++ norm_264 ++ norm_276 ++ norm_288 ++ norm_300 ++ norm_312 ++ norm_324 ++ norm_336 ++ norm_348 ++ norm_360 ++ norm_372 ++ norm_384 ++ norm_396 ++ norm_408 ++ norm_420 ++ norm_432 ++ norm_444 ++ norm_456 ++ norm_468 ++ norm_480 ++ norm_492 ++ norm_504 ++ norm_516 ++ norm_528 ++ norm_540
theorem normCoverage : normAll.map Prod.fst = eligibleB := by decide +kernel
theorem normAllOK : normAll.all nrowOK = true := by
  simp only [normAll, List.all_append, norm_0_ok,norm_12_ok,norm_24_ok,norm_36_ok,norm_48_ok,norm_60_ok,norm_72_ok,norm_84_ok,norm_96_ok,norm_108_ok,norm_120_ok,norm_132_ok,norm_144_ok,norm_156_ok,norm_168_ok,norm_180_ok,norm_192_ok,norm_204_ok,norm_216_ok,norm_228_ok,norm_240_ok,norm_252_ok,norm_264_ok,norm_276_ok,norm_288_ok,norm_300_ok,norm_312_ok,norm_324_ok,norm_336_ok,norm_348_ok,norm_360_ok,norm_372_ok,norm_384_ok,norm_396_ok,norm_408_ok,norm_420_ok,norm_432_ok,norm_444_ok,norm_456_ok,norm_468_ok,norm_480_ok,norm_492_ok,norm_504_ok,norm_516_ok,norm_528_ok,norm_540_ok, Bool.and_self]
theorem all_B_normalize : ∀ B ∈ eligibleB, ∃ P t, normOK B P t = true := by
  intro B hB
  rw [← normCoverage, List.mem_map] at hB
  obtain ⟨⟨X,t,P⟩,hx,rfl⟩ := hB
  exact ⟨P,t,List.all_eq_true.mp normAllOK _ hx⟩
#print axioms all_B_normalize
def normAP (X P : List Nat) := permOK P && sameSet (X.map (remask P)) a
def anrowOK (t : List Nat × List Nat) := normAP t.1 t.2
def firstBranch (j : Nat) := (matchings 4 ((List.range' 1 9).erase j)).map fun s => (1+2^j)::s
def ar_1_0 : List (List Nat × List Nat) := [([3,12,48,192,768],[0,1,2,3,4,5,6,7,8,9]),([3,12,48,320,640],[0,1,2,3,4,5,6,8,7,9]),([3,12,48,576,384],[0,1,2,3,4,5,6,8,9,7]),([3,12,80,160,768],[0,1,2,3,4,6,5,7,8,9]),([3,12,80,288,640],[0,1,2,3,4,6,5,8,7,9]),([3,12,80,544,384],[0,1,2,3,4,6,5,8,9,7]),([3,12,144,96,768],[0,1,2,3,4,6,7,5,8,9]),([3,12,144,288,576],[0,1,2,3,4,6,8,5,7,9]),([3,12,144,544,320],[0,1,2,3,4,6,8,5,9,7]),([3,12,272,96,640],[0,1,2,3,4,6,7,8,5,9])]
theorem ar_1_0_ok : ar_1_0.all anrowOK = true := by decide +kernel
def ar_1_10 : List (List Nat × List Nat) := [([3,12,272,160,576],[0,1,2,3,4,6,8,7,5,9]),([3,12,272,544,192],[0,1,2,3,4,6,8,9,5,7]),([3,12,528,96,384],[0,1,2,3,4,6,7,8,9,5]),([3,12,528,160,320],[0,1,2,3,4,6,8,7,9,5]),([3,12,528,288,192],[0,1,2,3,4,6,8,9,7,5]),([3,20,40,192,768],[0,1,2,4,3,5,6,7,8,9]),([3,20,40,320,640],[0,1,2,4,3,5,6,8,7,9]),([3,20,40,576,384],[0,1,2,4,3,5,6,8,9,7]),([3,20,72,160,768],[0,1,2,4,3,6,5,7,8,9]),([3,20,72,288,640],[0,1,2,4,3,6,5,8,7,9])]
theorem ar_1_10_ok : ar_1_10.all anrowOK = true := by decide +kernel
def ar_1_20 : List (List Nat × List Nat) := [([3,20,72,544,384],[0,1,2,4,3,6,5,8,9,7]),([3,20,136,96,768],[0,1,2,4,3,6,7,5,8,9]),([3,20,136,288,576],[0,1,2,4,3,6,8,5,7,9]),([3,20,136,544,320],[0,1,2,4,3,6,8,5,9,7]),([3,20,264,96,640],[0,1,2,4,3,6,7,8,5,9]),([3,20,264,160,576],[0,1,2,4,3,6,8,7,5,9]),([3,20,264,544,192],[0,1,2,4,3,6,8,9,5,7]),([3,20,520,96,384],[0,1,2,4,3,6,7,8,9,5]),([3,20,520,160,320],[0,1,2,4,3,6,8,7,9,5]),([3,20,520,288,192],[0,1,2,4,3,6,8,9,7,5])]
theorem ar_1_20_ok : ar_1_20.all anrowOK = true := by decide +kernel
def ar_1_30 : List (List Nat × List Nat) := [([3,36,24,192,768],[0,1,2,4,5,3,6,7,8,9]),([3,36,24,320,640],[0,1,2,4,5,3,6,8,7,9]),([3,36,24,576,384],[0,1,2,4,5,3,6,8,9,7]),([3,36,72,144,768],[0,1,2,4,6,3,5,7,8,9]),([3,36,72,272,640],[0,1,2,4,6,3,5,8,7,9]),([3,36,72,528,384],[0,1,2,4,6,3,5,8,9,7]),([3,36,136,80,768],[0,1,2,4,6,3,7,5,8,9]),([3,36,136,272,576],[0,1,2,4,6,3,8,5,7,9]),([3,36,136,528,320],[0,1,2,4,6,3,8,5,9,7]),([3,36,264,80,640],[0,1,2,4,6,3,7,8,5,9])]
theorem ar_1_30_ok : ar_1_30.all anrowOK = true := by decide +kernel
def ar_1_40 : List (List Nat × List Nat) := [([3,36,264,144,576],[0,1,2,4,6,3,8,7,5,9]),([3,36,264,528,192],[0,1,2,4,6,3,8,9,5,7]),([3,36,520,80,384],[0,1,2,4,6,3,7,8,9,5]),([3,36,520,144,320],[0,1,2,4,6,3,8,7,9,5]),([3,36,520,272,192],[0,1,2,4,6,3,8,9,7,5]),([3,68,24,160,768],[0,1,2,4,5,6,3,7,8,9]),([3,68,24,288,640],[0,1,2,4,5,6,3,8,7,9]),([3,68,24,544,384],[0,1,2,4,5,6,3,8,9,7]),([3,68,40,144,768],[0,1,2,4,6,5,3,7,8,9]),([3,68,40,272,640],[0,1,2,4,6,5,3,8,7,9])]
theorem ar_1_40_ok : ar_1_40.all anrowOK = true := by decide +kernel
def ar_1_50 : List (List Nat × List Nat) := [([3,68,40,528,384],[0,1,2,4,6,5,3,8,9,7]),([3,68,136,48,768],[0,1,2,4,6,7,3,5,8,9]),([3,68,136,272,544],[0,1,2,4,6,8,3,5,7,9]),([3,68,136,528,288],[0,1,2,4,6,8,3,5,9,7]),([3,68,264,48,640],[0,1,2,4,6,7,3,8,5,9]),([3,68,264,144,544],[0,1,2,4,6,8,3,7,5,9]),([3,68,264,528,160],[0,1,2,4,6,8,3,9,5,7]),([3,68,520,48,384],[0,1,2,4,6,7,3,8,9,5]),([3,68,520,144,288],[0,1,2,4,6,8,3,7,9,5]),([3,68,520,272,160],[0,1,2,4,6,8,3,9,7,5])]
theorem ar_1_50_ok : ar_1_50.all anrowOK = true := by decide +kernel
def ar_1_60 : List (List Nat × List Nat) := [([3,132,24,96,768],[0,1,2,4,5,6,7,3,8,9]),([3,132,24,288,576],[0,1,2,4,5,6,8,3,7,9]),([3,132,24,544,320],[0,1,2,4,5,6,8,3,9,7]),([3,132,40,80,768],[0,1,2,4,6,5,7,3,8,9]),([3,132,40,272,576],[0,1,2,4,6,5,8,3,7,9]),([3,132,40,528,320],[0,1,2,4,6,5,8,3,9,7]),([3,132,72,48,768],[0,1,2,4,6,7,5,3,8,9]),([3,132,72,272,544],[0,1,2,4,6,8,5,3,7,9]),([3,132,72,528,288],[0,1,2,4,6,8,5,3,9,7]),([3,132,264,48,576],[0,1,2,4,6,7,8,3,5,9])]
theorem ar_1_60_ok : ar_1_60.all anrowOK = true := by decide +kernel
def ar_1_70 : List (List Nat × List Nat) := [([3,132,264,80,544],[0,1,2,4,6,8,7,3,5,9]),([3,132,264,528,96],[0,1,2,4,6,8,9,3,5,7]),([3,132,520,48,320],[0,1,2,4,6,7,8,3,9,5]),([3,132,520,80,288],[0,1,2,4,6,8,7,3,9,5]),([3,132,520,272,96],[0,1,2,4,6,8,9,3,7,5]),([3,260,24,96,640],[0,1,2,4,5,6,7,8,3,9]),([3,260,24,160,576],[0,1,2,4,5,6,8,7,3,9]),([3,260,24,544,192],[0,1,2,4,5,6,8,9,3,7]),([3,260,40,80,640],[0,1,2,4,6,5,7,8,3,9]),([3,260,40,144,576],[0,1,2,4,6,5,8,7,3,9])]
theorem ar_1_70_ok : ar_1_70.all anrowOK = true := by decide +kernel
def ar_1_80 : List (List Nat × List Nat) := [([3,260,40,528,192],[0,1,2,4,6,5,8,9,3,7]),([3,260,72,48,640],[0,1,2,4,6,7,5,8,3,9]),([3,260,72,144,544],[0,1,2,4,6,8,5,7,3,9]),([3,260,72,528,160],[0,1,2,4,6,8,5,9,3,7]),([3,260,136,48,576],[0,1,2,4,6,7,8,5,3,9]),([3,260,136,80,544],[0,1,2,4,6,8,7,5,3,9]),([3,260,136,528,96],[0,1,2,4,6,8,9,5,3,7]),([3,260,520,48,192],[0,1,2,4,6,7,8,9,3,5]),([3,260,520,80,160],[0,1,2,4,6,8,7,9,3,5]),([3,260,520,144,96],[0,1,2,4,6,8,9,7,3,5])]
theorem ar_1_80_ok : ar_1_80.all anrowOK = true := by decide +kernel
def ar_1_90 : List (List Nat × List Nat) := [([3,516,24,96,384],[0,1,2,4,5,6,7,8,9,3]),([3,516,24,160,320],[0,1,2,4,5,6,8,7,9,3]),([3,516,24,288,192],[0,1,2,4,5,6,8,9,7,3]),([3,516,40,80,384],[0,1,2,4,6,5,7,8,9,3]),([3,516,40,144,320],[0,1,2,4,6,5,8,7,9,3]),([3,516,40,272,192],[0,1,2,4,6,5,8,9,7,3]),([3,516,72,48,384],[0,1,2,4,6,7,5,8,9,3]),([3,516,72,144,288],[0,1,2,4,6,8,5,7,9,3]),([3,516,72,272,160],[0,1,2,4,6,8,5,9,7,3]),([3,516,136,48,320],[0,1,2,4,6,7,8,5,9,3])]
theorem ar_1_90_ok : ar_1_90.all anrowOK = true := by decide +kernel
def ar_1_100 : List (List Nat × List Nat) := [([3,516,136,80,288],[0,1,2,4,6,8,7,5,9,3]),([3,516,136,272,96],[0,1,2,4,6,8,9,5,7,3]),([3,516,264,48,192],[0,1,2,4,6,7,8,9,5,3]),([3,516,264,80,160],[0,1,2,4,6,8,7,9,5,3]),([3,516,264,144,96],[0,1,2,4,6,8,9,7,5,3])]
theorem ar_1_100_ok : ar_1_100.all anrowOK = true := by decide +kernel
def al_1 := ar_1_0 ++ ar_1_10 ++ ar_1_20 ++ ar_1_30 ++ ar_1_40 ++ ar_1_50 ++ ar_1_60 ++ ar_1_70 ++ ar_1_80 ++ ar_1_90 ++ ar_1_100
theorem al_1_cover : al_1.map Prod.fst = firstBranch 1 := by decide +kernel
theorem al_1_ok : al_1.all anrowOK = true := by simp only [al_1,List.all_append,Bool.and_self,ar_1_0_ok,ar_1_10_ok,ar_1_20_ok,ar_1_30_ok,ar_1_40_ok,ar_1_50_ok,ar_1_60_ok,ar_1_70_ok,ar_1_80_ok,ar_1_90_ok,ar_1_100_ok]
def ar_2_0 : List (List Nat × List Nat) := [([5,10,48,192,768],[0,2,1,3,4,5,6,7,8,9]),([5,10,48,320,640],[0,2,1,3,4,5,6,8,7,9]),([5,10,48,576,384],[0,2,1,3,4,5,6,8,9,7]),([5,10,80,160,768],[0,2,1,3,4,6,5,7,8,9]),([5,10,80,288,640],[0,2,1,3,4,6,5,8,7,9]),([5,10,80,544,384],[0,2,1,3,4,6,5,8,9,7]),([5,10,144,96,768],[0,2,1,3,4,6,7,5,8,9]),([5,10,144,288,576],[0,2,1,3,4,6,8,5,7,9]),([5,10,144,544,320],[0,2,1,3,4,6,8,5,9,7]),([5,10,272,96,640],[0,2,1,3,4,6,7,8,5,9])]
theorem ar_2_0_ok : ar_2_0.all anrowOK = true := by decide +kernel
def ar_2_10 : List (List Nat × List Nat) := [([5,10,272,160,576],[0,2,1,3,4,6,8,7,5,9]),([5,10,272,544,192],[0,2,1,3,4,6,8,9,5,7]),([5,10,528,96,384],[0,2,1,3,4,6,7,8,9,5]),([5,10,528,160,320],[0,2,1,3,4,6,8,7,9,5]),([5,10,528,288,192],[0,2,1,3,4,6,8,9,7,5]),([5,18,40,192,768],[0,2,1,4,3,5,6,7,8,9]),([5,18,40,320,640],[0,2,1,4,3,5,6,8,7,9]),([5,18,40,576,384],[0,2,1,4,3,5,6,8,9,7]),([5,18,72,160,768],[0,2,1,4,3,6,5,7,8,9]),([5,18,72,288,640],[0,2,1,4,3,6,5,8,7,9])]
theorem ar_2_10_ok : ar_2_10.all anrowOK = true := by decide +kernel
def ar_2_20 : List (List Nat × List Nat) := [([5,18,72,544,384],[0,2,1,4,3,6,5,8,9,7]),([5,18,136,96,768],[0,2,1,4,3,6,7,5,8,9]),([5,18,136,288,576],[0,2,1,4,3,6,8,5,7,9]),([5,18,136,544,320],[0,2,1,4,3,6,8,5,9,7]),([5,18,264,96,640],[0,2,1,4,3,6,7,8,5,9]),([5,18,264,160,576],[0,2,1,4,3,6,8,7,5,9]),([5,18,264,544,192],[0,2,1,4,3,6,8,9,5,7]),([5,18,520,96,384],[0,2,1,4,3,6,7,8,9,5]),([5,18,520,160,320],[0,2,1,4,3,6,8,7,9,5]),([5,18,520,288,192],[0,2,1,4,3,6,8,9,7,5])]
theorem ar_2_20_ok : ar_2_20.all anrowOK = true := by decide +kernel
def ar_2_30 : List (List Nat × List Nat) := [([5,34,24,192,768],[0,2,1,4,5,3,6,7,8,9]),([5,34,24,320,640],[0,2,1,4,5,3,6,8,7,9]),([5,34,24,576,384],[0,2,1,4,5,3,6,8,9,7]),([5,34,72,144,768],[0,2,1,4,6,3,5,7,8,9]),([5,34,72,272,640],[0,2,1,4,6,3,5,8,7,9]),([5,34,72,528,384],[0,2,1,4,6,3,5,8,9,7]),([5,34,136,80,768],[0,2,1,4,6,3,7,5,8,9]),([5,34,136,272,576],[0,2,1,4,6,3,8,5,7,9]),([5,34,136,528,320],[0,2,1,4,6,3,8,5,9,7]),([5,34,264,80,640],[0,2,1,4,6,3,7,8,5,9])]
theorem ar_2_30_ok : ar_2_30.all anrowOK = true := by decide +kernel
def ar_2_40 : List (List Nat × List Nat) := [([5,34,264,144,576],[0,2,1,4,6,3,8,7,5,9]),([5,34,264,528,192],[0,2,1,4,6,3,8,9,5,7]),([5,34,520,80,384],[0,2,1,4,6,3,7,8,9,5]),([5,34,520,144,320],[0,2,1,4,6,3,8,7,9,5]),([5,34,520,272,192],[0,2,1,4,6,3,8,9,7,5]),([5,66,24,160,768],[0,2,1,4,5,6,3,7,8,9]),([5,66,24,288,640],[0,2,1,4,5,6,3,8,7,9]),([5,66,24,544,384],[0,2,1,4,5,6,3,8,9,7]),([5,66,40,144,768],[0,2,1,4,6,5,3,7,8,9]),([5,66,40,272,640],[0,2,1,4,6,5,3,8,7,9])]
theorem ar_2_40_ok : ar_2_40.all anrowOK = true := by decide +kernel
def ar_2_50 : List (List Nat × List Nat) := [([5,66,40,528,384],[0,2,1,4,6,5,3,8,9,7]),([5,66,136,48,768],[0,2,1,4,6,7,3,5,8,9]),([5,66,136,272,544],[0,2,1,4,6,8,3,5,7,9]),([5,66,136,528,288],[0,2,1,4,6,8,3,5,9,7]),([5,66,264,48,640],[0,2,1,4,6,7,3,8,5,9]),([5,66,264,144,544],[0,2,1,4,6,8,3,7,5,9]),([5,66,264,528,160],[0,2,1,4,6,8,3,9,5,7]),([5,66,520,48,384],[0,2,1,4,6,7,3,8,9,5]),([5,66,520,144,288],[0,2,1,4,6,8,3,7,9,5]),([5,66,520,272,160],[0,2,1,4,6,8,3,9,7,5])]
theorem ar_2_50_ok : ar_2_50.all anrowOK = true := by decide +kernel
def ar_2_60 : List (List Nat × List Nat) := [([5,130,24,96,768],[0,2,1,4,5,6,7,3,8,9]),([5,130,24,288,576],[0,2,1,4,5,6,8,3,7,9]),([5,130,24,544,320],[0,2,1,4,5,6,8,3,9,7]),([5,130,40,80,768],[0,2,1,4,6,5,7,3,8,9]),([5,130,40,272,576],[0,2,1,4,6,5,8,3,7,9]),([5,130,40,528,320],[0,2,1,4,6,5,8,3,9,7]),([5,130,72,48,768],[0,2,1,4,6,7,5,3,8,9]),([5,130,72,272,544],[0,2,1,4,6,8,5,3,7,9]),([5,130,72,528,288],[0,2,1,4,6,8,5,3,9,7]),([5,130,264,48,576],[0,2,1,4,6,7,8,3,5,9])]
theorem ar_2_60_ok : ar_2_60.all anrowOK = true := by decide +kernel
def ar_2_70 : List (List Nat × List Nat) := [([5,130,264,80,544],[0,2,1,4,6,8,7,3,5,9]),([5,130,264,528,96],[0,2,1,4,6,8,9,3,5,7]),([5,130,520,48,320],[0,2,1,4,6,7,8,3,9,5]),([5,130,520,80,288],[0,2,1,4,6,8,7,3,9,5]),([5,130,520,272,96],[0,2,1,4,6,8,9,3,7,5]),([5,258,24,96,640],[0,2,1,4,5,6,7,8,3,9]),([5,258,24,160,576],[0,2,1,4,5,6,8,7,3,9]),([5,258,24,544,192],[0,2,1,4,5,6,8,9,3,7]),([5,258,40,80,640],[0,2,1,4,6,5,7,8,3,9]),([5,258,40,144,576],[0,2,1,4,6,5,8,7,3,9])]
theorem ar_2_70_ok : ar_2_70.all anrowOK = true := by decide +kernel
def ar_2_80 : List (List Nat × List Nat) := [([5,258,40,528,192],[0,2,1,4,6,5,8,9,3,7]),([5,258,72,48,640],[0,2,1,4,6,7,5,8,3,9]),([5,258,72,144,544],[0,2,1,4,6,8,5,7,3,9]),([5,258,72,528,160],[0,2,1,4,6,8,5,9,3,7]),([5,258,136,48,576],[0,2,1,4,6,7,8,5,3,9]),([5,258,136,80,544],[0,2,1,4,6,8,7,5,3,9]),([5,258,136,528,96],[0,2,1,4,6,8,9,5,3,7]),([5,258,520,48,192],[0,2,1,4,6,7,8,9,3,5]),([5,258,520,80,160],[0,2,1,4,6,8,7,9,3,5]),([5,258,520,144,96],[0,2,1,4,6,8,9,7,3,5])]
theorem ar_2_80_ok : ar_2_80.all anrowOK = true := by decide +kernel
def ar_2_90 : List (List Nat × List Nat) := [([5,514,24,96,384],[0,2,1,4,5,6,7,8,9,3]),([5,514,24,160,320],[0,2,1,4,5,6,8,7,9,3]),([5,514,24,288,192],[0,2,1,4,5,6,8,9,7,3]),([5,514,40,80,384],[0,2,1,4,6,5,7,8,9,3]),([5,514,40,144,320],[0,2,1,4,6,5,8,7,9,3]),([5,514,40,272,192],[0,2,1,4,6,5,8,9,7,3]),([5,514,72,48,384],[0,2,1,4,6,7,5,8,9,3]),([5,514,72,144,288],[0,2,1,4,6,8,5,7,9,3]),([5,514,72,272,160],[0,2,1,4,6,8,5,9,7,3]),([5,514,136,48,320],[0,2,1,4,6,7,8,5,9,3])]
theorem ar_2_90_ok : ar_2_90.all anrowOK = true := by decide +kernel
def ar_2_100 : List (List Nat × List Nat) := [([5,514,136,80,288],[0,2,1,4,6,8,7,5,9,3]),([5,514,136,272,96],[0,2,1,4,6,8,9,5,7,3]),([5,514,264,48,192],[0,2,1,4,6,7,8,9,5,3]),([5,514,264,80,160],[0,2,1,4,6,8,7,9,5,3]),([5,514,264,144,96],[0,2,1,4,6,8,9,7,5,3])]
theorem ar_2_100_ok : ar_2_100.all anrowOK = true := by decide +kernel
def al_2 := ar_2_0 ++ ar_2_10 ++ ar_2_20 ++ ar_2_30 ++ ar_2_40 ++ ar_2_50 ++ ar_2_60 ++ ar_2_70 ++ ar_2_80 ++ ar_2_90 ++ ar_2_100
theorem al_2_cover : al_2.map Prod.fst = firstBranch 2 := by decide +kernel
theorem al_2_ok : al_2.all anrowOK = true := by simp only [al_2,List.all_append,Bool.and_self,ar_2_0_ok,ar_2_10_ok,ar_2_20_ok,ar_2_30_ok,ar_2_40_ok,ar_2_50_ok,ar_2_60_ok,ar_2_70_ok,ar_2_80_ok,ar_2_90_ok,ar_2_100_ok]
def ar_3_0 : List (List Nat × List Nat) := [([9,6,48,192,768],[0,2,3,1,4,5,6,7,8,9]),([9,6,48,320,640],[0,2,3,1,4,5,6,8,7,9]),([9,6,48,576,384],[0,2,3,1,4,5,6,8,9,7]),([9,6,80,160,768],[0,2,3,1,4,6,5,7,8,9]),([9,6,80,288,640],[0,2,3,1,4,6,5,8,7,9]),([9,6,80,544,384],[0,2,3,1,4,6,5,8,9,7]),([9,6,144,96,768],[0,2,3,1,4,6,7,5,8,9]),([9,6,144,288,576],[0,2,3,1,4,6,8,5,7,9]),([9,6,144,544,320],[0,2,3,1,4,6,8,5,9,7]),([9,6,272,96,640],[0,2,3,1,4,6,7,8,5,9])]
theorem ar_3_0_ok : ar_3_0.all anrowOK = true := by decide +kernel
def ar_3_10 : List (List Nat × List Nat) := [([9,6,272,160,576],[0,2,3,1,4,6,8,7,5,9]),([9,6,272,544,192],[0,2,3,1,4,6,8,9,5,7]),([9,6,528,96,384],[0,2,3,1,4,6,7,8,9,5]),([9,6,528,160,320],[0,2,3,1,4,6,8,7,9,5]),([9,6,528,288,192],[0,2,3,1,4,6,8,9,7,5]),([9,18,36,192,768],[0,2,4,1,3,5,6,7,8,9]),([9,18,36,320,640],[0,2,4,1,3,5,6,8,7,9]),([9,18,36,576,384],[0,2,4,1,3,5,6,8,9,7]),([9,18,68,160,768],[0,2,4,1,3,6,5,7,8,9]),([9,18,68,288,640],[0,2,4,1,3,6,5,8,7,9])]
theorem ar_3_10_ok : ar_3_10.all anrowOK = true := by decide +kernel
def ar_3_20 : List (List Nat × List Nat) := [([9,18,68,544,384],[0,2,4,1,3,6,5,8,9,7]),([9,18,132,96,768],[0,2,4,1,3,6,7,5,8,9]),([9,18,132,288,576],[0,2,4,1,3,6,8,5,7,9]),([9,18,132,544,320],[0,2,4,1,3,6,8,5,9,7]),([9,18,260,96,640],[0,2,4,1,3,6,7,8,5,9]),([9,18,260,160,576],[0,2,4,1,3,6,8,7,5,9]),([9,18,260,544,192],[0,2,4,1,3,6,8,9,5,7]),([9,18,516,96,384],[0,2,4,1,3,6,7,8,9,5]),([9,18,516,160,320],[0,2,4,1,3,6,8,7,9,5]),([9,18,516,288,192],[0,2,4,1,3,6,8,9,7,5])]
theorem ar_3_20_ok : ar_3_20.all anrowOK = true := by decide +kernel
def ar_3_30 : List (List Nat × List Nat) := [([9,34,20,192,768],[0,2,4,1,5,3,6,7,8,9]),([9,34,20,320,640],[0,2,4,1,5,3,6,8,7,9]),([9,34,20,576,384],[0,2,4,1,5,3,6,8,9,7]),([9,34,68,144,768],[0,2,4,1,6,3,5,7,8,9]),([9,34,68,272,640],[0,2,4,1,6,3,5,8,7,9]),([9,34,68,528,384],[0,2,4,1,6,3,5,8,9,7]),([9,34,132,80,768],[0,2,4,1,6,3,7,5,8,9]),([9,34,132,272,576],[0,2,4,1,6,3,8,5,7,9]),([9,34,132,528,320],[0,2,4,1,6,3,8,5,9,7]),([9,34,260,80,640],[0,2,4,1,6,3,7,8,5,9])]
theorem ar_3_30_ok : ar_3_30.all anrowOK = true := by decide +kernel
def ar_3_40 : List (List Nat × List Nat) := [([9,34,260,144,576],[0,2,4,1,6,3,8,7,5,9]),([9,34,260,528,192],[0,2,4,1,6,3,8,9,5,7]),([9,34,516,80,384],[0,2,4,1,6,3,7,8,9,5]),([9,34,516,144,320],[0,2,4,1,6,3,8,7,9,5]),([9,34,516,272,192],[0,2,4,1,6,3,8,9,7,5]),([9,66,20,160,768],[0,2,4,1,5,6,3,7,8,9]),([9,66,20,288,640],[0,2,4,1,5,6,3,8,7,9]),([9,66,20,544,384],[0,2,4,1,5,6,3,8,9,7]),([9,66,36,144,768],[0,2,4,1,6,5,3,7,8,9]),([9,66,36,272,640],[0,2,4,1,6,5,3,8,7,9])]
theorem ar_3_40_ok : ar_3_40.all anrowOK = true := by decide +kernel
def ar_3_50 : List (List Nat × List Nat) := [([9,66,36,528,384],[0,2,4,1,6,5,3,8,9,7]),([9,66,132,48,768],[0,2,4,1,6,7,3,5,8,9]),([9,66,132,272,544],[0,2,4,1,6,8,3,5,7,9]),([9,66,132,528,288],[0,2,4,1,6,8,3,5,9,7]),([9,66,260,48,640],[0,2,4,1,6,7,3,8,5,9]),([9,66,260,144,544],[0,2,4,1,6,8,3,7,5,9]),([9,66,260,528,160],[0,2,4,1,6,8,3,9,5,7]),([9,66,516,48,384],[0,2,4,1,6,7,3,8,9,5]),([9,66,516,144,288],[0,2,4,1,6,8,3,7,9,5]),([9,66,516,272,160],[0,2,4,1,6,8,3,9,7,5])]
theorem ar_3_50_ok : ar_3_50.all anrowOK = true := by decide +kernel
def ar_3_60 : List (List Nat × List Nat) := [([9,130,20,96,768],[0,2,4,1,5,6,7,3,8,9]),([9,130,20,288,576],[0,2,4,1,5,6,8,3,7,9]),([9,130,20,544,320],[0,2,4,1,5,6,8,3,9,7]),([9,130,36,80,768],[0,2,4,1,6,5,7,3,8,9]),([9,130,36,272,576],[0,2,4,1,6,5,8,3,7,9]),([9,130,36,528,320],[0,2,4,1,6,5,8,3,9,7]),([9,130,68,48,768],[0,2,4,1,6,7,5,3,8,9]),([9,130,68,272,544],[0,2,4,1,6,8,5,3,7,9]),([9,130,68,528,288],[0,2,4,1,6,8,5,3,9,7]),([9,130,260,48,576],[0,2,4,1,6,7,8,3,5,9])]
theorem ar_3_60_ok : ar_3_60.all anrowOK = true := by decide +kernel
def ar_3_70 : List (List Nat × List Nat) := [([9,130,260,80,544],[0,2,4,1,6,8,7,3,5,9]),([9,130,260,528,96],[0,2,4,1,6,8,9,3,5,7]),([9,130,516,48,320],[0,2,4,1,6,7,8,3,9,5]),([9,130,516,80,288],[0,2,4,1,6,8,7,3,9,5]),([9,130,516,272,96],[0,2,4,1,6,8,9,3,7,5]),([9,258,20,96,640],[0,2,4,1,5,6,7,8,3,9]),([9,258,20,160,576],[0,2,4,1,5,6,8,7,3,9]),([9,258,20,544,192],[0,2,4,1,5,6,8,9,3,7]),([9,258,36,80,640],[0,2,4,1,6,5,7,8,3,9]),([9,258,36,144,576],[0,2,4,1,6,5,8,7,3,9])]
theorem ar_3_70_ok : ar_3_70.all anrowOK = true := by decide +kernel
def ar_3_80 : List (List Nat × List Nat) := [([9,258,36,528,192],[0,2,4,1,6,5,8,9,3,7]),([9,258,68,48,640],[0,2,4,1,6,7,5,8,3,9]),([9,258,68,144,544],[0,2,4,1,6,8,5,7,3,9]),([9,258,68,528,160],[0,2,4,1,6,8,5,9,3,7]),([9,258,132,48,576],[0,2,4,1,6,7,8,5,3,9]),([9,258,132,80,544],[0,2,4,1,6,8,7,5,3,9]),([9,258,132,528,96],[0,2,4,1,6,8,9,5,3,7]),([9,258,516,48,192],[0,2,4,1,6,7,8,9,3,5]),([9,258,516,80,160],[0,2,4,1,6,8,7,9,3,5]),([9,258,516,144,96],[0,2,4,1,6,8,9,7,3,5])]
theorem ar_3_80_ok : ar_3_80.all anrowOK = true := by decide +kernel
def ar_3_90 : List (List Nat × List Nat) := [([9,514,20,96,384],[0,2,4,1,5,6,7,8,9,3]),([9,514,20,160,320],[0,2,4,1,5,6,8,7,9,3]),([9,514,20,288,192],[0,2,4,1,5,6,8,9,7,3]),([9,514,36,80,384],[0,2,4,1,6,5,7,8,9,3]),([9,514,36,144,320],[0,2,4,1,6,5,8,7,9,3]),([9,514,36,272,192],[0,2,4,1,6,5,8,9,7,3]),([9,514,68,48,384],[0,2,4,1,6,7,5,8,9,3]),([9,514,68,144,288],[0,2,4,1,6,8,5,7,9,3]),([9,514,68,272,160],[0,2,4,1,6,8,5,9,7,3]),([9,514,132,48,320],[0,2,4,1,6,7,8,5,9,3])]
theorem ar_3_90_ok : ar_3_90.all anrowOK = true := by decide +kernel
def ar_3_100 : List (List Nat × List Nat) := [([9,514,132,80,288],[0,2,4,1,6,8,7,5,9,3]),([9,514,132,272,96],[0,2,4,1,6,8,9,5,7,3]),([9,514,260,48,192],[0,2,4,1,6,7,8,9,5,3]),([9,514,260,80,160],[0,2,4,1,6,8,7,9,5,3]),([9,514,260,144,96],[0,2,4,1,6,8,9,7,5,3])]
theorem ar_3_100_ok : ar_3_100.all anrowOK = true := by decide +kernel
def al_3 := ar_3_0 ++ ar_3_10 ++ ar_3_20 ++ ar_3_30 ++ ar_3_40 ++ ar_3_50 ++ ar_3_60 ++ ar_3_70 ++ ar_3_80 ++ ar_3_90 ++ ar_3_100
theorem al_3_cover : al_3.map Prod.fst = firstBranch 3 := by decide +kernel
theorem al_3_ok : al_3.all anrowOK = true := by simp only [al_3,List.all_append,Bool.and_self,ar_3_0_ok,ar_3_10_ok,ar_3_20_ok,ar_3_30_ok,ar_3_40_ok,ar_3_50_ok,ar_3_60_ok,ar_3_70_ok,ar_3_80_ok,ar_3_90_ok,ar_3_100_ok]
def ar_4_0 : List (List Nat × List Nat) := [([17,6,40,192,768],[0,2,3,4,1,5,6,7,8,9]),([17,6,40,320,640],[0,2,3,4,1,5,6,8,7,9]),([17,6,40,576,384],[0,2,3,4,1,5,6,8,9,7]),([17,6,72,160,768],[0,2,3,4,1,6,5,7,8,9]),([17,6,72,288,640],[0,2,3,4,1,6,5,8,7,9]),([17,6,72,544,384],[0,2,3,4,1,6,5,8,9,7]),([17,6,136,96,768],[0,2,3,4,1,6,7,5,8,9]),([17,6,136,288,576],[0,2,3,4,1,6,8,5,7,9]),([17,6,136,544,320],[0,2,3,4,1,6,8,5,9,7]),([17,6,264,96,640],[0,2,3,4,1,6,7,8,5,9])]
theorem ar_4_0_ok : ar_4_0.all anrowOK = true := by decide +kernel
def ar_4_10 : List (List Nat × List Nat) := [([17,6,264,160,576],[0,2,3,4,1,6,8,7,5,9]),([17,6,264,544,192],[0,2,3,4,1,6,8,9,5,7]),([17,6,520,96,384],[0,2,3,4,1,6,7,8,9,5]),([17,6,520,160,320],[0,2,3,4,1,6,8,7,9,5]),([17,6,520,288,192],[0,2,3,4,1,6,8,9,7,5]),([17,10,36,192,768],[0,2,4,3,1,5,6,7,8,9]),([17,10,36,320,640],[0,2,4,3,1,5,6,8,7,9]),([17,10,36,576,384],[0,2,4,3,1,5,6,8,9,7]),([17,10,68,160,768],[0,2,4,3,1,6,5,7,8,9]),([17,10,68,288,640],[0,2,4,3,1,6,5,8,7,9])]
theorem ar_4_10_ok : ar_4_10.all anrowOK = true := by decide +kernel
def ar_4_20 : List (List Nat × List Nat) := [([17,10,68,544,384],[0,2,4,3,1,6,5,8,9,7]),([17,10,132,96,768],[0,2,4,3,1,6,7,5,8,9]),([17,10,132,288,576],[0,2,4,3,1,6,8,5,7,9]),([17,10,132,544,320],[0,2,4,3,1,6,8,5,9,7]),([17,10,260,96,640],[0,2,4,3,1,6,7,8,5,9]),([17,10,260,160,576],[0,2,4,3,1,6,8,7,5,9]),([17,10,260,544,192],[0,2,4,3,1,6,8,9,5,7]),([17,10,516,96,384],[0,2,4,3,1,6,7,8,9,5]),([17,10,516,160,320],[0,2,4,3,1,6,8,7,9,5]),([17,10,516,288,192],[0,2,4,3,1,6,8,9,7,5])]
theorem ar_4_20_ok : ar_4_20.all anrowOK = true := by decide +kernel
def ar_4_30 : List (List Nat × List Nat) := [([17,34,12,192,768],[0,2,4,5,1,3,6,7,8,9]),([17,34,12,320,640],[0,2,4,5,1,3,6,8,7,9]),([17,34,12,576,384],[0,2,4,5,1,3,6,8,9,7]),([17,34,68,136,768],[0,2,4,6,1,3,5,7,8,9]),([17,34,68,264,640],[0,2,4,6,1,3,5,8,7,9]),([17,34,68,520,384],[0,2,4,6,1,3,5,8,9,7]),([17,34,132,72,768],[0,2,4,6,1,3,7,5,8,9]),([17,34,132,264,576],[0,2,4,6,1,3,8,5,7,9]),([17,34,132,520,320],[0,2,4,6,1,3,8,5,9,7]),([17,34,260,72,640],[0,2,4,6,1,3,7,8,5,9])]
theorem ar_4_30_ok : ar_4_30.all anrowOK = true := by decide +kernel
def ar_4_40 : List (List Nat × List Nat) := [([17,34,260,136,576],[0,2,4,6,1,3,8,7,5,9]),([17,34,260,520,192],[0,2,4,6,1,3,8,9,5,7]),([17,34,516,72,384],[0,2,4,6,1,3,7,8,9,5]),([17,34,516,136,320],[0,2,4,6,1,3,8,7,9,5]),([17,34,516,264,192],[0,2,4,6,1,3,8,9,7,5]),([17,66,12,160,768],[0,2,4,5,1,6,3,7,8,9]),([17,66,12,288,640],[0,2,4,5,1,6,3,8,7,9]),([17,66,12,544,384],[0,2,4,5,1,6,3,8,9,7]),([17,66,36,136,768],[0,2,4,6,1,5,3,7,8,9]),([17,66,36,264,640],[0,2,4,6,1,5,3,8,7,9])]
theorem ar_4_40_ok : ar_4_40.all anrowOK = true := by decide +kernel
def ar_4_50 : List (List Nat × List Nat) := [([17,66,36,520,384],[0,2,4,6,1,5,3,8,9,7]),([17,66,132,40,768],[0,2,4,6,1,7,3,5,8,9]),([17,66,132,264,544],[0,2,4,6,1,8,3,5,7,9]),([17,66,132,520,288],[0,2,4,6,1,8,3,5,9,7]),([17,66,260,40,640],[0,2,4,6,1,7,3,8,5,9]),([17,66,260,136,544],[0,2,4,6,1,8,3,7,5,9]),([17,66,260,520,160],[0,2,4,6,1,8,3,9,5,7]),([17,66,516,40,384],[0,2,4,6,1,7,3,8,9,5]),([17,66,516,136,288],[0,2,4,6,1,8,3,7,9,5]),([17,66,516,264,160],[0,2,4,6,1,8,3,9,7,5])]
theorem ar_4_50_ok : ar_4_50.all anrowOK = true := by decide +kernel
def ar_4_60 : List (List Nat × List Nat) := [([17,130,12,96,768],[0,2,4,5,1,6,7,3,8,9]),([17,130,12,288,576],[0,2,4,5,1,6,8,3,7,9]),([17,130,12,544,320],[0,2,4,5,1,6,8,3,9,7]),([17,130,36,72,768],[0,2,4,6,1,5,7,3,8,9]),([17,130,36,264,576],[0,2,4,6,1,5,8,3,7,9]),([17,130,36,520,320],[0,2,4,6,1,5,8,3,9,7]),([17,130,68,40,768],[0,2,4,6,1,7,5,3,8,9]),([17,130,68,264,544],[0,2,4,6,1,8,5,3,7,9]),([17,130,68,520,288],[0,2,4,6,1,8,5,3,9,7]),([17,130,260,40,576],[0,2,4,6,1,7,8,3,5,9])]
theorem ar_4_60_ok : ar_4_60.all anrowOK = true := by decide +kernel
def ar_4_70 : List (List Nat × List Nat) := [([17,130,260,72,544],[0,2,4,6,1,8,7,3,5,9]),([17,130,260,520,96],[0,2,4,6,1,8,9,3,5,7]),([17,130,516,40,320],[0,2,4,6,1,7,8,3,9,5]),([17,130,516,72,288],[0,2,4,6,1,8,7,3,9,5]),([17,130,516,264,96],[0,2,4,6,1,8,9,3,7,5]),([17,258,12,96,640],[0,2,4,5,1,6,7,8,3,9]),([17,258,12,160,576],[0,2,4,5,1,6,8,7,3,9]),([17,258,12,544,192],[0,2,4,5,1,6,8,9,3,7]),([17,258,36,72,640],[0,2,4,6,1,5,7,8,3,9]),([17,258,36,136,576],[0,2,4,6,1,5,8,7,3,9])]
theorem ar_4_70_ok : ar_4_70.all anrowOK = true := by decide +kernel
def ar_4_80 : List (List Nat × List Nat) := [([17,258,36,520,192],[0,2,4,6,1,5,8,9,3,7]),([17,258,68,40,640],[0,2,4,6,1,7,5,8,3,9]),([17,258,68,136,544],[0,2,4,6,1,8,5,7,3,9]),([17,258,68,520,160],[0,2,4,6,1,8,5,9,3,7]),([17,258,132,40,576],[0,2,4,6,1,7,8,5,3,9]),([17,258,132,72,544],[0,2,4,6,1,8,7,5,3,9]),([17,258,132,520,96],[0,2,4,6,1,8,9,5,3,7]),([17,258,516,40,192],[0,2,4,6,1,7,8,9,3,5]),([17,258,516,72,160],[0,2,4,6,1,8,7,9,3,5]),([17,258,516,136,96],[0,2,4,6,1,8,9,7,3,5])]
theorem ar_4_80_ok : ar_4_80.all anrowOK = true := by decide +kernel
def ar_4_90 : List (List Nat × List Nat) := [([17,514,12,96,384],[0,2,4,5,1,6,7,8,9,3]),([17,514,12,160,320],[0,2,4,5,1,6,8,7,9,3]),([17,514,12,288,192],[0,2,4,5,1,6,8,9,7,3]),([17,514,36,72,384],[0,2,4,6,1,5,7,8,9,3]),([17,514,36,136,320],[0,2,4,6,1,5,8,7,9,3]),([17,514,36,264,192],[0,2,4,6,1,5,8,9,7,3]),([17,514,68,40,384],[0,2,4,6,1,7,5,8,9,3]),([17,514,68,136,288],[0,2,4,6,1,8,5,7,9,3]),([17,514,68,264,160],[0,2,4,6,1,8,5,9,7,3]),([17,514,132,40,320],[0,2,4,6,1,7,8,5,9,3])]
theorem ar_4_90_ok : ar_4_90.all anrowOK = true := by decide +kernel
def ar_4_100 : List (List Nat × List Nat) := [([17,514,132,72,288],[0,2,4,6,1,8,7,5,9,3]),([17,514,132,264,96],[0,2,4,6,1,8,9,5,7,3]),([17,514,260,40,192],[0,2,4,6,1,7,8,9,5,3]),([17,514,260,72,160],[0,2,4,6,1,8,7,9,5,3]),([17,514,260,136,96],[0,2,4,6,1,8,9,7,5,3])]
theorem ar_4_100_ok : ar_4_100.all anrowOK = true := by decide +kernel
def al_4 := ar_4_0 ++ ar_4_10 ++ ar_4_20 ++ ar_4_30 ++ ar_4_40 ++ ar_4_50 ++ ar_4_60 ++ ar_4_70 ++ ar_4_80 ++ ar_4_90 ++ ar_4_100
theorem al_4_cover : al_4.map Prod.fst = firstBranch 4 := by decide +kernel
theorem al_4_ok : al_4.all anrowOK = true := by simp only [al_4,List.all_append,Bool.and_self,ar_4_0_ok,ar_4_10_ok,ar_4_20_ok,ar_4_30_ok,ar_4_40_ok,ar_4_50_ok,ar_4_60_ok,ar_4_70_ok,ar_4_80_ok,ar_4_90_ok,ar_4_100_ok]
def ar_5_0 : List (List Nat × List Nat) := [([33,6,24,192,768],[0,2,3,4,5,1,6,7,8,9]),([33,6,24,320,640],[0,2,3,4,5,1,6,8,7,9]),([33,6,24,576,384],[0,2,3,4,5,1,6,8,9,7]),([33,6,72,144,768],[0,2,3,4,6,1,5,7,8,9]),([33,6,72,272,640],[0,2,3,4,6,1,5,8,7,9]),([33,6,72,528,384],[0,2,3,4,6,1,5,8,9,7]),([33,6,136,80,768],[0,2,3,4,6,1,7,5,8,9]),([33,6,136,272,576],[0,2,3,4,6,1,8,5,7,9]),([33,6,136,528,320],[0,2,3,4,6,1,8,5,9,7]),([33,6,264,80,640],[0,2,3,4,6,1,7,8,5,9])]
theorem ar_5_0_ok : ar_5_0.all anrowOK = true := by decide +kernel
def ar_5_10 : List (List Nat × List Nat) := [([33,6,264,144,576],[0,2,3,4,6,1,8,7,5,9]),([33,6,264,528,192],[0,2,3,4,6,1,8,9,5,7]),([33,6,520,80,384],[0,2,3,4,6,1,7,8,9,5]),([33,6,520,144,320],[0,2,3,4,6,1,8,7,9,5]),([33,6,520,272,192],[0,2,3,4,6,1,8,9,7,5]),([33,10,20,192,768],[0,2,4,3,5,1,6,7,8,9]),([33,10,20,320,640],[0,2,4,3,5,1,6,8,7,9]),([33,10,20,576,384],[0,2,4,3,5,1,6,8,9,7]),([33,10,68,144,768],[0,2,4,3,6,1,5,7,8,9]),([33,10,68,272,640],[0,2,4,3,6,1,5,8,7,9])]
theorem ar_5_10_ok : ar_5_10.all anrowOK = true := by decide +kernel
def ar_5_20 : List (List Nat × List Nat) := [([33,10,68,528,384],[0,2,4,3,6,1,5,8,9,7]),([33,10,132,80,768],[0,2,4,3,6,1,7,5,8,9]),([33,10,132,272,576],[0,2,4,3,6,1,8,5,7,9]),([33,10,132,528,320],[0,2,4,3,6,1,8,5,9,7]),([33,10,260,80,640],[0,2,4,3,6,1,7,8,5,9]),([33,10,260,144,576],[0,2,4,3,6,1,8,7,5,9]),([33,10,260,528,192],[0,2,4,3,6,1,8,9,5,7]),([33,10,516,80,384],[0,2,4,3,6,1,7,8,9,5]),([33,10,516,144,320],[0,2,4,3,6,1,8,7,9,5]),([33,10,516,272,192],[0,2,4,3,6,1,8,9,7,5])]
theorem ar_5_20_ok : ar_5_20.all anrowOK = true := by decide +kernel
def ar_5_30 : List (List Nat × List Nat) := [([33,18,12,192,768],[0,2,4,5,3,1,6,7,8,9]),([33,18,12,320,640],[0,2,4,5,3,1,6,8,7,9]),([33,18,12,576,384],[0,2,4,5,3,1,6,8,9,7]),([33,18,68,136,768],[0,2,4,6,3,1,5,7,8,9]),([33,18,68,264,640],[0,2,4,6,3,1,5,8,7,9]),([33,18,68,520,384],[0,2,4,6,3,1,5,8,9,7]),([33,18,132,72,768],[0,2,4,6,3,1,7,5,8,9]),([33,18,132,264,576],[0,2,4,6,3,1,8,5,7,9]),([33,18,132,520,320],[0,2,4,6,3,1,8,5,9,7]),([33,18,260,72,640],[0,2,4,6,3,1,7,8,5,9])]
theorem ar_5_30_ok : ar_5_30.all anrowOK = true := by decide +kernel
def ar_5_40 : List (List Nat × List Nat) := [([33,18,260,136,576],[0,2,4,6,3,1,8,7,5,9]),([33,18,260,520,192],[0,2,4,6,3,1,8,9,5,7]),([33,18,516,72,384],[0,2,4,6,3,1,7,8,9,5]),([33,18,516,136,320],[0,2,4,6,3,1,8,7,9,5]),([33,18,516,264,192],[0,2,4,6,3,1,8,9,7,5]),([33,66,12,144,768],[0,2,4,5,6,1,3,7,8,9]),([33,66,12,272,640],[0,2,4,5,6,1,3,8,7,9]),([33,66,12,528,384],[0,2,4,5,6,1,3,8,9,7]),([33,66,20,136,768],[0,2,4,6,5,1,3,7,8,9]),([33,66,20,264,640],[0,2,4,6,5,1,3,8,7,9])]
theorem ar_5_40_ok : ar_5_40.all anrowOK = true := by decide +kernel
def ar_5_50 : List (List Nat × List Nat) := [([33,66,20,520,384],[0,2,4,6,5,1,3,8,9,7]),([33,66,132,24,768],[0,2,4,6,7,1,3,5,8,9]),([33,66,132,264,528],[0,2,4,6,8,1,3,5,7,9]),([33,66,132,520,272],[0,2,4,6,8,1,3,5,9,7]),([33,66,260,24,640],[0,2,4,6,7,1,3,8,5,9]),([33,66,260,136,528],[0,2,4,6,8,1,3,7,5,9]),([33,66,260,520,144],[0,2,4,6,8,1,3,9,5,7]),([33,66,516,24,384],[0,2,4,6,7,1,3,8,9,5]),([33,66,516,136,272],[0,2,4,6,8,1,3,7,9,5]),([33,66,516,264,144],[0,2,4,6,8,1,3,9,7,5])]
theorem ar_5_50_ok : ar_5_50.all anrowOK = true := by decide +kernel
def ar_5_60 : List (List Nat × List Nat) := [([33,130,12,80,768],[0,2,4,5,6,1,7,3,8,9]),([33,130,12,272,576],[0,2,4,5,6,1,8,3,7,9]),([33,130,12,528,320],[0,2,4,5,6,1,8,3,9,7]),([33,130,20,72,768],[0,2,4,6,5,1,7,3,8,9]),([33,130,20,264,576],[0,2,4,6,5,1,8,3,7,9]),([33,130,20,520,320],[0,2,4,6,5,1,8,3,9,7]),([33,130,68,24,768],[0,2,4,6,7,1,5,3,8,9]),([33,130,68,264,528],[0,2,4,6,8,1,5,3,7,9]),([33,130,68,520,272],[0,2,4,6,8,1,5,3,9,7]),([33,130,260,24,576],[0,2,4,6,7,1,8,3,5,9])]
theorem ar_5_60_ok : ar_5_60.all anrowOK = true := by decide +kernel
def ar_5_70 : List (List Nat × List Nat) := [([33,130,260,72,528],[0,2,4,6,8,1,7,3,5,9]),([33,130,260,520,80],[0,2,4,6,8,1,9,3,5,7]),([33,130,516,24,320],[0,2,4,6,7,1,8,3,9,5]),([33,130,516,72,272],[0,2,4,6,8,1,7,3,9,5]),([33,130,516,264,80],[0,2,4,6,8,1,9,3,7,5]),([33,258,12,80,640],[0,2,4,5,6,1,7,8,3,9]),([33,258,12,144,576],[0,2,4,5,6,1,8,7,3,9]),([33,258,12,528,192],[0,2,4,5,6,1,8,9,3,7]),([33,258,20,72,640],[0,2,4,6,5,1,7,8,3,9]),([33,258,20,136,576],[0,2,4,6,5,1,8,7,3,9])]
theorem ar_5_70_ok : ar_5_70.all anrowOK = true := by decide +kernel
def ar_5_80 : List (List Nat × List Nat) := [([33,258,20,520,192],[0,2,4,6,5,1,8,9,3,7]),([33,258,68,24,640],[0,2,4,6,7,1,5,8,3,9]),([33,258,68,136,528],[0,2,4,6,8,1,5,7,3,9]),([33,258,68,520,144],[0,2,4,6,8,1,5,9,3,7]),([33,258,132,24,576],[0,2,4,6,7,1,8,5,3,9]),([33,258,132,72,528],[0,2,4,6,8,1,7,5,3,9]),([33,258,132,520,80],[0,2,4,6,8,1,9,5,3,7]),([33,258,516,24,192],[0,2,4,6,7,1,8,9,3,5]),([33,258,516,72,144],[0,2,4,6,8,1,7,9,3,5]),([33,258,516,136,80],[0,2,4,6,8,1,9,7,3,5])]
theorem ar_5_80_ok : ar_5_80.all anrowOK = true := by decide +kernel
def ar_5_90 : List (List Nat × List Nat) := [([33,514,12,80,384],[0,2,4,5,6,1,7,8,9,3]),([33,514,12,144,320],[0,2,4,5,6,1,8,7,9,3]),([33,514,12,272,192],[0,2,4,5,6,1,8,9,7,3]),([33,514,20,72,384],[0,2,4,6,5,1,7,8,9,3]),([33,514,20,136,320],[0,2,4,6,5,1,8,7,9,3]),([33,514,20,264,192],[0,2,4,6,5,1,8,9,7,3]),([33,514,68,24,384],[0,2,4,6,7,1,5,8,9,3]),([33,514,68,136,272],[0,2,4,6,8,1,5,7,9,3]),([33,514,68,264,144],[0,2,4,6,8,1,5,9,7,3]),([33,514,132,24,320],[0,2,4,6,7,1,8,5,9,3])]
theorem ar_5_90_ok : ar_5_90.all anrowOK = true := by decide +kernel
def ar_5_100 : List (List Nat × List Nat) := [([33,514,132,72,272],[0,2,4,6,8,1,7,5,9,3]),([33,514,132,264,80],[0,2,4,6,8,1,9,5,7,3]),([33,514,260,24,192],[0,2,4,6,7,1,8,9,5,3]),([33,514,260,72,144],[0,2,4,6,8,1,7,9,5,3]),([33,514,260,136,80],[0,2,4,6,8,1,9,7,5,3])]
theorem ar_5_100_ok : ar_5_100.all anrowOK = true := by decide +kernel
def al_5 := ar_5_0 ++ ar_5_10 ++ ar_5_20 ++ ar_5_30 ++ ar_5_40 ++ ar_5_50 ++ ar_5_60 ++ ar_5_70 ++ ar_5_80 ++ ar_5_90 ++ ar_5_100
theorem al_5_cover : al_5.map Prod.fst = firstBranch 5 := by decide +kernel
theorem al_5_ok : al_5.all anrowOK = true := by simp only [al_5,List.all_append,Bool.and_self,ar_5_0_ok,ar_5_10_ok,ar_5_20_ok,ar_5_30_ok,ar_5_40_ok,ar_5_50_ok,ar_5_60_ok,ar_5_70_ok,ar_5_80_ok,ar_5_90_ok,ar_5_100_ok]
def ar_6_0 : List (List Nat × List Nat) := [([65,6,24,160,768],[0,2,3,4,5,6,1,7,8,9]),([65,6,24,288,640],[0,2,3,4,5,6,1,8,7,9]),([65,6,24,544,384],[0,2,3,4,5,6,1,8,9,7]),([65,6,40,144,768],[0,2,3,4,6,5,1,7,8,9]),([65,6,40,272,640],[0,2,3,4,6,5,1,8,7,9]),([65,6,40,528,384],[0,2,3,4,6,5,1,8,9,7]),([65,6,136,48,768],[0,2,3,4,6,7,1,5,8,9]),([65,6,136,272,544],[0,2,3,4,6,8,1,5,7,9]),([65,6,136,528,288],[0,2,3,4,6,8,1,5,9,7]),([65,6,264,48,640],[0,2,3,4,6,7,1,8,5,9])]
theorem ar_6_0_ok : ar_6_0.all anrowOK = true := by decide +kernel
def ar_6_10 : List (List Nat × List Nat) := [([65,6,264,144,544],[0,2,3,4,6,8,1,7,5,9]),([65,6,264,528,160],[0,2,3,4,6,8,1,9,5,7]),([65,6,520,48,384],[0,2,3,4,6,7,1,8,9,5]),([65,6,520,144,288],[0,2,3,4,6,8,1,7,9,5]),([65,6,520,272,160],[0,2,3,4,6,8,1,9,7,5]),([65,10,20,160,768],[0,2,4,3,5,6,1,7,8,9]),([65,10,20,288,640],[0,2,4,3,5,6,1,8,7,9]),([65,10,20,544,384],[0,2,4,3,5,6,1,8,9,7]),([65,10,36,144,768],[0,2,4,3,6,5,1,7,8,9]),([65,10,36,272,640],[0,2,4,3,6,5,1,8,7,9])]
theorem ar_6_10_ok : ar_6_10.all anrowOK = true := by decide +kernel
def ar_6_20 : List (List Nat × List Nat) := [([65,10,36,528,384],[0,2,4,3,6,5,1,8,9,7]),([65,10,132,48,768],[0,2,4,3,6,7,1,5,8,9]),([65,10,132,272,544],[0,2,4,3,6,8,1,5,7,9]),([65,10,132,528,288],[0,2,4,3,6,8,1,5,9,7]),([65,10,260,48,640],[0,2,4,3,6,7,1,8,5,9]),([65,10,260,144,544],[0,2,4,3,6,8,1,7,5,9]),([65,10,260,528,160],[0,2,4,3,6,8,1,9,5,7]),([65,10,516,48,384],[0,2,4,3,6,7,1,8,9,5]),([65,10,516,144,288],[0,2,4,3,6,8,1,7,9,5]),([65,10,516,272,160],[0,2,4,3,6,8,1,9,7,5])]
theorem ar_6_20_ok : ar_6_20.all anrowOK = true := by decide +kernel
def ar_6_30 : List (List Nat × List Nat) := [([65,18,12,160,768],[0,2,4,5,3,6,1,7,8,9]),([65,18,12,288,640],[0,2,4,5,3,6,1,8,7,9]),([65,18,12,544,384],[0,2,4,5,3,6,1,8,9,7]),([65,18,36,136,768],[0,2,4,6,3,5,1,7,8,9]),([65,18,36,264,640],[0,2,4,6,3,5,1,8,7,9]),([65,18,36,520,384],[0,2,4,6,3,5,1,8,9,7]),([65,18,132,40,768],[0,2,4,6,3,7,1,5,8,9]),([65,18,132,264,544],[0,2,4,6,3,8,1,5,7,9]),([65,18,132,520,288],[0,2,4,6,3,8,1,5,9,7]),([65,18,260,40,640],[0,2,4,6,3,7,1,8,5,9])]
theorem ar_6_30_ok : ar_6_30.all anrowOK = true := by decide +kernel
def ar_6_40 : List (List Nat × List Nat) := [([65,18,260,136,544],[0,2,4,6,3,8,1,7,5,9]),([65,18,260,520,160],[0,2,4,6,3,8,1,9,5,7]),([65,18,516,40,384],[0,2,4,6,3,7,1,8,9,5]),([65,18,516,136,288],[0,2,4,6,3,8,1,7,9,5]),([65,18,516,264,160],[0,2,4,6,3,8,1,9,7,5]),([65,34,12,144,768],[0,2,4,5,6,3,1,7,8,9]),([65,34,12,272,640],[0,2,4,5,6,3,1,8,7,9]),([65,34,12,528,384],[0,2,4,5,6,3,1,8,9,7]),([65,34,20,136,768],[0,2,4,6,5,3,1,7,8,9]),([65,34,20,264,640],[0,2,4,6,5,3,1,8,7,9])]
theorem ar_6_40_ok : ar_6_40.all anrowOK = true := by decide +kernel
def ar_6_50 : List (List Nat × List Nat) := [([65,34,20,520,384],[0,2,4,6,5,3,1,8,9,7]),([65,34,132,24,768],[0,2,4,6,7,3,1,5,8,9]),([65,34,132,264,528],[0,2,4,6,8,3,1,5,7,9]),([65,34,132,520,272],[0,2,4,6,8,3,1,5,9,7]),([65,34,260,24,640],[0,2,4,6,7,3,1,8,5,9]),([65,34,260,136,528],[0,2,4,6,8,3,1,7,5,9]),([65,34,260,520,144],[0,2,4,6,8,3,1,9,5,7]),([65,34,516,24,384],[0,2,4,6,7,3,1,8,9,5]),([65,34,516,136,272],[0,2,4,6,8,3,1,7,9,5]),([65,34,516,264,144],[0,2,4,6,8,3,1,9,7,5])]
theorem ar_6_50_ok : ar_6_50.all anrowOK = true := by decide +kernel
def ar_6_60 : List (List Nat × List Nat) := [([65,130,12,48,768],[0,2,4,5,6,7,1,3,8,9]),([65,130,12,272,544],[0,2,4,5,6,8,1,3,7,9]),([65,130,12,528,288],[0,2,4,5,6,8,1,3,9,7]),([65,130,20,40,768],[0,2,4,6,5,7,1,3,8,9]),([65,130,20,264,544],[0,2,4,6,5,8,1,3,7,9]),([65,130,20,520,288],[0,2,4,6,5,8,1,3,9,7]),([65,130,36,24,768],[0,2,4,6,7,5,1,3,8,9]),([65,130,36,264,528],[0,2,4,6,8,5,1,3,7,9]),([65,130,36,520,272],[0,2,4,6,8,5,1,3,9,7]),([65,130,260,24,544],[0,2,4,6,7,8,1,3,5,9])]
theorem ar_6_60_ok : ar_6_60.all anrowOK = true := by decide +kernel
def ar_6_70 : List (List Nat × List Nat) := [([65,130,260,40,528],[0,2,4,6,8,7,1,3,5,9]),([65,130,260,520,48],[0,2,4,6,8,9,1,3,5,7]),([65,130,516,24,288],[0,2,4,6,7,8,1,3,9,5]),([65,130,516,40,272],[0,2,4,6,8,7,1,3,9,5]),([65,130,516,264,48],[0,2,4,6,8,9,1,3,7,5]),([65,258,12,48,640],[0,2,4,5,6,7,1,8,3,9]),([65,258,12,144,544],[0,2,4,5,6,8,1,7,3,9]),([65,258,12,528,160],[0,2,4,5,6,8,1,9,3,7]),([65,258,20,40,640],[0,2,4,6,5,7,1,8,3,9]),([65,258,20,136,544],[0,2,4,6,5,8,1,7,3,9])]
theorem ar_6_70_ok : ar_6_70.all anrowOK = true := by decide +kernel
def ar_6_80 : List (List Nat × List Nat) := [([65,258,20,520,160],[0,2,4,6,5,8,1,9,3,7]),([65,258,36,24,640],[0,2,4,6,7,5,1,8,3,9]),([65,258,36,136,528],[0,2,4,6,8,5,1,7,3,9]),([65,258,36,520,144],[0,2,4,6,8,5,1,9,3,7]),([65,258,132,24,544],[0,2,4,6,7,8,1,5,3,9]),([65,258,132,40,528],[0,2,4,6,8,7,1,5,3,9]),([65,258,132,520,48],[0,2,4,6,8,9,1,5,3,7]),([65,258,516,24,160],[0,2,4,6,7,8,1,9,3,5]),([65,258,516,40,144],[0,2,4,6,8,7,1,9,3,5]),([65,258,516,136,48],[0,2,4,6,8,9,1,7,3,5])]
theorem ar_6_80_ok : ar_6_80.all anrowOK = true := by decide +kernel
def ar_6_90 : List (List Nat × List Nat) := [([65,514,12,48,384],[0,2,4,5,6,7,1,8,9,3]),([65,514,12,144,288],[0,2,4,5,6,8,1,7,9,3]),([65,514,12,272,160],[0,2,4,5,6,8,1,9,7,3]),([65,514,20,40,384],[0,2,4,6,5,7,1,8,9,3]),([65,514,20,136,288],[0,2,4,6,5,8,1,7,9,3]),([65,514,20,264,160],[0,2,4,6,5,8,1,9,7,3]),([65,514,36,24,384],[0,2,4,6,7,5,1,8,9,3]),([65,514,36,136,272],[0,2,4,6,8,5,1,7,9,3]),([65,514,36,264,144],[0,2,4,6,8,5,1,9,7,3]),([65,514,132,24,288],[0,2,4,6,7,8,1,5,9,3])]
theorem ar_6_90_ok : ar_6_90.all anrowOK = true := by decide +kernel
def ar_6_100 : List (List Nat × List Nat) := [([65,514,132,40,272],[0,2,4,6,8,7,1,5,9,3]),([65,514,132,264,48],[0,2,4,6,8,9,1,5,7,3]),([65,514,260,24,160],[0,2,4,6,7,8,1,9,5,3]),([65,514,260,40,144],[0,2,4,6,8,7,1,9,5,3]),([65,514,260,136,48],[0,2,4,6,8,9,1,7,5,3])]
theorem ar_6_100_ok : ar_6_100.all anrowOK = true := by decide +kernel
def al_6 := ar_6_0 ++ ar_6_10 ++ ar_6_20 ++ ar_6_30 ++ ar_6_40 ++ ar_6_50 ++ ar_6_60 ++ ar_6_70 ++ ar_6_80 ++ ar_6_90 ++ ar_6_100
theorem al_6_cover : al_6.map Prod.fst = firstBranch 6 := by decide +kernel
theorem al_6_ok : al_6.all anrowOK = true := by simp only [al_6,List.all_append,Bool.and_self,ar_6_0_ok,ar_6_10_ok,ar_6_20_ok,ar_6_30_ok,ar_6_40_ok,ar_6_50_ok,ar_6_60_ok,ar_6_70_ok,ar_6_80_ok,ar_6_90_ok,ar_6_100_ok]
def ar_7_0 : List (List Nat × List Nat) := [([129,6,24,96,768],[0,2,3,4,5,6,7,1,8,9]),([129,6,24,288,576],[0,2,3,4,5,6,8,1,7,9]),([129,6,24,544,320],[0,2,3,4,5,6,8,1,9,7]),([129,6,40,80,768],[0,2,3,4,6,5,7,1,8,9]),([129,6,40,272,576],[0,2,3,4,6,5,8,1,7,9]),([129,6,40,528,320],[0,2,3,4,6,5,8,1,9,7]),([129,6,72,48,768],[0,2,3,4,6,7,5,1,8,9]),([129,6,72,272,544],[0,2,3,4,6,8,5,1,7,9]),([129,6,72,528,288],[0,2,3,4,6,8,5,1,9,7]),([129,6,264,48,576],[0,2,3,4,6,7,8,1,5,9])]
theorem ar_7_0_ok : ar_7_0.all anrowOK = true := by decide +kernel
def ar_7_10 : List (List Nat × List Nat) := [([129,6,264,80,544],[0,2,3,4,6,8,7,1,5,9]),([129,6,264,528,96],[0,2,3,4,6,8,9,1,5,7]),([129,6,520,48,320],[0,2,3,4,6,7,8,1,9,5]),([129,6,520,80,288],[0,2,3,4,6,8,7,1,9,5]),([129,6,520,272,96],[0,2,3,4,6,8,9,1,7,5]),([129,10,20,96,768],[0,2,4,3,5,6,7,1,8,9]),([129,10,20,288,576],[0,2,4,3,5,6,8,1,7,9]),([129,10,20,544,320],[0,2,4,3,5,6,8,1,9,7]),([129,10,36,80,768],[0,2,4,3,6,5,7,1,8,9]),([129,10,36,272,576],[0,2,4,3,6,5,8,1,7,9])]
theorem ar_7_10_ok : ar_7_10.all anrowOK = true := by decide +kernel
def ar_7_20 : List (List Nat × List Nat) := [([129,10,36,528,320],[0,2,4,3,6,5,8,1,9,7]),([129,10,68,48,768],[0,2,4,3,6,7,5,1,8,9]),([129,10,68,272,544],[0,2,4,3,6,8,5,1,7,9]),([129,10,68,528,288],[0,2,4,3,6,8,5,1,9,7]),([129,10,260,48,576],[0,2,4,3,6,7,8,1,5,9]),([129,10,260,80,544],[0,2,4,3,6,8,7,1,5,9]),([129,10,260,528,96],[0,2,4,3,6,8,9,1,5,7]),([129,10,516,48,320],[0,2,4,3,6,7,8,1,9,5]),([129,10,516,80,288],[0,2,4,3,6,8,7,1,9,5]),([129,10,516,272,96],[0,2,4,3,6,8,9,1,7,5])]
theorem ar_7_20_ok : ar_7_20.all anrowOK = true := by decide +kernel
def ar_7_30 : List (List Nat × List Nat) := [([129,18,12,96,768],[0,2,4,5,3,6,7,1,8,9]),([129,18,12,288,576],[0,2,4,5,3,6,8,1,7,9]),([129,18,12,544,320],[0,2,4,5,3,6,8,1,9,7]),([129,18,36,72,768],[0,2,4,6,3,5,7,1,8,9]),([129,18,36,264,576],[0,2,4,6,3,5,8,1,7,9]),([129,18,36,520,320],[0,2,4,6,3,5,8,1,9,7]),([129,18,68,40,768],[0,2,4,6,3,7,5,1,8,9]),([129,18,68,264,544],[0,2,4,6,3,8,5,1,7,9]),([129,18,68,520,288],[0,2,4,6,3,8,5,1,9,7]),([129,18,260,40,576],[0,2,4,6,3,7,8,1,5,9])]
theorem ar_7_30_ok : ar_7_30.all anrowOK = true := by decide +kernel
def ar_7_40 : List (List Nat × List Nat) := [([129,18,260,72,544],[0,2,4,6,3,8,7,1,5,9]),([129,18,260,520,96],[0,2,4,6,3,8,9,1,5,7]),([129,18,516,40,320],[0,2,4,6,3,7,8,1,9,5]),([129,18,516,72,288],[0,2,4,6,3,8,7,1,9,5]),([129,18,516,264,96],[0,2,4,6,3,8,9,1,7,5]),([129,34,12,80,768],[0,2,4,5,6,3,7,1,8,9]),([129,34,12,272,576],[0,2,4,5,6,3,8,1,7,9]),([129,34,12,528,320],[0,2,4,5,6,3,8,1,9,7]),([129,34,20,72,768],[0,2,4,6,5,3,7,1,8,9]),([129,34,20,264,576],[0,2,4,6,5,3,8,1,7,9])]
theorem ar_7_40_ok : ar_7_40.all anrowOK = true := by decide +kernel
def ar_7_50 : List (List Nat × List Nat) := [([129,34,20,520,320],[0,2,4,6,5,3,8,1,9,7]),([129,34,68,24,768],[0,2,4,6,7,3,5,1,8,9]),([129,34,68,264,528],[0,2,4,6,8,3,5,1,7,9]),([129,34,68,520,272],[0,2,4,6,8,3,5,1,9,7]),([129,34,260,24,576],[0,2,4,6,7,3,8,1,5,9]),([129,34,260,72,528],[0,2,4,6,8,3,7,1,5,9]),([129,34,260,520,80],[0,2,4,6,8,3,9,1,5,7]),([129,34,516,24,320],[0,2,4,6,7,3,8,1,9,5]),([129,34,516,72,272],[0,2,4,6,8,3,7,1,9,5]),([129,34,516,264,80],[0,2,4,6,8,3,9,1,7,5])]
theorem ar_7_50_ok : ar_7_50.all anrowOK = true := by decide +kernel
def ar_7_60 : List (List Nat × List Nat) := [([129,66,12,48,768],[0,2,4,5,6,7,3,1,8,9]),([129,66,12,272,544],[0,2,4,5,6,8,3,1,7,9]),([129,66,12,528,288],[0,2,4,5,6,8,3,1,9,7]),([129,66,20,40,768],[0,2,4,6,5,7,3,1,8,9]),([129,66,20,264,544],[0,2,4,6,5,8,3,1,7,9]),([129,66,20,520,288],[0,2,4,6,5,8,3,1,9,7]),([129,66,36,24,768],[0,2,4,6,7,5,3,1,8,9]),([129,66,36,264,528],[0,2,4,6,8,5,3,1,7,9]),([129,66,36,520,272],[0,2,4,6,8,5,3,1,9,7]),([129,66,260,24,544],[0,2,4,6,7,8,3,1,5,9])]
theorem ar_7_60_ok : ar_7_60.all anrowOK = true := by decide +kernel
def ar_7_70 : List (List Nat × List Nat) := [([129,66,260,40,528],[0,2,4,6,8,7,3,1,5,9]),([129,66,260,520,48],[0,2,4,6,8,9,3,1,5,7]),([129,66,516,24,288],[0,2,4,6,7,8,3,1,9,5]),([129,66,516,40,272],[0,2,4,6,8,7,3,1,9,5]),([129,66,516,264,48],[0,2,4,6,8,9,3,1,7,5]),([129,258,12,48,576],[0,2,4,5,6,7,8,1,3,9]),([129,258,12,80,544],[0,2,4,5,6,8,7,1,3,9]),([129,258,12,528,96],[0,2,4,5,6,8,9,1,3,7]),([129,258,20,40,576],[0,2,4,6,5,7,8,1,3,9]),([129,258,20,72,544],[0,2,4,6,5,8,7,1,3,9])]
theorem ar_7_70_ok : ar_7_70.all anrowOK = true := by decide +kernel
def ar_7_80 : List (List Nat × List Nat) := [([129,258,20,520,96],[0,2,4,6,5,8,9,1,3,7]),([129,258,36,24,576],[0,2,4,6,7,5,8,1,3,9]),([129,258,36,72,528],[0,2,4,6,8,5,7,1,3,9]),([129,258,36,520,80],[0,2,4,6,8,5,9,1,3,7]),([129,258,68,24,544],[0,2,4,6,7,8,5,1,3,9]),([129,258,68,40,528],[0,2,4,6,8,7,5,1,3,9]),([129,258,68,520,48],[0,2,4,6,8,9,5,1,3,7]),([129,258,516,24,96],[0,2,4,6,7,8,9,1,3,5]),([129,258,516,40,80],[0,2,4,6,8,7,9,1,3,5]),([129,258,516,72,48],[0,2,4,6,8,9,7,1,3,5])]
theorem ar_7_80_ok : ar_7_80.all anrowOK = true := by decide +kernel
def ar_7_90 : List (List Nat × List Nat) := [([129,514,12,48,320],[0,2,4,5,6,7,8,1,9,3]),([129,514,12,80,288],[0,2,4,5,6,8,7,1,9,3]),([129,514,12,272,96],[0,2,4,5,6,8,9,1,7,3]),([129,514,20,40,320],[0,2,4,6,5,7,8,1,9,3]),([129,514,20,72,288],[0,2,4,6,5,8,7,1,9,3]),([129,514,20,264,96],[0,2,4,6,5,8,9,1,7,3]),([129,514,36,24,320],[0,2,4,6,7,5,8,1,9,3]),([129,514,36,72,272],[0,2,4,6,8,5,7,1,9,3]),([129,514,36,264,80],[0,2,4,6,8,5,9,1,7,3]),([129,514,68,24,288],[0,2,4,6,7,8,5,1,9,3])]
theorem ar_7_90_ok : ar_7_90.all anrowOK = true := by decide +kernel
def ar_7_100 : List (List Nat × List Nat) := [([129,514,68,40,272],[0,2,4,6,8,7,5,1,9,3]),([129,514,68,264,48],[0,2,4,6,8,9,5,1,7,3]),([129,514,260,24,96],[0,2,4,6,7,8,9,1,5,3]),([129,514,260,40,80],[0,2,4,6,8,7,9,1,5,3]),([129,514,260,72,48],[0,2,4,6,8,9,7,1,5,3])]
theorem ar_7_100_ok : ar_7_100.all anrowOK = true := by decide +kernel
def al_7 := ar_7_0 ++ ar_7_10 ++ ar_7_20 ++ ar_7_30 ++ ar_7_40 ++ ar_7_50 ++ ar_7_60 ++ ar_7_70 ++ ar_7_80 ++ ar_7_90 ++ ar_7_100
theorem al_7_cover : al_7.map Prod.fst = firstBranch 7 := by decide +kernel
theorem al_7_ok : al_7.all anrowOK = true := by simp only [al_7,List.all_append,Bool.and_self,ar_7_0_ok,ar_7_10_ok,ar_7_20_ok,ar_7_30_ok,ar_7_40_ok,ar_7_50_ok,ar_7_60_ok,ar_7_70_ok,ar_7_80_ok,ar_7_90_ok,ar_7_100_ok]
def ar_8_0 : List (List Nat × List Nat) := [([257,6,24,96,640],[0,2,3,4,5,6,7,8,1,9]),([257,6,24,160,576],[0,2,3,4,5,6,8,7,1,9]),([257,6,24,544,192],[0,2,3,4,5,6,8,9,1,7]),([257,6,40,80,640],[0,2,3,4,6,5,7,8,1,9]),([257,6,40,144,576],[0,2,3,4,6,5,8,7,1,9]),([257,6,40,528,192],[0,2,3,4,6,5,8,9,1,7]),([257,6,72,48,640],[0,2,3,4,6,7,5,8,1,9]),([257,6,72,144,544],[0,2,3,4,6,8,5,7,1,9]),([257,6,72,528,160],[0,2,3,4,6,8,5,9,1,7]),([257,6,136,48,576],[0,2,3,4,6,7,8,5,1,9])]
theorem ar_8_0_ok : ar_8_0.all anrowOK = true := by decide +kernel
def ar_8_10 : List (List Nat × List Nat) := [([257,6,136,80,544],[0,2,3,4,6,8,7,5,1,9]),([257,6,136,528,96],[0,2,3,4,6,8,9,5,1,7]),([257,6,520,48,192],[0,2,3,4,6,7,8,9,1,5]),([257,6,520,80,160],[0,2,3,4,6,8,7,9,1,5]),([257,6,520,144,96],[0,2,3,4,6,8,9,7,1,5]),([257,10,20,96,640],[0,2,4,3,5,6,7,8,1,9]),([257,10,20,160,576],[0,2,4,3,5,6,8,7,1,9]),([257,10,20,544,192],[0,2,4,3,5,6,8,9,1,7]),([257,10,36,80,640],[0,2,4,3,6,5,7,8,1,9]),([257,10,36,144,576],[0,2,4,3,6,5,8,7,1,9])]
theorem ar_8_10_ok : ar_8_10.all anrowOK = true := by decide +kernel
def ar_8_20 : List (List Nat × List Nat) := [([257,10,36,528,192],[0,2,4,3,6,5,8,9,1,7]),([257,10,68,48,640],[0,2,4,3,6,7,5,8,1,9]),([257,10,68,144,544],[0,2,4,3,6,8,5,7,1,9]),([257,10,68,528,160],[0,2,4,3,6,8,5,9,1,7]),([257,10,132,48,576],[0,2,4,3,6,7,8,5,1,9]),([257,10,132,80,544],[0,2,4,3,6,8,7,5,1,9]),([257,10,132,528,96],[0,2,4,3,6,8,9,5,1,7]),([257,10,516,48,192],[0,2,4,3,6,7,8,9,1,5]),([257,10,516,80,160],[0,2,4,3,6,8,7,9,1,5]),([257,10,516,144,96],[0,2,4,3,6,8,9,7,1,5])]
theorem ar_8_20_ok : ar_8_20.all anrowOK = true := by decide +kernel
def ar_8_30 : List (List Nat × List Nat) := [([257,18,12,96,640],[0,2,4,5,3,6,7,8,1,9]),([257,18,12,160,576],[0,2,4,5,3,6,8,7,1,9]),([257,18,12,544,192],[0,2,4,5,3,6,8,9,1,7]),([257,18,36,72,640],[0,2,4,6,3,5,7,8,1,9]),([257,18,36,136,576],[0,2,4,6,3,5,8,7,1,9]),([257,18,36,520,192],[0,2,4,6,3,5,8,9,1,7]),([257,18,68,40,640],[0,2,4,6,3,7,5,8,1,9]),([257,18,68,136,544],[0,2,4,6,3,8,5,7,1,9]),([257,18,68,520,160],[0,2,4,6,3,8,5,9,1,7]),([257,18,132,40,576],[0,2,4,6,3,7,8,5,1,9])]
theorem ar_8_30_ok : ar_8_30.all anrowOK = true := by decide +kernel
def ar_8_40 : List (List Nat × List Nat) := [([257,18,132,72,544],[0,2,4,6,3,8,7,5,1,9]),([257,18,132,520,96],[0,2,4,6,3,8,9,5,1,7]),([257,18,516,40,192],[0,2,4,6,3,7,8,9,1,5]),([257,18,516,72,160],[0,2,4,6,3,8,7,9,1,5]),([257,18,516,136,96],[0,2,4,6,3,8,9,7,1,5]),([257,34,12,80,640],[0,2,4,5,6,3,7,8,1,9]),([257,34,12,144,576],[0,2,4,5,6,3,8,7,1,9]),([257,34,12,528,192],[0,2,4,5,6,3,8,9,1,7]),([257,34,20,72,640],[0,2,4,6,5,3,7,8,1,9]),([257,34,20,136,576],[0,2,4,6,5,3,8,7,1,9])]
theorem ar_8_40_ok : ar_8_40.all anrowOK = true := by decide +kernel
def ar_8_50 : List (List Nat × List Nat) := [([257,34,20,520,192],[0,2,4,6,5,3,8,9,1,7]),([257,34,68,24,640],[0,2,4,6,7,3,5,8,1,9]),([257,34,68,136,528],[0,2,4,6,8,3,5,7,1,9]),([257,34,68,520,144],[0,2,4,6,8,3,5,9,1,7]),([257,34,132,24,576],[0,2,4,6,7,3,8,5,1,9]),([257,34,132,72,528],[0,2,4,6,8,3,7,5,1,9]),([257,34,132,520,80],[0,2,4,6,8,3,9,5,1,7]),([257,34,516,24,192],[0,2,4,6,7,3,8,9,1,5]),([257,34,516,72,144],[0,2,4,6,8,3,7,9,1,5]),([257,34,516,136,80],[0,2,4,6,8,3,9,7,1,5])]
theorem ar_8_50_ok : ar_8_50.all anrowOK = true := by decide +kernel
def ar_8_60 : List (List Nat × List Nat) := [([257,66,12,48,640],[0,2,4,5,6,7,3,8,1,9]),([257,66,12,144,544],[0,2,4,5,6,8,3,7,1,9]),([257,66,12,528,160],[0,2,4,5,6,8,3,9,1,7]),([257,66,20,40,640],[0,2,4,6,5,7,3,8,1,9]),([257,66,20,136,544],[0,2,4,6,5,8,3,7,1,9]),([257,66,20,520,160],[0,2,4,6,5,8,3,9,1,7]),([257,66,36,24,640],[0,2,4,6,7,5,3,8,1,9]),([257,66,36,136,528],[0,2,4,6,8,5,3,7,1,9]),([257,66,36,520,144],[0,2,4,6,8,5,3,9,1,7]),([257,66,132,24,544],[0,2,4,6,7,8,3,5,1,9])]
theorem ar_8_60_ok : ar_8_60.all anrowOK = true := by decide +kernel
def ar_8_70 : List (List Nat × List Nat) := [([257,66,132,40,528],[0,2,4,6,8,7,3,5,1,9]),([257,66,132,520,48],[0,2,4,6,8,9,3,5,1,7]),([257,66,516,24,160],[0,2,4,6,7,8,3,9,1,5]),([257,66,516,40,144],[0,2,4,6,8,7,3,9,1,5]),([257,66,516,136,48],[0,2,4,6,8,9,3,7,1,5]),([257,130,12,48,576],[0,2,4,5,6,7,8,3,1,9]),([257,130,12,80,544],[0,2,4,5,6,8,7,3,1,9]),([257,130,12,528,96],[0,2,4,5,6,8,9,3,1,7]),([257,130,20,40,576],[0,2,4,6,5,7,8,3,1,9]),([257,130,20,72,544],[0,2,4,6,5,8,7,3,1,9])]
theorem ar_8_70_ok : ar_8_70.all anrowOK = true := by decide +kernel
def ar_8_80 : List (List Nat × List Nat) := [([257,130,20,520,96],[0,2,4,6,5,8,9,3,1,7]),([257,130,36,24,576],[0,2,4,6,7,5,8,3,1,9]),([257,130,36,72,528],[0,2,4,6,8,5,7,3,1,9]),([257,130,36,520,80],[0,2,4,6,8,5,9,3,1,7]),([257,130,68,24,544],[0,2,4,6,7,8,5,3,1,9]),([257,130,68,40,528],[0,2,4,6,8,7,5,3,1,9]),([257,130,68,520,48],[0,2,4,6,8,9,5,3,1,7]),([257,130,516,24,96],[0,2,4,6,7,8,9,3,1,5]),([257,130,516,40,80],[0,2,4,6,8,7,9,3,1,5]),([257,130,516,72,48],[0,2,4,6,8,9,7,3,1,5])]
theorem ar_8_80_ok : ar_8_80.all anrowOK = true := by decide +kernel
def ar_8_90 : List (List Nat × List Nat) := [([257,514,12,48,192],[0,2,4,5,6,7,8,9,1,3]),([257,514,12,80,160],[0,2,4,5,6,8,7,9,1,3]),([257,514,12,144,96],[0,2,4,5,6,8,9,7,1,3]),([257,514,20,40,192],[0,2,4,6,5,7,8,9,1,3]),([257,514,20,72,160],[0,2,4,6,5,8,7,9,1,3]),([257,514,20,136,96],[0,2,4,6,5,8,9,7,1,3]),([257,514,36,24,192],[0,2,4,6,7,5,8,9,1,3]),([257,514,36,72,144],[0,2,4,6,8,5,7,9,1,3]),([257,514,36,136,80],[0,2,4,6,8,5,9,7,1,3]),([257,514,68,24,160],[0,2,4,6,7,8,5,9,1,3])]
theorem ar_8_90_ok : ar_8_90.all anrowOK = true := by decide +kernel
def ar_8_100 : List (List Nat × List Nat) := [([257,514,68,40,144],[0,2,4,6,8,7,5,9,1,3]),([257,514,68,136,48],[0,2,4,6,8,9,5,7,1,3]),([257,514,132,24,96],[0,2,4,6,7,8,9,5,1,3]),([257,514,132,40,80],[0,2,4,6,8,7,9,5,1,3]),([257,514,132,72,48],[0,2,4,6,8,9,7,5,1,3])]
theorem ar_8_100_ok : ar_8_100.all anrowOK = true := by decide +kernel
def al_8 := ar_8_0 ++ ar_8_10 ++ ar_8_20 ++ ar_8_30 ++ ar_8_40 ++ ar_8_50 ++ ar_8_60 ++ ar_8_70 ++ ar_8_80 ++ ar_8_90 ++ ar_8_100
theorem al_8_cover : al_8.map Prod.fst = firstBranch 8 := by decide +kernel
theorem al_8_ok : al_8.all anrowOK = true := by simp only [al_8,List.all_append,Bool.and_self,ar_8_0_ok,ar_8_10_ok,ar_8_20_ok,ar_8_30_ok,ar_8_40_ok,ar_8_50_ok,ar_8_60_ok,ar_8_70_ok,ar_8_80_ok,ar_8_90_ok,ar_8_100_ok]
def ar_9_0 : List (List Nat × List Nat) := [([513,6,24,96,384],[0,2,3,4,5,6,7,8,9,1]),([513,6,24,160,320],[0,2,3,4,5,6,8,7,9,1]),([513,6,24,288,192],[0,2,3,4,5,6,8,9,7,1]),([513,6,40,80,384],[0,2,3,4,6,5,7,8,9,1]),([513,6,40,144,320],[0,2,3,4,6,5,8,7,9,1]),([513,6,40,272,192],[0,2,3,4,6,5,8,9,7,1]),([513,6,72,48,384],[0,2,3,4,6,7,5,8,9,1]),([513,6,72,144,288],[0,2,3,4,6,8,5,7,9,1]),([513,6,72,272,160],[0,2,3,4,6,8,5,9,7,1]),([513,6,136,48,320],[0,2,3,4,6,7,8,5,9,1])]
theorem ar_9_0_ok : ar_9_0.all anrowOK = true := by decide +kernel
def ar_9_10 : List (List Nat × List Nat) := [([513,6,136,80,288],[0,2,3,4,6,8,7,5,9,1]),([513,6,136,272,96],[0,2,3,4,6,8,9,5,7,1]),([513,6,264,48,192],[0,2,3,4,6,7,8,9,5,1]),([513,6,264,80,160],[0,2,3,4,6,8,7,9,5,1]),([513,6,264,144,96],[0,2,3,4,6,8,9,7,5,1]),([513,10,20,96,384],[0,2,4,3,5,6,7,8,9,1]),([513,10,20,160,320],[0,2,4,3,5,6,8,7,9,1]),([513,10,20,288,192],[0,2,4,3,5,6,8,9,7,1]),([513,10,36,80,384],[0,2,4,3,6,5,7,8,9,1]),([513,10,36,144,320],[0,2,4,3,6,5,8,7,9,1])]
theorem ar_9_10_ok : ar_9_10.all anrowOK = true := by decide +kernel
def ar_9_20 : List (List Nat × List Nat) := [([513,10,36,272,192],[0,2,4,3,6,5,8,9,7,1]),([513,10,68,48,384],[0,2,4,3,6,7,5,8,9,1]),([513,10,68,144,288],[0,2,4,3,6,8,5,7,9,1]),([513,10,68,272,160],[0,2,4,3,6,8,5,9,7,1]),([513,10,132,48,320],[0,2,4,3,6,7,8,5,9,1]),([513,10,132,80,288],[0,2,4,3,6,8,7,5,9,1]),([513,10,132,272,96],[0,2,4,3,6,8,9,5,7,1]),([513,10,260,48,192],[0,2,4,3,6,7,8,9,5,1]),([513,10,260,80,160],[0,2,4,3,6,8,7,9,5,1]),([513,10,260,144,96],[0,2,4,3,6,8,9,7,5,1])]
theorem ar_9_20_ok : ar_9_20.all anrowOK = true := by decide +kernel
def ar_9_30 : List (List Nat × List Nat) := [([513,18,12,96,384],[0,2,4,5,3,6,7,8,9,1]),([513,18,12,160,320],[0,2,4,5,3,6,8,7,9,1]),([513,18,12,288,192],[0,2,4,5,3,6,8,9,7,1]),([513,18,36,72,384],[0,2,4,6,3,5,7,8,9,1]),([513,18,36,136,320],[0,2,4,6,3,5,8,7,9,1]),([513,18,36,264,192],[0,2,4,6,3,5,8,9,7,1]),([513,18,68,40,384],[0,2,4,6,3,7,5,8,9,1]),([513,18,68,136,288],[0,2,4,6,3,8,5,7,9,1]),([513,18,68,264,160],[0,2,4,6,3,8,5,9,7,1]),([513,18,132,40,320],[0,2,4,6,3,7,8,5,9,1])]
theorem ar_9_30_ok : ar_9_30.all anrowOK = true := by decide +kernel
def ar_9_40 : List (List Nat × List Nat) := [([513,18,132,72,288],[0,2,4,6,3,8,7,5,9,1]),([513,18,132,264,96],[0,2,4,6,3,8,9,5,7,1]),([513,18,260,40,192],[0,2,4,6,3,7,8,9,5,1]),([513,18,260,72,160],[0,2,4,6,3,8,7,9,5,1]),([513,18,260,136,96],[0,2,4,6,3,8,9,7,5,1]),([513,34,12,80,384],[0,2,4,5,6,3,7,8,9,1]),([513,34,12,144,320],[0,2,4,5,6,3,8,7,9,1]),([513,34,12,272,192],[0,2,4,5,6,3,8,9,7,1]),([513,34,20,72,384],[0,2,4,6,5,3,7,8,9,1]),([513,34,20,136,320],[0,2,4,6,5,3,8,7,9,1])]
theorem ar_9_40_ok : ar_9_40.all anrowOK = true := by decide +kernel
def ar_9_50 : List (List Nat × List Nat) := [([513,34,20,264,192],[0,2,4,6,5,3,8,9,7,1]),([513,34,68,24,384],[0,2,4,6,7,3,5,8,9,1]),([513,34,68,136,272],[0,2,4,6,8,3,5,7,9,1]),([513,34,68,264,144],[0,2,4,6,8,3,5,9,7,1]),([513,34,132,24,320],[0,2,4,6,7,3,8,5,9,1]),([513,34,132,72,272],[0,2,4,6,8,3,7,5,9,1]),([513,34,132,264,80],[0,2,4,6,8,3,9,5,7,1]),([513,34,260,24,192],[0,2,4,6,7,3,8,9,5,1]),([513,34,260,72,144],[0,2,4,6,8,3,7,9,5,1]),([513,34,260,136,80],[0,2,4,6,8,3,9,7,5,1])]
theorem ar_9_50_ok : ar_9_50.all anrowOK = true := by decide +kernel
def ar_9_60 : List (List Nat × List Nat) := [([513,66,12,48,384],[0,2,4,5,6,7,3,8,9,1]),([513,66,12,144,288],[0,2,4,5,6,8,3,7,9,1]),([513,66,12,272,160],[0,2,4,5,6,8,3,9,7,1]),([513,66,20,40,384],[0,2,4,6,5,7,3,8,9,1]),([513,66,20,136,288],[0,2,4,6,5,8,3,7,9,1]),([513,66,20,264,160],[0,2,4,6,5,8,3,9,7,1]),([513,66,36,24,384],[0,2,4,6,7,5,3,8,9,1]),([513,66,36,136,272],[0,2,4,6,8,5,3,7,9,1]),([513,66,36,264,144],[0,2,4,6,8,5,3,9,7,1]),([513,66,132,24,288],[0,2,4,6,7,8,3,5,9,1])]
theorem ar_9_60_ok : ar_9_60.all anrowOK = true := by decide +kernel
def ar_9_70 : List (List Nat × List Nat) := [([513,66,132,40,272],[0,2,4,6,8,7,3,5,9,1]),([513,66,132,264,48],[0,2,4,6,8,9,3,5,7,1]),([513,66,260,24,160],[0,2,4,6,7,8,3,9,5,1]),([513,66,260,40,144],[0,2,4,6,8,7,3,9,5,1]),([513,66,260,136,48],[0,2,4,6,8,9,3,7,5,1]),([513,130,12,48,320],[0,2,4,5,6,7,8,3,9,1]),([513,130,12,80,288],[0,2,4,5,6,8,7,3,9,1]),([513,130,12,272,96],[0,2,4,5,6,8,9,3,7,1]),([513,130,20,40,320],[0,2,4,6,5,7,8,3,9,1]),([513,130,20,72,288],[0,2,4,6,5,8,7,3,9,1])]
theorem ar_9_70_ok : ar_9_70.all anrowOK = true := by decide +kernel
def ar_9_80 : List (List Nat × List Nat) := [([513,130,20,264,96],[0,2,4,6,5,8,9,3,7,1]),([513,130,36,24,320],[0,2,4,6,7,5,8,3,9,1]),([513,130,36,72,272],[0,2,4,6,8,5,7,3,9,1]),([513,130,36,264,80],[0,2,4,6,8,5,9,3,7,1]),([513,130,68,24,288],[0,2,4,6,7,8,5,3,9,1]),([513,130,68,40,272],[0,2,4,6,8,7,5,3,9,1]),([513,130,68,264,48],[0,2,4,6,8,9,5,3,7,1]),([513,130,260,24,96],[0,2,4,6,7,8,9,3,5,1]),([513,130,260,40,80],[0,2,4,6,8,7,9,3,5,1]),([513,130,260,72,48],[0,2,4,6,8,9,7,3,5,1])]
theorem ar_9_80_ok : ar_9_80.all anrowOK = true := by decide +kernel
def ar_9_90 : List (List Nat × List Nat) := [([513,258,12,48,192],[0,2,4,5,6,7,8,9,3,1]),([513,258,12,80,160],[0,2,4,5,6,8,7,9,3,1]),([513,258,12,144,96],[0,2,4,5,6,8,9,7,3,1]),([513,258,20,40,192],[0,2,4,6,5,7,8,9,3,1]),([513,258,20,72,160],[0,2,4,6,5,8,7,9,3,1]),([513,258,20,136,96],[0,2,4,6,5,8,9,7,3,1]),([513,258,36,24,192],[0,2,4,6,7,5,8,9,3,1]),([513,258,36,72,144],[0,2,4,6,8,5,7,9,3,1]),([513,258,36,136,80],[0,2,4,6,8,5,9,7,3,1]),([513,258,68,24,160],[0,2,4,6,7,8,5,9,3,1])]
theorem ar_9_90_ok : ar_9_90.all anrowOK = true := by decide +kernel
def ar_9_100 : List (List Nat × List Nat) := [([513,258,68,40,144],[0,2,4,6,8,7,5,9,3,1]),([513,258,68,136,48],[0,2,4,6,8,9,5,7,3,1]),([513,258,132,24,96],[0,2,4,6,7,8,9,5,3,1]),([513,258,132,40,80],[0,2,4,6,8,7,9,5,3,1]),([513,258,132,72,48],[0,2,4,6,8,9,7,5,3,1])]
theorem ar_9_100_ok : ar_9_100.all anrowOK = true := by decide +kernel
def al_9 := ar_9_0 ++ ar_9_10 ++ ar_9_20 ++ ar_9_30 ++ ar_9_40 ++ ar_9_50 ++ ar_9_60 ++ ar_9_70 ++ ar_9_80 ++ ar_9_90 ++ ar_9_100
theorem al_9_cover : al_9.map Prod.fst = firstBranch 9 := by decide +kernel
theorem al_9_ok : al_9.all anrowOK = true := by simp only [al_9,List.all_append,Bool.and_self,ar_9_0_ok,ar_9_10_ok,ar_9_20_ok,ar_9_30_ok,ar_9_40_ok,ar_9_50_ok,ar_9_60_ok,ar_9_70_ok,ar_9_80_ok,ar_9_90_ok,ar_9_100_ok]
theorem via_al {X : List Nat} {j : Nat} {T : List (List Nat × List Nat)}
    (hc : T.map Prod.fst = firstBranch j) (hr : T.all anrowOK = true) (hx : X ∈ firstBranch j) :
    ∃ P, normAP X P = true := by
  rw [← hc,List.mem_map] at hx
  obtain ⟨⟨Y,P⟩,hy,rfl⟩ := hx
  exact ⟨P,List.all_eq_true.mp hr _ hy⟩
theorem first_norm_ok (A : List Nat) (h : A ∈ matchings 5 (List.range 10)) : ∃ P, normAP A P = true := by
  change A ∈ (List.range' 1 9).flatMap firstBranch at h
  obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp h
  have hj' : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
    simp at hj
    omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_al al_1_cover al_1_ok ha
  · exact via_al al_2_cover al_2_ok ha
  · exact via_al al_3_cover al_3_ok ha
  · exact via_al al_4_cover al_4_ok ha
  · exact via_al al_5_cover al_5_ok ha
  · exact via_al al_6_cover al_6_ok ha
  · exact via_al al_7_cover al_7_ok ha
  · exact via_al al_8_cover al_8_ok ha
  · exact via_al al_9_cover al_9_ok ha
#print axioms first_norm_ok
theorem ends_fin : ∀ i j : Fin 10, i≠j →
    ends (2^i.val+2^j.val) = (if i.val<j.val then [i.val,j.val] else [j.val,i.val]) := by decide +kernel
theorem remask_pair (P : List Nat) {i j : Nat} (hi : i<10) (hj : j<10) (hne : i≠j) :
    remask P (2^i+2^j)=2^(P[i]?.getD 10)+2^(P[j]?.getD 10) := by
  have he := ends_fin ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hne (congrArg Fin.val he))
  simp only [remask,he]
  by_cases h : i<j <;> simp [h,Nat.add_comm]
def reordered [Inhabited α] (U : List α) (P : List Nat) :=
  (List.range 10).map (fun j => label U (P.idxOf j))
theorem perm_facts {P : List Nat} (hp : permOK P = true) :
    P.length=10 ∧ (∀ i ∈ P, i<10) ∧ (∀ i, i<10 → i∈P) ∧ P.Nodup := by
  simp only [permOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.mem_range] at hp
  exact ⟨hp.1.1.1,hp.1.1.2,hp.1.2,hp.2⟩
theorem reorder_ok [Inhabited α] [DecidableEq α] {U : List α} {P : List Nat}
    (hn : U.Nodup) (hu : U.length=10) (hp : permOK P = true) :
    (reordered U P).Nodup ∧ (reordered U P).length=10 ∧ U ⊆ reordered U P ∧
    (∀ x ∈ U, (reordered U P).idxOf x = P[U.idxOf x]?.getD 10) := by
  obtain ⟨hpl,hlt,hmem,hpn⟩ := perm_facts hp
  have hpi (i : Nat) (hi : i<10) : P.idxOf i < U.length := by
    rw [hu,← hpl]; exact List.idxOf_lt_length_iff.mpr (hmem i hi)
  have hNd : (reordered U P).Nodup := by
    rw [reordered,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (List.nodup_range (n:=10))).imp_of_mem
    intro x y hx hy hxy he
    have hs : P.idxOf x=P.idxOf y := by
      simpa only [idx_label hn (hpi _ (List.mem_range.mp hx)),idx_label hn (hpi _ (List.mem_range.mp hy))] using congrArg U.idxOf he
    exact hxy (ix_inj (hmem _ (List.mem_range.mp hx)) (hmem _ (List.mem_range.mp hy)) hs)
  have hl : (reordered U P).length=10 := by simp [reordered]
  have hhit (x : α) (hx : x∈U) :
      ∃ j, ∃ hj : j < (reordered U P).length, (reordered U P)[j] = x ∧ j = P[U.idxOf x]?.getD 10 := by
    have hi := List.idxOf_lt_length_iff.mpr hx
    have hip : U.idxOf x < P.length := by omega
    let j := P[U.idxOf x]
    have hj10 : j<10 := hlt _ (List.getElem_mem hip)
    have hji : P.idxOf j = U.idxOf x := hpn.idxOf_getElem _ hip
    refine ⟨j,by omega,?_,by simp [j,List.getElem?_eq_getElem hip]⟩
    simp [reordered,List.getElem_map,j,hji,label_idx hx]
  refine ⟨hNd,hl,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,he,_⟩ := hhit x hx
    exact he ▸ List.getElem_mem hj
  · intro x hx
    obtain ⟨j,hj,he,hh⟩ := hhit x hx
    rw [← hh,← he]
    exact hNd.idxOf_getElem j hj
theorem reorder_rep [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α}
    {E P : List Nat} (hn : U.Nodup) (hu : U.length=10) (hp : permOK P = true)
    (hs : M.support ⊆ U) (hr : represents U M E) :
    represents (reordered U P) M (E.map (remask P)) := by
  have hi := (reorder_ok hn hu hp).2.2.2
  have step (x y : α) (hxy : mateRel M x y) :
      remask P (2^(U.idxOf x)+2^(U.idxOf y)) =
      2^((reordered U P).idxOf x)+2^((reordered U P).idxOf y) := by
    have hx := hs (mate_support hxy).1
    have hy := hs (mate_support hxy).2
    have hne : U.idxOf x≠U.idxOf y := by
      obtain ⟨_,_,_,_,hh⟩ := hxy
      exact fun h => hh (ix_inj hx hy h)
    rw [remask_pair P (hu ▸ List.idxOf_lt_length_iff.mpr hx) (hu ▸ List.idxOf_lt_length_iff.mpr hy) hne,hi x hx,hi y hy]
  intro d
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,y,hxy,rfl⟩ := (hr q).mp hq
    exact ⟨x,y,hxy,step x y hxy⟩
  · rintro ⟨x,y,hxy,rfl⟩
    exact List.mem_map.mpr ⟨_,(hr _).mpr ⟨x,y,hxy,rfl⟩,step x y hxy⟩
theorem sameSet_iff {E F : List Nat} : sameSet E F = true ↔ ∀ d, d∈E ↔ d∈F := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨h,k⟩ d
    exact ⟨h d,k d⟩
  · intro h
    exact ⟨fun d => (h d).mp,fun d => (h d).mpr⟩
theorem transport_rep [DecidableEq α] {U : List α} {M : Matching α} {E F : List Nat}
    (hr : represents U M E) (h : sameSet E F = true) : represents U M F :=
  fun d => ((sameSet_iff.mp h d).symm).trans (hr d)
theorem disjoint_codes [Inhabited α] [DecidableEq α] {U : List α} {M N : Matching α} {E F : List Nat}
    (hs : M.support ⊆ U) (hs' : N.support ⊆ U) (he : represents U M E) (hf : represents U N F)
    (hsep : EdgeSeparate M N) : ∀ d∈E, d∉F := by
  intro d hd hdf
  obtain ⟨p,hp,hp'⟩ := lift_edge hs he hd
  obtain ⟨q,hq,hq'⟩ := lift_edge hs' hf hdf
  obtain ⟨x,y,h⟩ := pair_list (M.pair _ hp).1
  have hn : x≠y := by simpa [h] using (M.pair _ hp).2
  have hx : x∈p := by simp [h]
  have hy : y∈p := by simp [h]
  have xs := hs (List.mem_flatMap.mpr ⟨p,hp,hx⟩)
  have ys := hs (List.mem_flatMap.mpr ⟨p,hp,hy⟩)
  exact hn (hsep p hp q hq x y hx hy ((hq' _ xs).mpr ((hp' _ xs).mp hx)) ((hq' _ ys).mpr ((hp' _ ys).mp hy)))
theorem physical_two_normal [Inhabited α] [DecidableEq α] {U : List α} (A B : Matching α)
    (hn : U.Nodup) (hu : U.length=10) (ha : A.support ⊆ U) (hb : B.support ⊆ U)
    (h5a : A.blocks.length=5) (h5b : B.blocks.length=5) (hs : EdgeSeparate A B) :
    ∃ V : List α, V.Nodup ∧ V.length=10 ∧ U ⊆ V ∧ represents V A a ∧
      ∃ t : Bool, represents V B (if t then b46 else b10) := by
  obtain ⟨E,he,hr⟩ := physical_enumeration hn hu ha h5a
  obtain ⟨Q,hE⟩ := first_norm_ok E he
  simp only [normAP,Bool.and_eq_true] at hE
  let U1 := reordered U Q
  obtain ⟨hn1,hu1,h01,_⟩ := reorder_ok hn hu hE.1
  have hA1 : represents U1 A a := transport_rep (reorder_rep hn hu hE.1 ha hr) hE.2
  have ha1 : A.support ⊆ U1 := fun _ hx => h01 (ha hx)
  have hb1 : B.support ⊆ U1 := fun _ hx => h01 (hb hx)
  obtain ⟨F,hf,hfR⟩ := physical_enumeration hn1 hu1 hb1 h5b
  have hF : F ∈ eligibleB := by
    apply List.mem_filter.mpr
    refine ⟨hf,List.all_eq_true.mpr ?_⟩
    intro d hd
    have h := disjoint_codes hb1 ha1 hfR hA1 hs.symm d hd
    simp [h]
  obtain ⟨P,t,hp⟩ := all_B_normalize F hF
  simp only [normOK,Bool.and_eq_true] at hp
  obtain ⟨hn2,hu2,h12,_⟩ := reorder_ok hn1 hu1 hp.1.1
  exact ⟨_,hn2,hu2,(fun _ hx => h12 (h01 hx)),
    transport_rep (reorder_rep hn1 hu1 hp.1.1 ha1 hA1) hp.1.2,
    t,transport_rep (reorder_rep hn1 hu1 hp.1.1 hb1 hfR) hp.2⟩
theorem physical_rainbow [Inhabited α] [DecidableEq α] {U : List α} (hn : U.Nodup) (hu : U.length=10)
    (A B C D : Matching α) (ha : A.support ⊆ U) (hb : B.support ⊆ U) (hc : C.support ⊆ U) (hd : D.support ⊆ U)
    (h5a : A.blocks.length=5) (h5b : B.blocks.length=5) (h5c : C.blocks.length=5) (h5d : D.blocks.length=5)
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D) :
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s := by
  obtain ⟨V,hv,hvlen,huv,hA,t,hB⟩ := physical_two_normal A B hn hu ha hb h5a h5b hab
  have haV : A.support ⊆ V := fun _ hx => huv (ha hx)
  have hbV : B.support ⊆ V := fun _ hx => huv (hb hx)
  have hcV : C.support ⊆ V := fun _ hx => huv (hc hx)
  have hdV : D.support ⊆ V := fun _ hx => huv (hd hx)
  obtain ⟨CE,hCE,hC⟩ := physical_enumeration hv hvlen hcV h5c
  obtain ⟨DE,hDE,hD⟩ := physical_enumeration hv hvlen hdV h5d
  let BE := if t then b46 else b10
  have hBE : BE = b10 ∨ BE = b46 := by cases t <;> simp [BE]
  have hCE' : CE∈eligible BE := by
    refine List.mem_filter.mpr ⟨hCE,List.all_eq_true.mpr ?_⟩
    intro d hd'
    have h1 := disjoint_codes hcV haV hC hA hac.symm d hd'
    have h2 := disjoint_codes hcV hbV hC hB hbc.symm d hd'
    simp [BE,h1,h2]
  have hDE' (d : Nat) (hd' : d∈DE) : admiss a BE CE d = true := by
    have h1 := disjoint_codes hdV haV hD hA had.symm d hd'
    have h2 := disjoint_codes hdV hbV hD hB hbd.symm d hd'
    have h3 := disjoint_codes hdV hcV hD hC hcd.symm d hd'
    simp [admiss,BE,h1,h2,h3]
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ := rainbow_canonical_D hBE hCE' hDE hDE'
  obtain ⟨x,hx,hX⟩ := lift_edge haV hA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hbV hB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hcV hC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hdV hD hs
  have sx : x ⊆ V := fun _ hk => haV (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y ⊆ V := fun _ hk => hbV (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z ⊆ V := fun _ hk => hcV (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩
#print axioms physical_rainbow
def edgeMask [DecidableEq α] (U : List α) (p : List α) : Nat :=
  match p with
  | x::y::_ => 2^(U.idxOf x)+2^(U.idxOf y)
  | _ => 0
theorem represented_by_blocks [DecidableEq α] (U : List α) (D : Matching α) :
    represents U D (D.blocks.map (edgeMask U)) := by
  intro d
  constructor
  · intro hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨x,y,hp'⟩ := pair_list (D.pair _ hp).1
    have hn : x≠y := by simpa [hp'] using (D.pair _ hp).2
    exact ⟨x,y,⟨p,hp,by simp [hp'],by simp [hp'],hn⟩,by simp [hp',edgeMask]⟩
  · rintro ⟨x,y,⟨p,hp,hxp,hyp,hxy⟩,rfl⟩
    obtain ⟨u,v,hh⟩ := pair_list (D.pair _ hp).1
    refine List.mem_map.mpr ⟨p,hp,?_⟩
    rw [hh,edgeMask]
    simp only [hh,List.mem_cons,List.not_mem_nil,or_false] at hxp hyp
    rcases hxp with rfl|rfl <;> rcases hyp with rfl|rfl <;> first | exact (hxy rfl).elim | exact rfl | exact Nat.add_comm _ _
theorem pair_mem_masks {i j : Nat} (hi : i<10) (hj : j<10) (hn : i≠j) :
    2^i+2^j∈pairs := by
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · rw [Nat.add_comm]
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩⟩
theorem pair_hit {i j : Nat} (hn : i≠j) : hit i (2^i+2^j)=true := by
  simp only [hit,bne_iff_ne]
  intro h
  have hb := congrArg (fun n : Nat=>n.testBit i) h
  simp [Nat.testBit_and,pair_bit hn] at hb
def badEdges (B C : List Nat) := pairs.filter (fun d=>admiss a B C d && !(triple a B C d))
def hasDisjoint : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, E => E.any (fun d => hasDisjoint k (E.filter (sep d)))
theorem hasDisjoint_complete {D E : List Nat} (hs : D⊆E)
    (hn : D.Pairwise (fun x y=>sep x y=true)) :
    hasDisjoint D.length E=true := by
  induction D generalizing E with
  | nil => rfl
  | cons d D ih =>
    have h := List.pairwise_cons.mp hn
    exact List.any_eq_true.mpr ⟨d,hs List.mem_cons_self,
      ih (fun p hp=>List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem _ hp),h.1 p hp⟩) h.2⟩
theorem no_bad_matching_rainbow {B C D : List Nat} {k : Nat}
    (hcert : hasDisjoint k (badEdges B C)=false)
    (hk : k≤D.length) (hD : D.Pairwise (fun x y=>sep x y=true))
    (hE : D⊆pairs) (ha : ∀ d∈D, admiss a B C d=true) :
    ∃ p∈a,∃ q∈B,∃ r∈C,∃ d∈D,
      sep p q=true ∧ sep p r=true ∧ sep p d=true ∧ sep q r=true ∧ sep q d=true ∧ sep r d=true := by
  have good : ∃ d∈D,triple a B C d=true := by
    apply Classical.byContradiction
    intro hn
    have hs : D⊆badEdges B C := by
      intro d hd
      have hu : triple a B C d=false := by
        cases h : triple a B C d
        · rfl
        · exact False.elim (hn ⟨d,hd,h⟩)
      exact List.mem_filter.mpr ⟨hE hd,by simp [ha d hd,hu]⟩
    have htake : k=(D.take k).length := by simp [Nat.min_eq_left hk]
    have ht := (List.take_sublist k D)
    have H := hasDisjoint_complete (fun p hp=>hs (ht.subset hp)) (hD.sublist ht)
    rw [←htake,hcert] at H
    contradiction
  obtain ⟨d,hd,hT⟩ := good
  obtain ⟨p,hp,hp'⟩ := List.any_eq_true.mp hT
  simp only [Bool.and_eq_true] at hp'
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp hp'.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  exact ⟨p,hp,q,hq,r,hr,d,hd,hq'.1.1,hr'.1.1,hp'.1,hr'.1.2,hq'.1.2,hr'.2⟩
def nearMatchings := (matchings 5 (List.range 10)).flatMap (fun L=>L.map L.erase)
def nearEligible (B : List Nat) := nearMatchings.filter (fun C=>C.all fun x=>!(a.contains x||B.contains x))

private theorem mem_filter_not_mem {α : Type} [DecidableEq α] {x : α} {U V : List α} :
    x∈U.filter (fun x=>decide (x∉V)) ↔ x∈U ∧ x∉V := by simp
theorem physical_almost_perfect_extension [DecidableEq α] {U : List α} (A : Matching α)
    (hn : U.Nodup) (hl : U.length=10) (hs : A.support⊆U) (ha : A.blocks.length=4) :
    ∃ p : List α, ∃ A' : Matching α, A'.blocks=p::A.blocks ∧ A'.blocks.length=5 ∧
      A'.support⊆U ∧ Disjoint p A.support := by
  let p := U.filter (fun x=>decide (x∉A.support))
  have hpN : p.Nodup := List.filter_sublist.nodup hn
  have hpS : p⊆U := List.filter_sublist.subset
  have hpDis (x : α) (hx : x∈p) : x∉A.support := (mem_filter_not_mem.mp hx).2
  have hN : (A.support++p).Nodup := List.nodup_append.mpr ⟨A.support_nodup,hpN,fun x hx y hy eq =>
    hpDis y hy (eq ▸ hx)⟩
  have hpPerm : (A.support++p).Perm U := by
    apply (List.perm_ext_iff_of_nodup hN hn).mpr
    intro x
    constructor
    · intro hx
      exact (List.mem_append.mp hx).elim (fun h=>hs h) (fun h=>hpS h)
    · intro hx
      by_cases h : x∈A.support
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (mem_filter_not_mem.mpr ⟨hx,h⟩)
  have hpL : p.length=2 := by
    have h := hpPerm.length_eq
    rw [List.length_append,Matching.support_length,ha,hl] at h
    omega
  have hpsupp (e : List α) (he : e∈A.blocks) : e⊆A.support :=
    fun _ h=>List.mem_flatMap.mpr ⟨e,he,h⟩
  have hpA : p∉A.blocks := by
    intro hh
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil p (by
      intro eq
      rw [eq] at hpL
      contradiction)
    exact hpDis y hy (hpsupp p hh hy)
  let Af : Matching α := ⟨p::A.blocks,List.nodup_cons.mpr ⟨hpA,A.nodup⟩,
    (fun e he=>(List.mem_cons.mp he).elim (fun hh=>hh.symm ▸ ⟨hpL,hpN⟩) (A.pair e)),
    (fun e he f hf hne=>by
      rcases List.mem_cons.mp he with rfl|he
      · rcases List.mem_cons.mp hf with rfl|hf
        · exact False.elim (hne rfl)
        · exact (fun x hx hy=> hpDis x hx (hpsupp f hf hy))
      · rcases List.mem_cons.mp hf with rfl|hf
        · exact (fun x hx hy=> hpDis x hy (hpsupp e he hx))
        · exact A.apart e he f hf hne)⟩
  refine ⟨p,Af,rfl,by simp [Af,ha],?_,hpDis⟩
  intro x hx
  change x∈(p++A.support) at hx
  exact (List.mem_append.mp hx).elim (fun h=>hpS h) (fun h=>hs h)

theorem enumeration_all_nodup : (matchings 5 (List.range 10)).all (fun E=>decide E.Nodup)=true := by decide +kernel
theorem physical_near_enumeration [Inhabited α] [DecidableEq α] {U : List α} {A : Matching α}
    (hn : U.Nodup) (hl : U.length=10) (hs : A.support⊆U) (ha : A.blocks.length=4) :
    ∃ L∈nearMatchings,represents U A L := by
  obtain ⟨p,M,hm,hm5,hMS,hDis⟩ := physical_almost_perfect_extension A hn hl hs ha
  have hp : p∈M.blocks := by simp [hm]
  obtain ⟨x,y,he⟩ := pair_list (M.pair _ hp).1
  have hne : x≠y := by simpa [he] using (M.pair _ hp).2
  have hxp : x∈p := by simp [he]
  have hyp : y∈p := by simp [he]
  let d := 2^(U.idxOf x)+2^(U.idxOf y)
  obtain ⟨E,hE,hR⟩ := physical_enumeration hn hl hMS hm5
  have hd : d∈E := (hR d).mpr ⟨x,y,⟨p,hp,hxp,hyp,hne⟩,rfl⟩
  have hN := decide_eq_true_eq.mp (List.all_eq_true.mp enumeration_all_nodup E hE)
  refine ⟨E.erase d,List.mem_flatMap.mpr ⟨E,hE,List.mem_map.mpr ⟨d,hd,rfl⟩⟩,?_⟩
  intro w
  constructor
  · intro hw
    have hh := hN.mem_erase_iff.mp hw
    obtain ⟨u,v,⟨q,hq,hu,hv,huv⟩,hW⟩ := (hR w).mp hh.2
    rw [hm,List.mem_cons] at hq
    rcases hq with rfl|hq
    · have hU : u=x ∨ u=y := by simpa [he] using hu
      have hV : v=x ∨ v=y := by simpa [he] using hv
      exfalso
      apply hh.1
      rcases hU with rfl|rfl <;> rcases hV with rfl|rfl
      · exact False.elim (huv rfl)
      · exact hW
      · exact hW.trans (Nat.add_comm _ _)
      · exact False.elim (huv rfl)
    · exact ⟨u,v,⟨q,hq,hu,hv,huv⟩,hW⟩
  · rintro ⟨u,v,⟨q,hq,hu,hv,huv⟩,rfl⟩
    apply hN.mem_erase_iff.mpr
    constructor
    · intro heq
      have huA : u∈A.support := List.mem_flatMap.mpr ⟨q,hq,hu⟩
      have hvA : v∈A.support := List.mem_flatMap.mpr ⟨q,hq,hv⟩
      have hxU := hMS (List.mem_flatMap.mpr ⟨p,hp,hxp⟩)
      have hyU := hMS (List.mem_flatMap.mpr ⟨p,hp,hyp⟩)
      have hneq : U.idxOf u≠U.idxOf v := fun e => huv (ix_inj (hs huA) (hs hvA) e)
      have hneq' : U.idxOf x≠U.idxOf y := fun e => hne (ix_inj hxU hyU e)
      have hnU : U.idxOf x≠U.idxOf u := fun e => hDis x hxp ((ix_inj hxU (hs huA) e).symm ▸ huA)
      have hnV : U.idxOf y≠U.idxOf u := fun e => hDis y hyp ((ix_inj hyU (hs huA) e).symm ▸ huA)
      have H := congrArg (fun n : Nat=>n.testBit (U.idxOf u)) heq
      simp [d,pair_bit hneq,pair_bit hneq',hnU,hnV] at H
    · exact (hR _).mpr ⟨u,v,⟨q,hm.symm ▸ List.mem_cons_of_mem _ hq,hu,hv,huv⟩,rfl⟩
#print axioms physical_near_enumeration

theorem edgeMask_bit_iff [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α}
    (hs : M.support⊆U) {p : List α} (hp : p∈M.blocks) (i : Nat) :
    (edgeMask U p).testBit i=true ↔ ∃ x∈p,U.idxOf x=i := by
  obtain ⟨u,v,hh⟩ := pair_list (M.pair _ hp).1
  have hU : u∈p := by simp [hh]
  have hV : v∈p := by simp [hh]
  have hn : u≠v := by simpa [hh] using (M.pair _ hp).2
  have hUV : U.idxOf u≠U.idxOf v := fun h=>hn
    (ix_inj (hs (List.mem_flatMap.mpr ⟨p,hp,hU⟩)) (hs (List.mem_flatMap.mpr ⟨p,hp,hV⟩)) h)
  simp only [hh,edgeMask,pair_bit hUV,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h)
    · exact ⟨u,Or.inl rfl,h⟩
    · exact ⟨v,Or.inr rfl,h⟩
  · rintro ⟨x,rfl|rfl,h⟩
    · exact Or.inl h
    · exact Or.inr h
theorem matching_edgeMasks_separate [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α}
    (hs : M.support⊆U) : (M.blocks.map (edgeMask U)).Pairwise (fun x y=>sep x y=true) := by
  rw [List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp M.nodup).imp_of_mem
  intro p q hp hq hn
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨hP,hQ⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨x,hxp,hxi⟩ := (edgeMask_bit_iff hs hp i).mp hP
  obtain ⟨y,hyq,hyi⟩ := (edgeMask_bit_iff hs hq i).mp hQ
  have eq := ix_inj (hs (List.mem_flatMap.mpr ⟨p,hp,hxp⟩)) (hs (List.mem_flatMap.mpr ⟨q,hq,hyq⟩))
    (hxi.trans hyi.symm)
  exact M.apart p hp q hq hn x hxp (eq.symm ▸ hyq)
theorem represented_masks_in_pairs [Inhabited α] [DecidableEq α] {U : List α} {M : Matching α}
    (hU : U.length=10) (hs : M.support⊆U) {D : List Nat} (hr : represents U M D) : D⊆pairs := by
  intro d hd
  obtain ⟨x,y,hxy,rfl⟩ := (hr d).mp hd
  have hx := hs (mate_support hxy).1
  have hy := hs (mate_support hxy).2
  obtain ⟨_,_,_,_,hn⟩ := hxy
  exact pair_mem_masks (hU ▸ List.idxOf_lt_length_iff.mpr hx) (hU ▸ List.idxOf_lt_length_iff.mpr hy)
    (fun he=>hn (ix_inj hx hy he))

def DeficitTwoRows : Prop :=
  ∀ (near : Bool) (B C : List Nat), (B=b10 ∨ B=b46) →
    C∈(if near then nearEligible B else eligible B) →
    hasDisjoint (if near then 4 else 3) (badEdges B C)=false
theorem physical_deficit_two [Inhabited α] [DecidableEq α] (hFinite : DeficitTwoRows)
    {U : List α} (hn : U.Nodup) (hu : U.length=10)
    (near : Bool) (A B C D : Matching α)
    (ha : A.support ⊆ U) (hb : B.support ⊆ U) (hc : C.support ⊆ U) (hd : D.support ⊆ U)
    (h5a : A.blocks.length=5) (h5b : B.blocks.length=5)
    (hcLen : C.blocks.length=(if near then 4 else 5))
    (hdLen : (if near then 4 else 3)≤D.blocks.length)
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D) :
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s := by
  obtain ⟨V,hv,hvlen,huv,hA,t,hB⟩ := physical_two_normal A B hn hu ha hb h5a h5b hab
  have haV : A.support ⊆ V := fun _ hx => huv (ha hx)
  have hbV : B.support ⊆ V := fun _ hx => huv (hb hx)
  have hcV : C.support ⊆ V := fun _ hx => huv (hc hx)
  have hdV : D.support ⊆ V := fun _ hx => huv (hd hx)
  have hCE : ∃ L∈(if near then nearMatchings else matchings 5 (List.range 10)), represents V C L := by
    cases near
    · exact physical_enumeration hv hvlen hcV hcLen
    · exact physical_near_enumeration hv hvlen hcV hcLen
  obtain ⟨CE,hCE,hC⟩ := hCE
  let DE := D.blocks.map (edgeMask V)
  have hD : represents V D DE := represented_by_blocks V D
  let BE := if t then b46 else b10
  have hBE : BE = b10 ∨ BE = b46 := by cases t <;> simp [BE]
  have hC_adm : CE.all (fun d=>!(a.contains d||BE.contains d))=true := by
    apply List.all_eq_true.mpr
    intro d hd'
    have h1 := disjoint_codes hcV haV hC hA hac.symm d hd'
    have h2 := disjoint_codes hcV hbV hC hB hbc.symm d hd'
    simp [BE,h1,h2]
  have hCp : CE∈(if near then nearEligible BE else eligible BE) := by
    cases near <;> exact List.mem_filter.mpr ⟨hCE,hC_adm⟩
  have hDE' (d : Nat) (hd' : d∈DE) : admiss a BE CE d = true := by
    have h1 := disjoint_codes hdV haV hD hA had.symm d hd'
    have h2 := disjoint_codes hdV hbV hD hB hbd.symm d hd'
    have h3 := disjoint_codes hdV hcV hD hC hcd.symm d hd'
    simp [admiss,BE,h1,h2,h3]
  have hLen : (if near then 4 else 3)≤DE.length := by simpa only [DE,List.length_map] using hdLen
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ :=
    no_bad_matching_rainbow (hFinite near BE CE hBE hCp) hLen (matching_edgeMasks_separate hdV)
      (represented_masks_in_pairs hvlen hdV hD) hDE'
  obtain ⟨x,hx,hX⟩ := lift_edge haV hA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hbV hB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hcV hC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hdV hD hs
  have sx : x ⊆ V := fun _ hk => haV (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y ⊆ V := fun _ hk => hbV (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z ⊆ V := fun _ hk => hcV (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩
#print axioms physical_deficit_two
def labelValue (P : List Nat) (i : Nat) := P[i]?.getD 10
def PairDomain : List (Nat×Nat) := (List.range 10).flatMap fun i =>
  ((List.range 10).filter (· != i)).map fun j => (i,j)
def pinCheck (r : (Nat×Nat) × (Nat × List Nat)) :=
  permOK r.2.2 && sameSet (a.map (remask r.2.2)) a &&
    (r.2.1 == 1 || r.2.1 == 2) &&
    (labelValue r.2.2 r.1.1 == 0) && (labelValue r.2.2 r.1.2 == r.2.1)
def pins_0 : List ((Nat×Nat) × (Nat × List Nat)) := [((0,1),(1,[0,1,2,3,4,5,6,7,8,9])),((0,2),(2,[0,1,2,3,4,5,6,7,8,9])),((0,3),(2,[0,1,3,2,4,5,6,7,8,9])),((0,4),(2,[0,1,4,5,2,3,6,7,8,9])),((0,5),(2,[0,1,4,5,3,2,6,7,8,9])),((0,6),(2,[0,1,4,5,6,7,2,3,8,9])),((0,7),(2,[0,1,4,5,6,7,3,2,8,9])),((0,8),(2,[0,1,4,5,6,7,8,9,2,3])),((0,9),(2,[0,1,4,5,6,7,8,9,3,2])),((1,0),(1,[1,0,2,3,4,5,6,7,8,9])),((1,2),(2,[1,0,2,3,4,5,6,7,8,9])),((1,3),(2,[1,0,3,2,4,5,6,7,8,9]))]
theorem pins_0_pass : pins_0.all pinCheck = true := by decide +kernel
def pins_12 : List ((Nat×Nat) × (Nat × List Nat)) := [((1,4),(2,[1,0,4,5,2,3,6,7,8,9])),((1,5),(2,[1,0,4,5,3,2,6,7,8,9])),((1,6),(2,[1,0,4,5,6,7,2,3,8,9])),((1,7),(2,[1,0,4,5,6,7,3,2,8,9])),((1,8),(2,[1,0,4,5,6,7,8,9,2,3])),((1,9),(2,[1,0,4,5,6,7,8,9,3,2])),((2,0),(2,[2,3,0,1,4,5,6,7,8,9])),((2,1),(2,[3,2,0,1,4,5,6,7,8,9])),((2,3),(1,[2,3,0,1,4,5,6,7,8,9])),((2,4),(2,[4,5,0,1,2,3,6,7,8,9])),((2,5),(2,[4,5,0,1,3,2,6,7,8,9])),((2,6),(2,[4,5,0,1,6,7,2,3,8,9]))]
theorem pins_12_pass : pins_12.all pinCheck = true := by decide +kernel
def pins_24 : List ((Nat×Nat) × (Nat × List Nat)) := [((2,7),(2,[4,5,0,1,6,7,3,2,8,9])),((2,8),(2,[4,5,0,1,6,7,8,9,2,3])),((2,9),(2,[4,5,0,1,6,7,8,9,3,2])),((3,0),(2,[2,3,1,0,4,5,6,7,8,9])),((3,1),(2,[3,2,1,0,4,5,6,7,8,9])),((3,2),(1,[2,3,1,0,4,5,6,7,8,9])),((3,4),(2,[4,5,1,0,2,3,6,7,8,9])),((3,5),(2,[4,5,1,0,3,2,6,7,8,9])),((3,6),(2,[4,5,1,0,6,7,2,3,8,9])),((3,7),(2,[4,5,1,0,6,7,3,2,8,9])),((3,8),(2,[4,5,1,0,6,7,8,9,2,3])),((3,9),(2,[4,5,1,0,6,7,8,9,3,2]))]
theorem pins_24_pass : pins_24.all pinCheck = true := by decide +kernel
def pins_36 : List ((Nat×Nat) × (Nat × List Nat)) := [((4,0),(2,[2,3,4,5,0,1,6,7,8,9])),((4,1),(2,[3,2,4,5,0,1,6,7,8,9])),((4,2),(2,[4,5,2,3,0,1,6,7,8,9])),((4,3),(2,[4,5,3,2,0,1,6,7,8,9])),((4,5),(1,[2,3,4,5,0,1,6,7,8,9])),((4,6),(2,[4,5,6,7,0,1,2,3,8,9])),((4,7),(2,[4,5,6,7,0,1,3,2,8,9])),((4,8),(2,[4,5,6,7,0,1,8,9,2,3])),((4,9),(2,[4,5,6,7,0,1,8,9,3,2])),((5,0),(2,[2,3,4,5,1,0,6,7,8,9])),((5,1),(2,[3,2,4,5,1,0,6,7,8,9])),((5,2),(2,[4,5,2,3,1,0,6,7,8,9]))]
theorem pins_36_pass : pins_36.all pinCheck = true := by decide +kernel
def pins_48 : List ((Nat×Nat) × (Nat × List Nat)) := [((5,3),(2,[4,5,3,2,1,0,6,7,8,9])),((5,4),(1,[2,3,4,5,1,0,6,7,8,9])),((5,6),(2,[4,5,6,7,1,0,2,3,8,9])),((5,7),(2,[4,5,6,7,1,0,3,2,8,9])),((5,8),(2,[4,5,6,7,1,0,8,9,2,3])),((5,9),(2,[4,5,6,7,1,0,8,9,3,2])),((6,0),(2,[2,3,4,5,6,7,0,1,8,9])),((6,1),(2,[3,2,4,5,6,7,0,1,8,9])),((6,2),(2,[4,5,2,3,6,7,0,1,8,9])),((6,3),(2,[4,5,3,2,6,7,0,1,8,9])),((6,4),(2,[4,5,6,7,2,3,0,1,8,9])),((6,5),(2,[4,5,6,7,3,2,0,1,8,9]))]
theorem pins_48_pass : pins_48.all pinCheck = true := by decide +kernel
def pins_60 : List ((Nat×Nat) × (Nat × List Nat)) := [((6,7),(1,[2,3,4,5,6,7,0,1,8,9])),((6,8),(2,[4,5,6,7,8,9,0,1,2,3])),((6,9),(2,[4,5,6,7,8,9,0,1,3,2])),((7,0),(2,[2,3,4,5,6,7,1,0,8,9])),((7,1),(2,[3,2,4,5,6,7,1,0,8,9])),((7,2),(2,[4,5,2,3,6,7,1,0,8,9])),((7,3),(2,[4,5,3,2,6,7,1,0,8,9])),((7,4),(2,[4,5,6,7,2,3,1,0,8,9])),((7,5),(2,[4,5,6,7,3,2,1,0,8,9])),((7,6),(1,[2,3,4,5,6,7,1,0,8,9])),((7,8),(2,[4,5,6,7,8,9,1,0,2,3])),((7,9),(2,[4,5,6,7,8,9,1,0,3,2]))]
theorem pins_60_pass : pins_60.all pinCheck = true := by decide +kernel
def pins_72 : List ((Nat×Nat) × (Nat × List Nat)) := [((8,0),(2,[2,3,4,5,6,7,8,9,0,1])),((8,1),(2,[3,2,4,5,6,7,8,9,0,1])),((8,2),(2,[4,5,2,3,6,7,8,9,0,1])),((8,3),(2,[4,5,3,2,6,7,8,9,0,1])),((8,4),(2,[4,5,6,7,2,3,8,9,0,1])),((8,5),(2,[4,5,6,7,3,2,8,9,0,1])),((8,6),(2,[4,5,6,7,8,9,2,3,0,1])),((8,7),(2,[4,5,6,7,8,9,3,2,0,1])),((8,9),(1,[2,3,4,5,6,7,8,9,0,1])),((9,0),(2,[2,3,4,5,6,7,8,9,1,0])),((9,1),(2,[3,2,4,5,6,7,8,9,1,0])),((9,2),(2,[4,5,2,3,6,7,8,9,1,0]))]
theorem pins_72_pass : pins_72.all pinCheck = true := by decide +kernel
def pins_84 : List ((Nat×Nat) × (Nat × List Nat)) := [((9,3),(2,[4,5,3,2,6,7,8,9,1,0])),((9,4),(2,[4,5,6,7,2,3,8,9,1,0])),((9,5),(2,[4,5,6,7,3,2,8,9,1,0])),((9,6),(2,[4,5,6,7,8,9,2,3,1,0])),((9,7),(2,[4,5,6,7,8,9,3,2,1,0])),((9,8),(1,[2,3,4,5,6,7,8,9,1,0]))]
theorem pins_84_pass : pins_84.all pinCheck = true := by decide +kernel
def pinTable := pins_0 ++ pins_12 ++ pins_24 ++ pins_36 ++ pins_48 ++ pins_60 ++ pins_72 ++ pins_84
theorem pinTable_cover : pinTable.map Prod.fst=PairDomain := by decide +kernel
theorem pinTable_pass : pinTable.all pinCheck=true := by
  simp only [pinTable,List.all_append,Bool.and_self,pins_0_pass,pins_12_pass,pins_24_pass,pins_36_pass,pins_48_pass,pins_60_pass,pins_72_pass,pins_84_pass]
theorem normalize_holes {i j : Nat} (hi : i<10) (hj : j<10) (hn : i≠j) :
    ∃ k P, permOK P=true ∧ sameSet (a.map (remask P)) a=true ∧ (k=1∨k=2) ∧
      labelValue P i=0 ∧ labelValue P j=k := by
  have h : (i,j)∈PairDomain := by
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bne_iff_ne.mpr hn.symm⟩,rfl⟩⟩
  rw [←pinTable_cover,List.mem_map] at h
  obtain ⟨⟨⟨x,y⟩,k,P⟩,hr,he⟩ := h
  cases he
  have hh := List.all_eq_true.mp pinTable_pass _ hr
  simp only [pinCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
  exact ⟨k,P,hh.1.1.1.1,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2⟩
def canonical5444 : List (List Nat) := [[24,96,384,516],[24,36,384,576],[6,96,384,528],[6,24,384,576],[6,24,96,384]]
def remaining (k : Nat) := ((List.range 10).erase 0).erase k
def fixedB (k : Nat) := (matchings 4 (remaining k)).filter (fun B=>B.all (fun d=>!a.contains d))
def normalizeNearBOK (b : List Nat × List Nat × List Nat) :=
  permOK b.2.2 && sameSet (a.map (remask b.2.2)) a &&
  canonical5444.contains b.2.1 && sameSet (b.1.map (remask b.2.2)) b.2.1
def bn1_0 : List (List Nat × List Nat × List Nat) := [([20,40,320,640],[24,36,384,576],[0,1,3,2,4,5,7,6,8,9]),([20,40,576,384],[24,36,384,576],[0,1,3,2,4,5,6,7,8,9]),([20,72,288,640],[24,96,384,516],[0,1,3,2,4,5,9,8,6,7]),([20,72,544,384],[24,96,384,516],[0,1,3,2,4,5,9,8,7,6]),([20,136,288,576],[24,96,384,516],[0,1,3,2,4,5,8,9,6,7]),([20,136,544,320],[24,96,384,516],[0,1,3,2,4,5,8,9,7,6]),([20,264,96,640],[24,96,384,516],[0,1,3,2,4,5,6,7,9,8]),([20,264,160,576],[24,96,384,516],[0,1,3,2,4,5,7,6,9,8]),([20,520,96,384],[24,96,384,516],[0,1,3,2,4,5,6,7,8,9]),([20,520,160,320],[24,96,384,516],[0,1,3,2,4,5,7,6,8,9])]
theorem bn1_0_pass : bn1_0.all normalizeNearBOK=true := by decide +kernel
def bn1_10 : List (List Nat × List Nat × List Nat) := [([36,24,320,640],[24,36,384,576],[0,1,2,3,4,5,7,6,8,9]),([36,24,576,384],[24,36,384,576],[0,1,2,3,4,5,6,7,8,9]),([36,72,272,640],[24,96,384,516],[0,1,3,2,5,4,9,8,6,7]),([36,72,528,384],[24,96,384,516],[0,1,3,2,5,4,9,8,7,6]),([36,136,272,576],[24,96,384,516],[0,1,3,2,5,4,8,9,6,7]),([36,136,528,320],[24,96,384,516],[0,1,3,2,5,4,8,9,7,6]),([36,264,80,640],[24,96,384,516],[0,1,3,2,5,4,6,7,9,8]),([36,264,144,576],[24,96,384,516],[0,1,3,2,5,4,7,6,9,8]),([36,520,80,384],[24,96,384,516],[0,1,3,2,5,4,6,7,8,9]),([36,520,144,320],[24,96,384,516],[0,1,3,2,5,4,7,6,8,9])]
theorem bn1_10_pass : bn1_10.all normalizeNearBOK=true := by decide +kernel
def bn1_20 : List (List Nat × List Nat × List Nat) := [([68,24,288,640],[24,96,384,516],[0,1,2,3,4,5,9,8,6,7]),([68,24,544,384],[24,96,384,516],[0,1,2,3,4,5,9,8,7,6]),([68,40,272,640],[24,96,384,516],[0,1,2,3,5,4,9,8,6,7]),([68,40,528,384],[24,96,384,516],[0,1,2,3,5,4,9,8,7,6]),([68,136,272,544],[24,36,384,576],[0,1,3,2,7,6,4,5,8,9]),([68,136,528,288],[24,36,384,576],[0,1,3,2,6,7,4,5,8,9]),([68,264,144,544],[24,96,384,516],[0,1,3,2,6,7,4,5,9,8]),([68,264,528,160],[24,96,384,516],[0,1,3,2,7,6,4,5,9,8]),([68,520,144,288],[24,96,384,516],[0,1,3,2,6,7,4,5,8,9]),([68,520,272,160],[24,96,384,516],[0,1,3,2,7,6,4,5,8,9])]
theorem bn1_20_pass : bn1_20.all normalizeNearBOK=true := by decide +kernel
def bn1_30 : List (List Nat × List Nat × List Nat) := [([132,24,288,576],[24,96,384,516],[0,1,2,3,4,5,8,9,6,7]),([132,24,544,320],[24,96,384,516],[0,1,2,3,4,5,8,9,7,6]),([132,40,272,576],[24,96,384,516],[0,1,2,3,5,4,8,9,6,7]),([132,40,528,320],[24,96,384,516],[0,1,2,3,5,4,8,9,7,6]),([132,72,272,544],[24,36,384,576],[0,1,2,3,7,6,4,5,8,9]),([132,72,528,288],[24,36,384,576],[0,1,2,3,6,7,4,5,8,9]),([132,264,80,544],[24,96,384,516],[0,1,3,2,6,7,5,4,9,8]),([132,264,528,96],[24,96,384,516],[0,1,3,2,7,6,5,4,9,8]),([132,520,80,288],[24,96,384,516],[0,1,3,2,6,7,5,4,8,9]),([132,520,272,96],[24,96,384,516],[0,1,3,2,7,6,5,4,8,9])]
theorem bn1_30_pass : bn1_30.all normalizeNearBOK=true := by decide +kernel
def bn1_40 : List (List Nat × List Nat × List Nat) := [([260,24,96,640],[24,96,384,516],[0,1,2,3,4,5,6,7,9,8]),([260,24,160,576],[24,96,384,516],[0,1,2,3,4,5,7,6,9,8]),([260,40,80,640],[24,96,384,516],[0,1,2,3,5,4,6,7,9,8]),([260,40,144,576],[24,96,384,516],[0,1,2,3,5,4,7,6,9,8]),([260,72,144,544],[24,96,384,516],[0,1,2,3,6,7,4,5,9,8]),([260,72,528,160],[24,96,384,516],[0,1,2,3,7,6,4,5,9,8]),([260,136,80,544],[24,96,384,516],[0,1,2,3,6,7,5,4,9,8]),([260,136,528,96],[24,96,384,516],[0,1,2,3,7,6,5,4,9,8]),([260,520,80,160],[24,36,384,576],[0,1,3,2,7,6,8,9,4,5]),([260,520,144,96],[24,36,384,576],[0,1,3,2,6,7,8,9,4,5])]
theorem bn1_40_pass : bn1_40.all normalizeNearBOK=true := by decide +kernel
def bn1_50 : List (List Nat × List Nat × List Nat) := [([516,24,96,384],[24,96,384,516],[0,1,2,3,4,5,6,7,8,9]),([516,24,160,320],[24,96,384,516],[0,1,2,3,4,5,7,6,8,9]),([516,40,80,384],[24,96,384,516],[0,1,2,3,5,4,6,7,8,9]),([516,40,144,320],[24,96,384,516],[0,1,2,3,5,4,7,6,8,9]),([516,72,144,288],[24,96,384,516],[0,1,2,3,6,7,4,5,8,9]),([516,72,272,160],[24,96,384,516],[0,1,2,3,7,6,4,5,8,9]),([516,136,80,288],[24,96,384,516],[0,1,2,3,6,7,5,4,8,9]),([516,136,272,96],[24,96,384,516],[0,1,2,3,7,6,5,4,8,9]),([516,264,80,160],[24,36,384,576],[0,1,2,3,7,6,8,9,4,5]),([516,264,144,96],[24,36,384,576],[0,1,2,3,6,7,8,9,4,5])]
theorem bn1_50_pass : bn1_50.all normalizeNearBOK=true := by decide +kernel
def all_bn1 := bn1_0 ++ bn1_10 ++ bn1_20 ++ bn1_30 ++ bn1_40 ++ bn1_50
theorem all_bn1_cover : all_bn1.map Prod.fst = fixedB 1 := by decide +kernel
theorem all_bn1_pass : all_bn1.all normalizeNearBOK=true := by
  simp only [all_bn1,List.all_append,Bool.and_self,bn1_0_pass,bn1_10_pass,bn1_20_pass,bn1_30_pass,bn1_40_pass,bn1_50_pass]
def bn2_0 : List (List Nat × List Nat × List Nat) := [([10,80,288,640],[6,96,384,528],[0,1,3,2,5,4,6,7,9,8]),([10,80,544,384],[6,96,384,528],[0,1,3,2,5,4,6,7,8,9]),([10,144,288,576],[6,96,384,528],[0,1,3,2,5,4,7,6,9,8]),([10,144,544,320],[6,96,384,528],[0,1,3,2,5,4,7,6,8,9]),([10,272,96,640],[6,96,384,528],[0,1,3,2,4,5,6,7,9,8]),([10,272,160,576],[6,96,384,528],[0,1,3,2,4,5,7,6,9,8]),([10,528,96,384],[6,96,384,528],[0,1,3,2,4,5,6,7,8,9]),([10,528,160,320],[6,96,384,528],[0,1,3,2,4,5,7,6,8,9]),([18,40,320,640],[6,24,384,576],[0,1,5,4,2,3,7,6,8,9]),([18,40,576,384],[6,24,384,576],[0,1,5,4,2,3,6,7,8,9])]
theorem bn2_0_pass : bn2_0.all normalizeNearBOK=true := by decide +kernel
def bn2_10 : List (List Nat × List Nat × List Nat) := [([18,72,288,640],[6,24,96,384],[0,1,9,8,2,3,7,6,4,5]),([18,72,544,384],[6,24,96,384],[0,1,9,8,2,3,7,6,5,4]),([18,136,288,576],[6,24,96,384],[0,1,9,8,2,3,6,7,4,5]),([18,136,544,320],[6,24,96,384],[0,1,9,8,2,3,6,7,5,4]),([18,264,96,640],[6,24,96,384],[0,1,9,8,2,3,4,5,7,6]),([18,264,160,576],[6,24,96,384],[0,1,9,8,2,3,5,4,7,6]),([18,520,96,384],[6,24,96,384],[0,1,9,8,2,3,4,5,6,7]),([18,520,160,320],[6,24,96,384],[0,1,9,8,2,3,5,4,6,7]),([34,24,320,640],[6,24,384,576],[0,1,5,4,3,2,7,6,8,9]),([34,24,576,384],[6,24,384,576],[0,1,5,4,3,2,6,7,8,9])]
theorem bn2_10_pass : bn2_10.all normalizeNearBOK=true := by decide +kernel
def bn2_20 : List (List Nat × List Nat × List Nat) := [([34,72,272,640],[6,24,96,384],[0,1,9,8,3,2,7,6,4,5]),([34,72,528,384],[6,24,96,384],[0,1,9,8,3,2,7,6,5,4]),([34,136,272,576],[6,24,96,384],[0,1,9,8,3,2,6,7,4,5]),([34,136,528,320],[6,24,96,384],[0,1,9,8,3,2,6,7,5,4]),([34,264,80,640],[6,24,96,384],[0,1,9,8,3,2,4,5,7,6]),([34,264,144,576],[6,24,96,384],[0,1,9,8,3,2,5,4,7,6]),([34,520,80,384],[6,24,96,384],[0,1,9,8,3,2,4,5,6,7]),([34,520,144,320],[6,24,96,384],[0,1,9,8,3,2,5,4,6,7]),([66,24,288,640],[6,24,96,384],[0,1,9,8,7,6,2,3,5,4]),([66,24,544,384],[6,24,96,384],[0,1,9,8,7,6,2,3,4,5])]
theorem bn2_20_pass : bn2_20.all normalizeNearBOK=true := by decide +kernel
def bn2_30 : List (List Nat × List Nat × List Nat) := [([66,40,272,640],[6,24,96,384],[0,1,9,8,6,7,2,3,5,4]),([66,40,528,384],[6,24,96,384],[0,1,9,8,6,7,2,3,4,5]),([66,136,272,544],[6,24,384,576],[0,1,5,4,7,6,2,3,8,9]),([66,136,528,288],[6,24,384,576],[0,1,5,4,6,7,2,3,8,9]),([66,264,144,544],[6,24,96,384],[0,1,9,8,4,5,2,3,7,6]),([66,264,528,160],[6,24,96,384],[0,1,9,8,5,4,2,3,7,6]),([66,520,144,288],[6,24,96,384],[0,1,9,8,4,5,2,3,6,7]),([66,520,272,160],[6,24,96,384],[0,1,9,8,5,4,2,3,6,7]),([130,24,288,576],[6,24,96,384],[0,1,9,8,7,6,3,2,5,4]),([130,24,544,320],[6,24,96,384],[0,1,9,8,7,6,3,2,4,5])]
theorem bn2_30_pass : bn2_30.all normalizeNearBOK=true := by decide +kernel
def bn2_40 : List (List Nat × List Nat × List Nat) := [([130,40,272,576],[6,24,96,384],[0,1,9,8,6,7,3,2,5,4]),([130,40,528,320],[6,24,96,384],[0,1,9,8,6,7,3,2,4,5]),([130,72,272,544],[6,24,384,576],[0,1,5,4,7,6,3,2,8,9]),([130,72,528,288],[6,24,384,576],[0,1,5,4,6,7,3,2,8,9]),([130,264,80,544],[6,24,96,384],[0,1,9,8,4,5,3,2,7,6]),([130,264,528,96],[6,24,96,384],[0,1,9,8,5,4,3,2,7,6]),([130,520,80,288],[6,24,96,384],[0,1,9,8,4,5,3,2,6,7]),([130,520,272,96],[6,24,96,384],[0,1,9,8,5,4,3,2,6,7]),([258,24,96,640],[6,24,96,384],[0,1,9,8,7,6,5,4,2,3]),([258,24,160,576],[6,24,96,384],[0,1,9,8,7,6,4,5,2,3])]
theorem bn2_40_pass : bn2_40.all normalizeNearBOK=true := by decide +kernel
def bn2_50 : List (List Nat × List Nat × List Nat) := [([258,40,80,640],[6,24,96,384],[0,1,9,8,6,7,5,4,2,3]),([258,40,144,576],[6,24,96,384],[0,1,9,8,6,7,4,5,2,3]),([258,72,144,544],[6,24,96,384],[0,1,9,8,5,4,7,6,2,3]),([258,72,528,160],[6,24,96,384],[0,1,9,8,4,5,7,6,2,3]),([258,136,80,544],[6,24,96,384],[0,1,9,8,5,4,6,7,2,3]),([258,136,528,96],[6,24,96,384],[0,1,9,8,4,5,6,7,2,3]),([258,520,80,160],[6,24,384,576],[0,1,5,4,7,6,8,9,2,3]),([258,520,144,96],[6,24,384,576],[0,1,5,4,6,7,8,9,2,3]),([514,24,96,384],[6,24,96,384],[0,1,9,8,7,6,5,4,3,2]),([514,24,160,320],[6,24,96,384],[0,1,9,8,7,6,4,5,3,2])]
theorem bn2_50_pass : bn2_50.all normalizeNearBOK=true := by decide +kernel
def bn2_60 : List (List Nat × List Nat × List Nat) := [([514,40,80,384],[6,24,96,384],[0,1,9,8,6,7,5,4,3,2]),([514,40,144,320],[6,24,96,384],[0,1,9,8,6,7,4,5,3,2]),([514,72,144,288],[6,24,96,384],[0,1,9,8,5,4,7,6,3,2]),([514,72,272,160],[6,24,96,384],[0,1,9,8,4,5,7,6,3,2]),([514,136,80,288],[6,24,96,384],[0,1,9,8,5,4,6,7,3,2]),([514,136,272,96],[6,24,96,384],[0,1,9,8,4,5,6,7,3,2]),([514,264,80,160],[6,24,384,576],[0,1,5,4,7,6,8,9,3,2]),([514,264,144,96],[6,24,384,576],[0,1,5,4,6,7,8,9,3,2])]
theorem bn2_60_pass : bn2_60.all normalizeNearBOK=true := by decide +kernel
def all_bn2 := bn2_0 ++ bn2_10 ++ bn2_20 ++ bn2_30 ++ bn2_40 ++ bn2_50 ++ bn2_60
theorem all_bn2_cover : all_bn2.map Prod.fst = fixedB 2 := by decide +kernel
theorem all_bn2_pass : all_bn2.all normalizeNearBOK=true := by
  simp only [all_bn2,List.all_append,Bool.and_self,bn2_0_pass,bn2_10_pass,bn2_20_pass,bn2_30_pass,bn2_40_pass,bn2_50_pass,bn2_60_pass]
theorem fixed_B_has_normal_form {k : Nat} {B : List Nat} (hk : k=1∨k=2) (hB : B∈fixedB k) :
    ∃ P R, permOK P=true ∧ sameSet (a.map (remask P)) a=true ∧ R∈canonical5444 ∧
      sameSet (B.map (remask P)) R=true := by
  have aux (L : List (List Nat × List Nat × List Nat))
      (hc : L.map Prod.fst=fixedB k) (hp : L.all normalizeNearBOK=true) :
      ∃ P R, permOK P=true ∧ sameSet (a.map (remask P)) a=true ∧ R∈canonical5444 ∧
        sameSet (B.map (remask P)) R=true := by
    rw [←hc,List.mem_map] at hB
    obtain ⟨⟨C,R,P⟩,h,rfl⟩ := hB
    have hh := List.all_eq_true.mp hp _ h
    simp only [normalizeNearBOK,Bool.and_eq_true,List.contains_iff_mem] at hh
    exact ⟨P,R,hh.1.1.1,hh.1.1.2,hh.1.2,hh.2⟩
  rcases hk with rfl|rfl
  · exact aux _ all_bn1_cover all_bn1_pass
  · exact aux _ all_bn2_cover all_bn2_pass
#print axioms normalize_holes
#print axioms fixed_B_has_normal_form
theorem physical_enumeration_on [Inhabited α] [DecidableEq α] {U : List α}
    {M : Matching α} {J : List Nat} {k : Nat}
    (hn : U.Nodup) (hs : M.support⊆U)
    (hJ : J.Nodup) (hl : J.length=2*k) (hr : ∀ i∈J,i<U.length)
    (hCover : ∀ x∈U,x∈M.support ↔ U.idxOf x∈J) :
    ∃ E∈matchings k J, represents U M E := by
  classical
  let f := fun i=>U.idxOf (partner M (label U i))
  have hX (i : Nat) (hi : i∈J) : label U i∈M.support := by
    have hx := label_mem (hr i hi)
    exact (hCover _ hx).mpr ((idx_label hn (hr i hi)).symm ▸ hi)
  have hf : ∀ i∈J,f i∈J ∧ f i≠i ∧ f (f i)=i := by
    intro i hi
    have hp := partner_good (hX i hi)
    have hpU := hs (mate_support hp).2
    have he : label U (f i)=partner M (label U i) := label_idx hpU
    refine ⟨(hCover _ hpU).mp (mate_support hp).2,?_,?_⟩
    · intro h
      rw [h] at he
      obtain ⟨_,_,_,_,hNe⟩ := hp
      exact hNe he
    · change U.idxOf (partner M (label U (f i)))=i
      rw [he,partner_inv (hX i hi),idx_label hn (hr i hi)]
  obtain ⟨E,hE,hRep⟩ := enumeration_complete f k J hJ hl hf
  refine ⟨E,hE,?_⟩
  intro d
  rw [hRep]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨label U i,partner M (label U i),partner_good (hX i hi),by rw [idx_label hn (hr i hi)]⟩
  · rintro ⟨x,y,hxy,rfl⟩
    have hx := (mate_support hxy).1
    exact ⟨U.idxOf x,(hCover x (hs hx)).mp hx,by
      simp only [f,label_idx (hs hx),mate_unique (partner_good hx) hxy]⟩

theorem remaining_nodup (k : Nat) : (remaining k).Nodup :=
  ((List.nodup_range (n:=10)).erase 0).erase k
theorem remaining_length {k : Nat} (hk : k=1∨k=2) : (remaining k).length=8 := by
  rcases hk with rfl|rfl <;> decide
theorem mem_remaining {x k : Nat} : x∈remaining k ↔ x≠k ∧ x≠0 ∧ x<10 := by
  simp only [remaining,(List.nodup_range (n:=10)).erase 0 |>.mem_erase_iff,
    (List.nodup_range (n:=10)).mem_erase_iff,List.mem_range]
theorem physical_two_normal_54 [Inhabited α] [DecidableEq α] {U : List α} (A B : Matching α)
    (hn : U.Nodup) (hu : U.length=10) (ha : A.support⊆U) (hb : B.support⊆U)
    (h5a : A.blocks.length=5) (h4b : B.blocks.length=4) (hSep : EdgeSeparate A B) :
    ∃ V : List α, V.Nodup ∧ V.length=10 ∧ U⊆V ∧ represents V A a ∧
      ∃ R∈canonical5444, represents V B R := by
  obtain ⟨E,he,hE⟩ := physical_enumeration hn hu ha h5a
  obtain ⟨P0,hP0⟩ := first_norm_ok E he
  simp only [normAP,Bool.and_eq_true] at hP0
  let U1 := reordered U P0
  obtain ⟨hU1,hL1,h01,_⟩ := reorder_ok hn hu hP0.1
  have ha1 : A.support⊆U1 := fun _ h=>h01 (ha h)
  have hb1 : B.support⊆U1 := fun _ h=>h01 (hb h)
  have hA1 : represents U1 A a := transport_rep (reorder_rep hn hu hP0.1 ha hE) hP0.2
  obtain ⟨p,M,hP,hM5,hMS,hDis⟩ := physical_almost_perfect_extension B hU1 hL1 hb1 h4b
  have hp : p∈M.blocks := by simp [hP]
  obtain ⟨x,y,hxy⟩ := pair_list (M.pair _ hp).1
  have hxP : x∈p := by simp [hxy]
  have hyP : y∈p := by simp [hxy]
  have hx1 := hMS (List.mem_flatMap.mpr ⟨p,hp,hxP⟩)
  have hy1 := hMS (List.mem_flatMap.mpr ⟨p,hp,hyP⟩)
  have hne : x≠y := by simpa [hxy] using (M.pair _ hp).2
  have hI : U1.idxOf x<10 := hL1 ▸ List.idxOf_lt_length_iff.mpr hx1
  have hJ : U1.idxOf y<10 := hL1 ▸ List.idxOf_lt_length_iff.mpr hy1
  obtain ⟨k,P,hpP,hpA,hk,hxIx,hyIx⟩ := normalize_holes hI hJ
    (fun he=>hne (ix_inj hx1 hy1 he))
  let U2 := reordered U1 P
  obtain ⟨hU2,hL2,h12,hI2⟩ := reorder_ok hU1 hL1 hpP
  have hA2 : represents U2 A a := transport_rep (reorder_rep hU1 hL1 hpP ha1 hA1) hpA
  have ha2 : A.support⊆U2 := fun _ h=>h12 (ha1 h)
  have hb2 : B.support⊆U2 := fun _ h=>h12 (hb1 h)
  have hm2 : M.support⊆U2 := fun _ h=>h12 (hMS h)
  have hAll : U2⊆M.support := physical_covers hm2 hM5 hL2
  have hx2 : x∈U2 := h12 hx1
  have hy2 : y∈U2 := h12 hy1
  have hiX : U2.idxOf x=0 := (hI2 x hx1).trans hxIx
  have hiY : U2.idxOf y=k := (hI2 y hy1).trans hyIx
  have hCover (w : α) (hw : w∈U2) : w∈B.support ↔ U2.idxOf w∈remaining k := by
    have hLt : U2.idxOf w<10 := hL2 ▸ List.idxOf_lt_length_iff.mpr hw
    have hS : w∈B.support ↔ w∉p := by
      constructor
      · intro hb hp
        exact hDis _ hp hb
      · intro hwP
        have hs := hAll hw
        unfold Matching.support at hs
        rw [hP,List.flatMap_cons] at hs
        exact (List.mem_append.mp hs).resolve_left hwP
    rw [hS,mem_remaining]
    constructor
    · intro h
      exact ⟨fun he=>h ((ix_inj hw hy2 (he.trans hiY.symm)).symm ▸ hyP),
        fun he=>h ((ix_inj hw hx2 (he.trans hiX.symm)).symm ▸ hxP),hLt⟩
    · rintro ⟨h1,h0,_⟩ hwP
      have h : w=x ∨ w=y := by simpa [hxy] using hwP
      rcases h with rfl|rfl
      · exact h0 hiX
      · exact h1 hiY
  obtain ⟨F,hF,hB2⟩ := physical_enumeration_on (M:=B) (k:=4) hU2 hb2 (remaining_nodup k)
    (remaining_length hk) (fun i hi=>hL2.symm ▸ (mem_remaining.mp hi).2.2) hCover
  have hElig : F∈fixedB k := by
    refine List.mem_filter.mpr ⟨hF,List.all_eq_true.mpr ?_⟩
    intro d hd
    have h := disjoint_codes hb2 ha2 hB2 hA2 hSep.symm d hd
    simp [h]
  obtain ⟨P',R,hP',hA',hR,hB'⟩ := fixed_B_has_normal_form hk hElig
  obtain ⟨hU3,hL3,h23,_⟩ := reorder_ok hU2 hL2 hP'
  exact ⟨_,hU3,hL3,(fun _ h=>h23 (h12 (h01 h))),
    transport_rep (reorder_rep hU2 hL2 hP' ha2 hA2) hA',
    R,hR,transport_rep (reorder_rep hU2 hL2 hP' hb2 hB2) hB'⟩
#print axioms physical_two_normal_54
def hasPinned (B C : List Nat) : Bool :=
  (List.range 10).any (fun v => !(B.any (hit v)) && !(C.any (hit v)) && cert a B C v)
def classSafe (B C : List Nat) : Bool :=
  !(hasDisjoint 4 (badEdges B C)) || hasPinned B C
theorem classSafe_rainbow {B C D : List Nat} (hS : classSafe B C=true)
    (hd : 4≤D.length) (hsep : D.Pairwise (fun x y=>sep x y=true))
    (hPair : D⊆pairs) (hAd : ∀ d∈D,admiss a B C d=true)
    (hPin : ∀ v<10,(B.any (hit v))=false → (C.any (hit v))=false → (D.any (hit v))=true) :
    ∃ p∈a,∃ q∈B,∃ r∈C,∃ d∈D,
      sep p q=true ∧ sep p r=true ∧ sep p d=true ∧ sep q r=true ∧ sep q d=true ∧ sep r d=true := by
  rcases Bool.or_eq_true_iff.mp hS with h|h
  · exact no_bad_matching_rainbow ((Bool.not_eq_true' _).mp h) hd hsep hPair hAd
  · obtain ⟨v,hv,hR⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hR
    obtain ⟨d,hed,hdV⟩ := List.any_eq_true.mp (hPin v (List.mem_range.mp hv) hR.1.1 hR.1.2)
    exact sound hR.2 ⟨d,hed,hPair hed,hdV,hAd d hed⟩

theorem support_hits_in_representation [Inhabited α] [DecidableEq α] {U : List α}
    (hU : U.Nodup) {M : Matching α} (hs : M.support⊆U) {E : List Nat}
    (hr : represents U M E) {i : Nat} (hi : i<U.length) (h : label U i∈M.support) :
    E.any (hit i)=true := by
  obtain ⟨y,hy⟩ := mate_exists h
  have hxU := hs h
  have hyU := hs (mate_support hy).2
  have hn := show U.idxOf (label U i)≠U.idxOf y from
    fun he=>by
      obtain ⟨_,_,_,_,hN⟩ := hy
      exact hN (ix_inj hxU hyU he)
  let d := 2^(U.idxOf (label U i))+2^(U.idxOf y)
  have hd := (hr d).mpr ⟨label U i,y,hy,rfl⟩
  refine List.any_eq_true.mpr ⟨d,hd,?_⟩
  have he := pair_hit hn
  simpa only [d,idx_label hU hi] using he

def Pinned5444Rows (R : List Nat) : Prop :=
  ∀ C∈nearEligible R,classSafe R C=true

theorem physical_5444_from_normalized [Inhabited α] [DecidableEq α]
    {R : List Nat} (hRows : Pinned5444Rows R)
    {U : List α} (hn : U.Nodup) (hu : U.length=10)
    (A B C D : Matching α)
    (ha : A.support⊆U) (hb : B.support⊆U) (hc : C.support⊆U) (hd : D.support⊆U)
    (hA : represents U A a) (hB : represents U B R)
    (h4c : C.blocks.length=4) (h4d : 4≤D.blocks.length)
    (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D)
    (hU : ∀ w∈U,w∈B.support ∨ w∈C.support ∨ w∈D.support) :
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s := by
  obtain ⟨CE,hCE,hC⟩ := physical_near_enumeration hn hu hc h4c
  let DE := D.blocks.map (edgeMask U)
  have hD : represents U D DE := represented_by_blocks U D
  have hCp : CE∈nearEligible R := by
    refine List.mem_filter.mpr ⟨hCE,List.all_eq_true.mpr ?_⟩
    intro d hd'
    have h1 := disjoint_codes hc ha hC hA hac.symm d hd'
    have h2 := disjoint_codes hc hb hC hB hbc.symm d hd'
    simp [h1,h2]
  have hDE' (d : Nat) (hd' : d∈DE) : admiss a R CE d=true := by
    have h1 := disjoint_codes hd ha hD hA had.symm d hd'
    have h2 := disjoint_codes hd hb hD hB hbd.symm d hd'
    have h3 := disjoint_codes hd hc hD hC hcd.symm d hd'
    simp [admiss,h1,h2,h3]
  have hLen : 4≤DE.length := by simpa only [DE,List.length_map] using h4d
  have hPin (v : Nat) (hv : v<10) (hB0 : R.any (hit v)=false) (hC0 : CE.any (hit v)=false) :
      DE.any (hit v)=true := by
    have hi : v<U.length := hu.symm ▸ hv
    rcases hU _ (label_mem hi) with hb'|hc'|hd'
    · have h := support_hits_in_representation hn hb hB hi hb'
      rw [hB0] at h
      contradiction
    · have h := support_hits_in_representation hn hc hC hi hc'
      rw [hC0] at h
      contradiction
    · exact support_hits_in_representation hn hd hD hi hd'
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ :=
    classSafe_rainbow (hRows CE hCp) hLen (matching_edgeMasks_separate hd)
      (represented_masks_in_pairs hu hd hD) hDE' hPin
  obtain ⟨x,hx,hX⟩ := lift_edge ha hA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hb hB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hc hC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hd hD hs
  have sx : x ⊆ U := fun _ hk => ha (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y ⊆ U := fun _ hk => hb (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z ⊆ U := fun _ hk => hc (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩

theorem physical_5444_with_rows [Inhabited α] [DecidableEq α]
    (hRows : ∀ R∈canonical5444,Pinned5444Rows R)
    {U : List α} (hn : U.Nodup) (hu : U.length=10)
    (A B C D : Matching α)
    (ha : A.support⊆U) (hb : B.support⊆U) (hc : C.support⊆U) (hd : D.support⊆U)
    (h5a : A.blocks.length=5) (h4b : B.blocks.length=4) (h4c : C.blocks.length=4)
    (h4d : 4≤D.blocks.length)
    (hab : EdgeSeparate A B) (hac : EdgeSeparate A C) (had : EdgeSeparate A D)
    (hbc : EdgeSeparate B C) (hbd : EdgeSeparate B D) (hcd : EdgeSeparate C D)
    (hU : ∀ w∈U,w∈B.support ∨ w∈C.support ∨ w∈D.support) :
    ∃ p∈A.blocks, ∃ q∈B.blocks, ∃ r∈C.blocks, ∃ s∈D.blocks,
      Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s := by
  obtain ⟨V,hVN,hVL,hUV,hA,R,hR,hB⟩ := physical_two_normal_54 A B hn hu ha hb h5a h4b hab
  have hVU : V⊆U := by
    classical
    intro w hw
    apply Classical.byContradiction
    intro hn
    have hh : (w::U).Nodup := List.nodup_cons.mpr ⟨hn,‹U.Nodup›⟩
    have hs : w::U⊆V := fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ hw) (fun hx=>hUV hx)
    have hp := hh.length_le_of_subset hs
    rw [List.length_cons,hu,hVL] at hp
    omega
  exact physical_5444_from_normalized (hRows R hR) hVN hVL A B C D
    (fun _ hx=>hUV (ha hx)) (fun _ hx=>hUV (hb hx))
    (fun _ hx=>hUV (hc hx)) (fun _ hx=>hUV (hd hx))
    hA hB h4c h4d hac had hbc hbd hcd (fun _ hx=>hU _ (hVU hx))
#print axioms physical_5444_from_normalized
#print axioms physical_5444_with_rows
def branch (j : Nat) := (matchings 4 ((List.range' 1 9).erase j)).map fun s => (1+2^j)::s
def enumBranch (near : Bool) (j : Nat) := if near then (branch j).flatMap (fun L=>L.map L.erase) else branch j
def branchOK (B : List Nat) (near : Bool) (j : Nat) :=
  (enumBranch near j).filter (fun C=>C.all fun x=>!(a.contains x||B.contains x))
theorem branchCovers {near : Bool} {B C : List Nat}
    (h : C∈(if near then nearEligible B else eligible B)) :
    ∃ j∈List.range' 1 9,C∈branchOK B near j := by
  have hsplit : matchings 5 (List.range 10)=(List.range' 1 9).flatMap branch := rfl
  cases near with
  | false =>
    have hh := List.mem_filter.mp h
    have hM := hh.1
    change C∈matchings 5 (List.range 10) at hM
    rw [hsplit] at hM
    obtain ⟨j,hj,hM⟩ := List.mem_flatMap.mp hM
    exact ⟨j,hj,List.mem_filter.mpr ⟨hM,hh.2⟩⟩
  | true =>
    have hh := List.mem_filter.mp h
    obtain ⟨L,hL,hM⟩ := List.mem_flatMap.mp hh.1
    rw [hsplit] at hL
    obtain ⟨j,hj,hJ⟩ := List.mem_flatMap.mp hL
    exact ⟨j,hj,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨L,hJ,hM⟩,hh.2⟩⟩
def b18 : List Nat := [24,96,384,516]
def q18_1_0 : List (List Nat) := [[20,40,320,640],[20,72,288,640],[20,136,288,576],[20,136,544,320],[20,264,160,576],[20,520,160,320],[36,72,272,640],[36,136,272,576],[36,136,528,320],[36,264,80,640]]
theorem q18_1_0_ok : q18_1_0.all (classSafe b18)=true := by decide +kernel
def q18_1_10 : List (List Nat) := [[36,264,144,576],[36,520,144,320],[68,40,272,640],[68,136,272,544],[68,136,528,288],[68,264,144,544],[68,264,528,160],[68,520,144,288],[68,520,272,160],[132,40,272,576]]
theorem q18_1_10_ok : q18_1_10.all (classSafe b18)=true := by decide +kernel
def q18_1_20 : List (List Nat) := [[132,40,528,320],[132,72,272,544],[132,72,528,288],[132,264,80,544],[132,520,80,288],[260,40,80,640],[260,40,144,576],[260,72,144,544],[260,72,528,160],[260,136,80,544]]
theorem q18_1_20_ok : q18_1_20.all (classSafe b18)=true := by decide +kernel
def q18_1_30 : List (List Nat) := [[260,520,80,160]]
theorem q18_1_30_ok : q18_1_30.all (classSafe b18)=true := by decide +kernel
def q18_branch1 : List (List Nat) := q18_1_0 ++ q18_1_10 ++ q18_1_20 ++ q18_1_30
theorem q18_branch1_cover : q18_branch1=branchOK b18 true 1 := by decide +kernel
theorem q18_branch1_ok : q18_branch1.all (classSafe b18)=true := by simp only [q18_branch1,List.all_append,Bool.and_self,q18_1_0_ok,q18_1_10_ok,q18_1_20_ok,q18_1_30_ok]
def q18_2_0 : List (List Nat) := [[5,10,320,640],[5,10,80,160],[10,80,288,640],[5,80,288,640],[5,10,288,640],[5,10,80,640],[5,10,80,288],[5,10,80,544],[10,144,288,576],[5,144,288,576]]
theorem q18_2_0_ok : q18_2_0.all (classSafe b18)=true := by decide +kernel
def q18_2_10 : List (List Nat) := [[5,10,288,576],[5,10,144,576],[5,10,144,288],[10,144,544,320],[5,144,544,320],[5,10,544,320],[5,10,144,320],[5,10,144,544],[5,10,272,640],[10,272,160,576]]
theorem q18_2_10_ok : q18_2_10.all (classSafe b18)=true := by decide +kernel
def q18_2_20 : List (List Nat) := [[5,272,160,576],[5,10,160,576],[5,10,272,576],[5,10,272,160],[5,10,272,544],[10,528,160,320],[5,528,160,320],[5,10,160,320],[5,10,528,320],[5,10,528,160]]
theorem q18_2_20_ok : q18_2_20.all (classSafe b18)=true := by decide +kernel
def q18_2_30 : List (List Nat) := [[5,10,528,288],[18,40,320,640],[5,40,320,640],[5,18,320,640],[5,18,40,640],[5,18,40,320],[5,18,40,576],[5,18,72,160],[18,72,288,640],[5,72,288,640]]
theorem q18_2_30_ok : q18_2_30.all (classSafe b18)=true := by decide +kernel
def q18_2_40 : List (List Nat) := [[5,18,288,640],[5,18,72,640],[5,18,72,288],[5,18,72,544],[18,136,288,576],[5,136,288,576],[5,18,288,576],[5,18,136,576],[5,18,136,288],[18,136,544,320]]
theorem q18_2_40_ok : q18_2_40.all (classSafe b18)=true := by decide +kernel
def q18_2_50 : List (List Nat) := [[5,136,544,320],[5,18,544,320],[5,18,136,320],[5,18,136,544],[5,18,264,640],[18,264,160,576],[5,264,160,576],[5,18,160,576],[5,18,264,576],[5,18,264,160]]
theorem q18_2_50_ok : q18_2_50.all (classSafe b18)=true := by decide +kernel
def q18_2_60 : List (List Nat) := [[5,18,264,544],[18,520,160,320],[5,520,160,320],[5,18,160,320],[5,18,520,320],[5,18,520,160],[5,18,520,288],[5,34,320,640],[5,34,72,144],[34,72,272,640]]
theorem q18_2_60_ok : q18_2_60.all (classSafe b18)=true := by decide +kernel
def q18_2_70 : List (List Nat) := [[5,72,272,640],[5,34,272,640],[5,34,72,640],[5,34,72,272],[5,34,72,528],[5,34,136,80],[34,136,272,576],[5,136,272,576],[5,34,272,576],[5,34,136,576]]
theorem q18_2_70_ok : q18_2_70.all (classSafe b18)=true := by decide +kernel
def q18_2_80 : List (List Nat) := [[5,34,136,272],[34,136,528,320],[5,136,528,320],[5,34,528,320],[5,34,136,320],[5,34,136,528],[34,264,80,640],[5,264,80,640],[5,34,80,640],[5,34,264,640]]
theorem q18_2_80_ok : q18_2_80.all (classSafe b18)=true := by decide +kernel
def q18_2_90 : List (List Nat) := [[5,34,264,80],[34,264,144,576],[5,264,144,576],[5,34,144,576],[5,34,264,576],[5,34,264,144],[5,34,264,528],[5,34,520,80],[34,520,144,320],[5,520,144,320]]
theorem q18_2_90_ok : q18_2_90.all (classSafe b18)=true := by decide +kernel
def q18_2_100 : List (List Nat) := [[5,34,144,320],[5,34,520,320],[5,34,520,144],[5,34,520,272],[5,66,288,640],[5,66,40,144],[66,40,272,640],[5,40,272,640],[5,66,272,640],[5,66,40,640]]
theorem q18_2_100_ok : q18_2_100.all (classSafe b18)=true := by decide +kernel
def q18_2_110 : List (List Nat) := [[5,66,40,272],[5,66,40,528],[66,136,272,544],[5,136,272,544],[5,66,272,544],[5,66,136,544],[5,66,136,272],[66,136,528,288],[5,136,528,288],[5,66,528,288]]
theorem q18_2_110_ok : q18_2_110.all (classSafe b18)=true := by decide +kernel
def q18_2_120 : List (List Nat) := [[5,66,136,288],[5,66,136,528],[5,66,264,640],[66,264,144,544],[5,264,144,544],[5,66,144,544],[5,66,264,544],[5,66,264,144],[66,264,528,160],[5,264,528,160]]
theorem q18_2_120_ok : q18_2_120.all (classSafe b18)=true := by decide +kernel
def q18_2_130 : List (List Nat) := [[5,66,528,160],[5,66,264,160],[5,66,264,528],[66,520,144,288],[5,520,144,288],[5,66,144,288],[5,66,520,288],[5,66,520,144],[66,520,272,160],[5,520,272,160]]
theorem q18_2_130_ok : q18_2_130.all (classSafe b18)=true := by decide +kernel
def q18_2_140 : List (List Nat) := [[5,66,272,160],[5,66,520,160],[5,66,520,272],[5,130,288,576],[5,130,544,320],[5,130,40,80],[130,40,272,576],[5,40,272,576],[5,130,272,576],[5,130,40,576]]
theorem q18_2_140_ok : q18_2_140.all (classSafe b18)=true := by decide +kernel
def q18_2_150 : List (List Nat) := [[5,130,40,272],[130,40,528,320],[5,40,528,320],[5,130,528,320],[5,130,40,320],[5,130,40,528],[130,72,272,544],[5,72,272,544],[5,130,272,544],[5,130,72,544]]
theorem q18_2_150_ok : q18_2_150.all (classSafe b18)=true := by decide +kernel
def q18_2_160 : List (List Nat) := [[5,130,72,272],[130,72,528,288],[5,72,528,288],[5,130,528,288],[5,130,72,288],[5,130,72,528],[5,130,264,576],[130,264,80,544],[5,264,80,544],[5,130,80,544]]
theorem q18_2_160_ok : q18_2_160.all (classSafe b18)=true := by decide +kernel
def q18_2_170 : List (List Nat) := [[5,130,264,544],[5,130,264,80],[5,130,264,528],[5,130,520,320],[130,520,80,288],[5,520,80,288],[5,130,80,288],[5,130,520,288],[5,130,520,80],[5,130,520,272]]
theorem q18_2_170_ok : q18_2_170.all (classSafe b18)=true := by decide +kernel
def q18_2_180 : List (List Nat) := [[5,258,160,576],[258,40,80,640],[5,40,80,640],[5,258,80,640],[5,258,40,640],[5,258,40,80],[258,40,144,576],[5,40,144,576],[5,258,144,576],[5,258,40,576]]
theorem q18_2_180_ok : q18_2_180.all (classSafe b18)=true := by decide +kernel
def q18_2_190 : List (List Nat) := [[5,258,40,144],[5,258,40,528],[5,258,72,640],[258,72,144,544],[5,72,144,544],[5,258,144,544],[5,258,72,544],[5,258,72,144],[258,72,528,160],[5,72,528,160]]
theorem q18_2_190_ok : q18_2_190.all (classSafe b18)=true := by decide +kernel
def q18_2_200 : List (List Nat) := [[5,258,528,160],[5,258,72,160],[5,258,72,528],[5,258,136,576],[258,136,80,544],[5,136,80,544],[5,258,80,544],[5,258,136,544],[5,258,136,80],[5,258,136,528]]
theorem q18_2_200_ok : q18_2_200.all (classSafe b18)=true := by decide +kernel
def q18_2_210 : List (List Nat) := [[258,520,80,160],[5,520,80,160],[5,258,80,160],[5,258,520,160],[5,258,520,80],[5,258,520,144],[5,514,160,320],[5,514,40,80],[514,40,144,320],[5,40,144,320]]
theorem q18_2_210_ok : q18_2_210.all (classSafe b18)=true := by decide +kernel
def q18_2_220 : List (List Nat) := [[5,514,144,320],[5,514,40,320],[5,514,40,144],[5,514,40,272],[514,72,144,288],[5,72,144,288],[5,514,144,288],[5,514,72,288],[5,514,72,144],[514,72,272,160]]
theorem q18_2_220_ok : q18_2_220.all (classSafe b18)=true := by decide +kernel
def q18_2_230 : List (List Nat) := [[5,72,272,160],[5,514,272,160],[5,514,72,160],[5,514,72,272],[5,514,136,320],[514,136,80,288],[5,136,80,288],[5,514,80,288],[5,514,136,288],[5,514,136,80]]
theorem q18_2_230_ok : q18_2_230.all (classSafe b18)=true := by decide +kernel
def q18_2_240 : List (List Nat) := [[5,514,136,272],[514,264,80,160],[5,264,80,160],[5,514,80,160],[5,514,264,160],[5,514,264,80],[5,514,264,144]]
theorem q18_2_240_ok : q18_2_240.all (classSafe b18)=true := by decide +kernel
def q18_branch2 : List (List Nat) := q18_2_0 ++ q18_2_10 ++ q18_2_20 ++ q18_2_30 ++ q18_2_40 ++ q18_2_50 ++ q18_2_60 ++ q18_2_70 ++ q18_2_80 ++ q18_2_90 ++ q18_2_100 ++ q18_2_110 ++ q18_2_120 ++ q18_2_130 ++ q18_2_140 ++ q18_2_150 ++ q18_2_160 ++ q18_2_170 ++ q18_2_180 ++ q18_2_190 ++ q18_2_200 ++ q18_2_210 ++ q18_2_220 ++ q18_2_230 ++ q18_2_240
theorem q18_branch2_cover : q18_branch2=branchOK b18 true 2 := by decide +kernel
theorem q18_branch2_ok : q18_branch2.all (classSafe b18)=true := by simp only [q18_branch2,List.all_append,Bool.and_self,q18_2_0_ok,q18_2_10_ok,q18_2_20_ok,q18_2_30_ok,q18_2_40_ok,q18_2_50_ok,q18_2_60_ok,q18_2_70_ok,q18_2_80_ok,q18_2_90_ok,q18_2_100_ok,q18_2_110_ok,q18_2_120_ok,q18_2_130_ok,q18_2_140_ok,q18_2_150_ok,q18_2_160_ok,q18_2_170_ok,q18_2_180_ok,q18_2_190_ok,q18_2_200_ok,q18_2_210_ok,q18_2_220_ok,q18_2_230_ok,q18_2_240_ok]
def q18_3_0 : List (List Nat) := [[9,6,320,640],[9,6,80,160],[6,80,288,640],[9,80,288,640],[9,6,288,640],[9,6,80,640],[9,6,80,288],[9,6,80,544],[6,144,288,576],[9,144,288,576]]
theorem q18_3_0_ok : q18_3_0.all (classSafe b18)=true := by decide +kernel
def q18_3_10 : List (List Nat) := [[9,6,288,576],[9,6,144,576],[9,6,144,288],[6,144,544,320],[9,144,544,320],[9,6,544,320],[9,6,144,320],[9,6,144,544],[9,6,272,640],[6,272,160,576]]
theorem q18_3_10_ok : q18_3_10.all (classSafe b18)=true := by decide +kernel
def q18_3_20 : List (List Nat) := [[9,272,160,576],[9,6,160,576],[9,6,272,576],[9,6,272,160],[9,6,272,544],[6,528,160,320],[9,528,160,320],[9,6,160,320],[9,6,528,320],[9,6,528,160]]
theorem q18_3_20_ok : q18_3_20.all (classSafe b18)=true := by decide +kernel
def q18_3_30 : List (List Nat) := [[9,6,528,288],[18,36,320,640],[9,36,320,640],[9,18,320,640],[9,18,36,640],[9,18,36,320],[9,18,36,576],[9,18,68,160],[18,68,288,640],[9,68,288,640]]
theorem q18_3_30_ok : q18_3_30.all (classSafe b18)=true := by decide +kernel
def q18_3_40 : List (List Nat) := [[9,18,288,640],[9,18,68,640],[9,18,68,288],[9,18,68,544],[18,132,288,576],[9,132,288,576],[9,18,288,576],[9,18,132,576],[9,18,132,288],[18,132,544,320]]
theorem q18_3_40_ok : q18_3_40.all (classSafe b18)=true := by decide +kernel
def q18_3_50 : List (List Nat) := [[9,132,544,320],[9,18,544,320],[9,18,132,320],[9,18,132,544],[9,18,260,640],[18,260,160,576],[9,260,160,576],[9,18,160,576],[9,18,260,576],[9,18,260,160]]
theorem q18_3_50_ok : q18_3_50.all (classSafe b18)=true := by decide +kernel
def q18_3_60 : List (List Nat) := [[9,18,260,544],[9,18,160,320],[34,20,320,640],[9,20,320,640],[9,34,320,640],[9,34,20,640],[9,34,20,320],[9,34,20,576],[9,34,68,144],[34,68,272,640]]
theorem q18_3_60_ok : q18_3_60.all (classSafe b18)=true := by decide +kernel
def q18_3_70 : List (List Nat) := [[9,68,272,640],[9,34,272,640],[9,34,68,640],[9,34,68,272],[9,34,68,528],[9,34,132,80],[34,132,272,576],[9,132,272,576],[9,34,272,576],[9,34,132,576]]
theorem q18_3_70_ok : q18_3_70.all (classSafe b18)=true := by decide +kernel
def q18_3_80 : List (List Nat) := [[9,34,132,272],[34,132,528,320],[9,132,528,320],[9,34,528,320],[9,34,132,320],[9,34,132,528],[34,260,80,640],[9,260,80,640],[9,34,80,640],[9,34,260,640]]
theorem q18_3_80_ok : q18_3_80.all (classSafe b18)=true := by decide +kernel
def q18_3_90 : List (List Nat) := [[9,34,260,80],[34,260,144,576],[9,260,144,576],[9,34,144,576],[9,34,260,576],[9,34,260,144],[9,34,260,528],[9,34,144,320],[9,66,20,160],[66,20,288,640]]
theorem q18_3_90_ok : q18_3_90.all (classSafe b18)=true := by decide +kernel
def q18_3_100 : List (List Nat) := [[9,20,288,640],[9,66,288,640],[9,66,20,640],[9,66,20,288],[9,66,20,544],[9,66,36,144],[66,36,272,640],[9,36,272,640],[9,66,272,640],[9,66,36,640]]
theorem q18_3_100_ok : q18_3_100.all (classSafe b18)=true := by decide +kernel
def q18_3_110 : List (List Nat) := [[9,66,36,272],[9,66,36,528],[66,132,272,544],[9,132,272,544],[9,66,272,544],[9,66,132,544],[9,66,132,272],[66,132,528,288],[9,132,528,288],[9,66,528,288]]
theorem q18_3_110_ok : q18_3_110.all (classSafe b18)=true := by decide +kernel
def q18_3_120 : List (List Nat) := [[9,66,132,288],[9,66,132,528],[9,66,260,640],[66,260,144,544],[9,260,144,544],[9,66,144,544],[9,66,260,544],[9,66,260,144],[66,260,528,160],[9,260,528,160]]
theorem q18_3_120_ok : q18_3_120.all (classSafe b18)=true := by decide +kernel
def q18_3_130 : List (List Nat) := [[9,66,528,160],[9,66,260,160],[9,66,260,528],[9,66,144,288],[9,66,272,160],[130,20,288,576],[9,20,288,576],[9,130,288,576],[9,130,20,576],[9,130,20,288]]
theorem q18_3_130_ok : q18_3_130.all (classSafe b18)=true := by decide +kernel
def q18_3_140 : List (List Nat) := [[130,20,544,320],[9,20,544,320],[9,130,544,320],[9,130,20,320],[9,130,20,544],[9,130,36,80],[130,36,272,576],[9,36,272,576],[9,130,272,576],[9,130,36,576]]
theorem q18_3_140_ok : q18_3_140.all (classSafe b18)=true := by decide +kernel
def q18_3_150 : List (List Nat) := [[9,130,36,272],[130,36,528,320],[9,36,528,320],[9,130,528,320],[9,130,36,320],[9,130,36,528],[130,68,272,544],[9,68,272,544],[9,130,272,544],[9,130,68,544]]
theorem q18_3_150_ok : q18_3_150.all (classSafe b18)=true := by decide +kernel
def q18_3_160 : List (List Nat) := [[9,130,68,272],[130,68,528,288],[9,68,528,288],[9,130,528,288],[9,130,68,288],[9,130,68,528],[9,130,260,576],[130,260,80,544],[9,260,80,544],[9,130,80,544]]
theorem q18_3_160_ok : q18_3_160.all (classSafe b18)=true := by decide +kernel
def q18_3_170 : List (List Nat) := [[9,130,260,544],[9,130,260,80],[9,130,260,528],[9,130,80,288],[9,258,20,640],[258,20,160,576],[9,20,160,576],[9,258,160,576],[9,258,20,576],[9,258,20,160]]
theorem q18_3_170_ok : q18_3_170.all (classSafe b18)=true := by decide +kernel
def q18_3_180 : List (List Nat) := [[9,258,20,544],[258,36,80,640],[9,36,80,640],[9,258,80,640],[9,258,36,640],[9,258,36,80],[258,36,144,576],[9,36,144,576],[9,258,144,576],[9,258,36,576]]
theorem q18_3_180_ok : q18_3_180.all (classSafe b18)=true := by decide +kernel
def q18_3_190 : List (List Nat) := [[9,258,36,144],[9,258,36,528],[9,258,68,640],[258,68,144,544],[9,68,144,544],[9,258,144,544],[9,258,68,544],[9,258,68,144],[258,68,528,160],[9,68,528,160]]
theorem q18_3_190_ok : q18_3_190.all (classSafe b18)=true := by decide +kernel
def q18_3_200 : List (List Nat) := [[9,258,528,160],[9,258,68,160],[9,258,68,528],[9,258,132,576],[258,132,80,544],[9,132,80,544],[9,258,80,544],[9,258,132,544],[9,258,132,80],[9,258,132,528]]
theorem q18_3_200_ok : q18_3_200.all (classSafe b18)=true := by decide +kernel
def q18_3_210 : List (List Nat) := [[9,258,80,160],[514,20,160,320],[9,20,160,320],[9,514,160,320],[9,514,20,320],[9,514,20,160],[9,514,20,288],[9,514,36,80],[514,36,144,320],[9,36,144,320]]
theorem q18_3_210_ok : q18_3_210.all (classSafe b18)=true := by decide +kernel
def q18_3_220 : List (List Nat) := [[9,514,144,320],[9,514,36,320],[9,514,36,144],[9,514,36,272],[514,68,144,288],[9,68,144,288],[9,514,144,288],[9,514,68,288],[9,514,68,144],[514,68,272,160]]
theorem q18_3_220_ok : q18_3_220.all (classSafe b18)=true := by decide +kernel
def q18_3_230 : List (List Nat) := [[9,68,272,160],[9,514,272,160],[9,514,68,160],[9,514,68,272],[9,514,132,320],[514,132,80,288],[9,132,80,288],[9,514,80,288],[9,514,132,288],[9,514,132,80]]
theorem q18_3_230_ok : q18_3_230.all (classSafe b18)=true := by decide +kernel
def q18_3_240 : List (List Nat) := [[9,514,132,272],[514,260,80,160],[9,260,80,160],[9,514,80,160],[9,514,260,160],[9,514,260,80],[9,514,260,144]]
theorem q18_3_240_ok : q18_3_240.all (classSafe b18)=true := by decide +kernel
def q18_branch3 : List (List Nat) := q18_3_0 ++ q18_3_10 ++ q18_3_20 ++ q18_3_30 ++ q18_3_40 ++ q18_3_50 ++ q18_3_60 ++ q18_3_70 ++ q18_3_80 ++ q18_3_90 ++ q18_3_100 ++ q18_3_110 ++ q18_3_120 ++ q18_3_130 ++ q18_3_140 ++ q18_3_150 ++ q18_3_160 ++ q18_3_170 ++ q18_3_180 ++ q18_3_190 ++ q18_3_200 ++ q18_3_210 ++ q18_3_220 ++ q18_3_230 ++ q18_3_240
theorem q18_branch3_cover : q18_branch3=branchOK b18 true 3 := by decide +kernel
theorem q18_branch3_ok : q18_branch3.all (classSafe b18)=true := by simp only [q18_branch3,List.all_append,Bool.and_self,q18_3_0_ok,q18_3_10_ok,q18_3_20_ok,q18_3_30_ok,q18_3_40_ok,q18_3_50_ok,q18_3_60_ok,q18_3_70_ok,q18_3_80_ok,q18_3_90_ok,q18_3_100_ok,q18_3_110_ok,q18_3_120_ok,q18_3_130_ok,q18_3_140_ok,q18_3_150_ok,q18_3_160_ok,q18_3_170_ok,q18_3_180_ok,q18_3_190_ok,q18_3_200_ok,q18_3_210_ok,q18_3_220_ok,q18_3_230_ok,q18_3_240_ok]
def q18_4_0 : List (List Nat) := [[6,40,320,640],[17,40,320,640],[17,6,320,640],[17,6,40,640],[17,6,40,320],[17,6,40,576],[17,6,72,160],[6,72,288,640],[17,72,288,640],[17,6,288,640]]
theorem q18_4_0_ok : q18_4_0.all (classSafe b18)=true := by decide +kernel
def q18_4_10 : List (List Nat) := [[17,6,72,640],[17,6,72,288],[17,6,72,544],[6,136,288,576],[17,136,288,576],[17,6,288,576],[17,6,136,576],[17,6,136,288],[6,136,544,320],[17,136,544,320]]
theorem q18_4_10_ok : q18_4_10.all (classSafe b18)=true := by decide +kernel
def q18_4_20 : List (List Nat) := [[17,6,544,320],[17,6,136,320],[17,6,136,544],[17,6,264,640],[6,264,160,576],[17,264,160,576],[17,6,160,576],[17,6,264,576],[17,6,264,160],[17,6,264,544]]
theorem q18_4_20_ok : q18_4_20.all (classSafe b18)=true := by decide +kernel
def q18_4_30 : List (List Nat) := [[6,520,160,320],[17,520,160,320],[17,6,160,320],[17,6,520,320],[17,6,520,160],[17,6,520,288],[10,36,320,640],[17,36,320,640],[17,10,320,640],[17,10,36,640]]
theorem q18_4_30_ok : q18_4_30.all (classSafe b18)=true := by decide +kernel
def q18_4_40 : List (List Nat) := [[17,10,36,320],[17,10,36,576],[17,10,68,160],[10,68,288,640],[17,68,288,640],[17,10,288,640],[17,10,68,640],[17,10,68,288],[17,10,68,544],[10,132,288,576]]
theorem q18_4_40_ok : q18_4_40.all (classSafe b18)=true := by decide +kernel
def q18_4_50 : List (List Nat) := [[17,132,288,576],[17,10,288,576],[17,10,132,576],[17,10,132,288],[10,132,544,320],[17,132,544,320],[17,10,544,320],[17,10,132,320],[17,10,132,544],[17,10,260,640]]
theorem q18_4_50_ok : q18_4_50.all (classSafe b18)=true := by decide +kernel
def q18_4_60 : List (List Nat) := [[10,260,160,576],[17,260,160,576],[17,10,160,576],[17,10,260,576],[17,10,260,160],[17,10,260,544],[17,10,160,320],[17,34,320,640],[17,34,68,136],[34,68,264,640]]
theorem q18_4_60_ok : q18_4_60.all (classSafe b18)=true := by decide +kernel
def q18_4_70 : List (List Nat) := [[17,68,264,640],[17,34,264,640],[17,34,68,640],[17,34,68,264],[17,34,68,520],[17,34,132,72],[34,132,264,576],[17,132,264,576],[17,34,264,576],[17,34,132,576]]
theorem q18_4_70_ok : q18_4_70.all (classSafe b18)=true := by decide +kernel
def q18_4_80 : List (List Nat) := [[17,34,132,264],[34,132,520,320],[17,132,520,320],[17,34,520,320],[17,34,132,320],[17,34,132,520],[34,260,72,640],[17,260,72,640],[17,34,72,640],[17,34,260,640]]
theorem q18_4_80_ok : q18_4_80.all (classSafe b18)=true := by decide +kernel
def q18_4_90 : List (List Nat) := [[17,34,260,72],[34,260,136,576],[17,260,136,576],[17,34,136,576],[17,34,260,576],[17,34,260,136],[17,34,260,520],[17,34,136,320],[17,66,288,640],[17,66,36,136]]
theorem q18_4_90_ok : q18_4_90.all (classSafe b18)=true := by decide +kernel
def q18_4_100 : List (List Nat) := [[66,36,264,640],[17,36,264,640],[17,66,264,640],[17,66,36,640],[17,66,36,264],[17,66,36,520],[17,66,132,40],[66,132,264,544],[17,132,264,544],[17,66,264,544]]
theorem q18_4_100_ok : q18_4_100.all (classSafe b18)=true := by decide +kernel
def q18_4_110 : List (List Nat) := [[17,66,132,544],[17,66,132,264],[66,132,520,288],[17,132,520,288],[17,66,520,288],[17,66,132,288],[17,66,132,520],[66,260,40,640],[17,260,40,640],[17,66,40,640]]
theorem q18_4_110_ok : q18_4_110.all (classSafe b18)=true := by decide +kernel
def q18_4_120 : List (List Nat) := [[17,66,260,640],[17,66,260,40],[66,260,136,544],[17,260,136,544],[17,66,136,544],[17,66,260,544],[17,66,260,136],[66,260,520,160],[17,260,520,160],[17,66,520,160]]
theorem q18_4_120_ok : q18_4_120.all (classSafe b18)=true := by decide +kernel
def q18_4_130 : List (List Nat) := [[17,66,260,160],[17,66,260,520],[17,66,136,288],[17,66,264,160],[17,130,288,576],[17,130,544,320],[17,130,36,72],[130,36,264,576],[17,36,264,576],[17,130,264,576]]
theorem q18_4_130_ok : q18_4_130.all (classSafe b18)=true := by decide +kernel
def q18_4_140 : List (List Nat) := [[17,130,36,576],[17,130,36,264],[130,36,520,320],[17,36,520,320],[17,130,520,320],[17,130,36,320],[17,130,36,520],[17,130,68,40],[130,68,264,544],[17,68,264,544]]
theorem q18_4_140_ok : q18_4_140.all (classSafe b18)=true := by decide +kernel
def q18_4_150 : List (List Nat) := [[17,130,264,544],[17,130,68,544],[17,130,68,264],[130,68,520,288],[17,68,520,288],[17,130,520,288],[17,130,68,288],[17,130,68,520],[130,260,40,576],[17,260,40,576]]
theorem q18_4_150_ok : q18_4_150.all (classSafe b18)=true := by decide +kernel
def q18_4_160 : List (List Nat) := [[17,130,40,576],[17,130,260,576],[17,130,260,40],[130,260,72,544],[17,260,72,544],[17,130,72,544],[17,130,260,544],[17,130,260,72],[17,130,260,520],[17,130,40,320]]
theorem q18_4_160_ok : q18_4_160.all (classSafe b18)=true := by decide +kernel
def q18_4_170 : List (List Nat) := [[17,130,72,288],[17,258,160,576],[258,36,72,640],[17,36,72,640],[17,258,72,640],[17,258,36,640],[17,258,36,72],[258,36,136,576],[17,36,136,576],[17,258,136,576]]
theorem q18_4_170_ok : q18_4_170.all (classSafe b18)=true := by decide +kernel
def q18_4_180 : List (List Nat) := [[17,258,36,576],[17,258,36,136],[17,258,36,520],[258,68,40,640],[17,68,40,640],[17,258,40,640],[17,258,68,640],[17,258,68,40],[258,68,136,544],[17,68,136,544]]
theorem q18_4_180_ok : q18_4_180.all (classSafe b18)=true := by decide +kernel
def q18_4_190 : List (List Nat) := [[17,258,136,544],[17,258,68,544],[17,258,68,136],[258,68,520,160],[17,68,520,160],[17,258,520,160],[17,258,68,160],[17,258,68,520],[258,132,40,576],[17,132,40,576]]
theorem q18_4_190_ok : q18_4_190.all (classSafe b18)=true := by decide +kernel
def q18_4_200 : List (List Nat) := [[17,258,40,576],[17,258,132,576],[17,258,132,40],[258,132,72,544],[17,132,72,544],[17,258,72,544],[17,258,132,544],[17,258,132,72],[17,258,132,520],[17,258,72,160]]
theorem q18_4_200_ok : q18_4_200.all (classSafe b18)=true := by decide +kernel
def q18_4_210 : List (List Nat) := [[17,514,160,320],[17,514,36,72],[514,36,136,320],[17,36,136,320],[17,514,136,320],[17,514,36,320],[17,514,36,136],[17,514,36,264],[17,514,68,40],[514,68,136,288]]
theorem q18_4_210_ok : q18_4_210.all (classSafe b18)=true := by decide +kernel
def q18_4_220 : List (List Nat) := [[17,68,136,288],[17,514,136,288],[17,514,68,288],[17,514,68,136],[514,68,264,160],[17,68,264,160],[17,514,264,160],[17,514,68,160],[17,514,68,264],[514,132,40,320]]
theorem q18_4_220_ok : q18_4_220.all (classSafe b18)=true := by decide +kernel
def q18_4_230 : List (List Nat) := [[17,132,40,320],[17,514,40,320],[17,514,132,320],[17,514,132,40],[514,132,72,288],[17,132,72,288],[17,514,72,288],[17,514,132,288],[17,514,132,72],[17,514,132,264]]
theorem q18_4_230_ok : q18_4_230.all (classSafe b18)=true := by decide +kernel
def q18_4_240 : List (List Nat) := [[17,514,260,40],[514,260,72,160],[17,260,72,160],[17,514,72,160],[17,514,260,160],[17,514,260,72],[17,514,260,136]]
theorem q18_4_240_ok : q18_4_240.all (classSafe b18)=true := by decide +kernel
def q18_branch4 : List (List Nat) := q18_4_0 ++ q18_4_10 ++ q18_4_20 ++ q18_4_30 ++ q18_4_40 ++ q18_4_50 ++ q18_4_60 ++ q18_4_70 ++ q18_4_80 ++ q18_4_90 ++ q18_4_100 ++ q18_4_110 ++ q18_4_120 ++ q18_4_130 ++ q18_4_140 ++ q18_4_150 ++ q18_4_160 ++ q18_4_170 ++ q18_4_180 ++ q18_4_190 ++ q18_4_200 ++ q18_4_210 ++ q18_4_220 ++ q18_4_230 ++ q18_4_240
theorem q18_branch4_cover : q18_branch4=branchOK b18 true 4 := by decide +kernel
theorem q18_branch4_ok : q18_branch4.all (classSafe b18)=true := by simp only [q18_branch4,List.all_append,Bool.and_self,q18_4_0_ok,q18_4_10_ok,q18_4_20_ok,q18_4_30_ok,q18_4_40_ok,q18_4_50_ok,q18_4_60_ok,q18_4_70_ok,q18_4_80_ok,q18_4_90_ok,q18_4_100_ok,q18_4_110_ok,q18_4_120_ok,q18_4_130_ok,q18_4_140_ok,q18_4_150_ok,q18_4_160_ok,q18_4_170_ok,q18_4_180_ok,q18_4_190_ok,q18_4_200_ok,q18_4_210_ok,q18_4_220_ok,q18_4_230_ok,q18_4_240_ok]
def q18_5_0 : List (List Nat) := [[33,6,320,640],[33,6,72,144],[6,72,272,640],[33,72,272,640],[33,6,272,640],[33,6,72,640],[33,6,72,272],[33,6,72,528],[33,6,136,80],[6,136,272,576]]
theorem q18_5_0_ok : q18_5_0.all (classSafe b18)=true := by decide +kernel
def q18_5_10 : List (List Nat) := [[33,136,272,576],[33,6,272,576],[33,6,136,576],[33,6,136,272],[6,136,528,320],[33,136,528,320],[33,6,528,320],[33,6,136,320],[33,6,136,528],[6,264,80,640]]
theorem q18_5_10_ok : q18_5_10.all (classSafe b18)=true := by decide +kernel
def q18_5_20 : List (List Nat) := [[33,264,80,640],[33,6,80,640],[33,6,264,640],[33,6,264,80],[6,264,144,576],[33,264,144,576],[33,6,144,576],[33,6,264,576],[33,6,264,144],[33,6,264,528]]
theorem q18_5_20_ok : q18_5_20.all (classSafe b18)=true := by decide +kernel
def q18_5_30 : List (List Nat) := [[33,6,520,80],[6,520,144,320],[33,520,144,320],[33,6,144,320],[33,6,520,320],[33,6,520,144],[33,6,520,272],[10,20,320,640],[33,20,320,640],[33,10,320,640]]
theorem q18_5_30_ok : q18_5_30.all (classSafe b18)=true := by decide +kernel
def q18_5_40 : List (List Nat) := [[33,10,20,640],[33,10,20,320],[33,10,20,576],[33,10,68,144],[10,68,272,640],[33,68,272,640],[33,10,272,640],[33,10,68,640],[33,10,68,272],[33,10,68,528]]
theorem q18_5_40_ok : q18_5_40.all (classSafe b18)=true := by decide +kernel
def q18_5_50 : List (List Nat) := [[33,10,132,80],[10,132,272,576],[33,132,272,576],[33,10,272,576],[33,10,132,576],[33,10,132,272],[10,132,528,320],[33,132,528,320],[33,10,528,320],[33,10,132,320]]
theorem q18_5_50_ok : q18_5_50.all (classSafe b18)=true := by decide +kernel
def q18_5_60 : List (List Nat) := [[33,10,132,528],[10,260,80,640],[33,260,80,640],[33,10,80,640],[33,10,260,640],[33,10,260,80],[10,260,144,576],[33,260,144,576],[33,10,144,576],[33,10,260,576]]
theorem q18_5_60_ok : q18_5_60.all (classSafe b18)=true := by decide +kernel
def q18_5_70 : List (List Nat) := [[33,10,260,144],[33,10,260,528],[33,10,144,320],[33,18,320,640],[33,18,68,136],[18,68,264,640],[33,68,264,640],[33,18,264,640],[33,18,68,640],[33,18,68,264]]
theorem q18_5_70_ok : q18_5_70.all (classSafe b18)=true := by decide +kernel
def q18_5_80 : List (List Nat) := [[33,18,68,520],[33,18,132,72],[18,132,264,576],[33,132,264,576],[33,18,264,576],[33,18,132,576],[33,18,132,264],[18,132,520,320],[33,132,520,320],[33,18,520,320]]
theorem q18_5_80_ok : q18_5_80.all (classSafe b18)=true := by decide +kernel
def q18_5_90 : List (List Nat) := [[33,18,132,320],[33,18,132,520],[18,260,72,640],[33,260,72,640],[33,18,72,640],[33,18,260,640],[33,18,260,72],[18,260,136,576],[33,260,136,576],[33,18,136,576]]
theorem q18_5_90_ok : q18_5_90.all (classSafe b18)=true := by decide +kernel
def q18_5_100 : List (List Nat) := [[33,18,260,576],[33,18,260,136],[33,18,260,520],[33,18,136,320],[33,66,272,640],[33,66,20,136],[66,20,264,640],[33,20,264,640],[33,66,264,640],[33,66,20,640]]
theorem q18_5_100_ok : q18_5_100.all (classSafe b18)=true := by decide +kernel
def q18_5_110 : List (List Nat) := [[33,66,20,264],[33,66,20,520],[66,132,264,528],[33,132,264,528],[33,66,264,528],[33,66,132,528],[33,66,132,264],[66,132,520,272],[33,132,520,272],[33,66,520,272]]
theorem q18_5_110_ok : q18_5_110.all (classSafe b18)=true := by decide +kernel
def q18_5_120 : List (List Nat) := [[33,66,132,272],[33,66,132,520],[33,66,260,640],[66,260,136,528],[33,260,136,528],[33,66,136,528],[33,66,260,528],[33,66,260,136],[66,260,520,144],[33,260,520,144]]
theorem q18_5_120_ok : q18_5_120.all (classSafe b18)=true := by decide +kernel
def q18_5_130 : List (List Nat) := [[33,66,520,144],[33,66,260,144],[33,66,260,520],[33,66,136,272],[33,66,264,144],[33,130,272,576],[33,130,528,320],[33,130,20,72],[130,20,264,576],[33,20,264,576]]
theorem q18_5_130_ok : q18_5_130.all (classSafe b18)=true := by decide +kernel
def q18_5_140 : List (List Nat) := [[33,130,264,576],[33,130,20,576],[33,130,20,264],[130,20,520,320],[33,20,520,320],[33,130,520,320],[33,130,20,320],[33,130,20,520],[130,68,264,528],[33,68,264,528]]
theorem q18_5_140_ok : q18_5_140.all (classSafe b18)=true := by decide +kernel
def q18_5_150 : List (List Nat) := [[33,130,264,528],[33,130,68,528],[33,130,68,264],[130,68,520,272],[33,68,520,272],[33,130,520,272],[33,130,68,272],[33,130,68,520],[33,130,260,576],[130,260,72,528]]
theorem q18_5_150_ok : q18_5_150.all (classSafe b18)=true := by decide +kernel
def q18_5_160 : List (List Nat) := [[33,260,72,528],[33,130,72,528],[33,130,260,528],[33,130,260,72],[130,260,520,80],[33,260,520,80],[33,130,520,80],[33,130,260,80],[33,130,260,520],[33,130,72,272]]
theorem q18_5_160_ok : q18_5_160.all (classSafe b18)=true := by decide +kernel
def q18_5_170 : List (List Nat) := [[33,130,264,80],[33,258,80,640],[33,258,144,576],[258,20,72,640],[33,20,72,640],[33,258,72,640],[33,258,20,640],[33,258,20,72],[258,20,136,576],[33,20,136,576]]
theorem q18_5_170_ok : q18_5_170.all (classSafe b18)=true := by decide +kernel
def q18_5_180 : List (List Nat) := [[33,258,136,576],[33,258,20,576],[33,258,20,136],[33,258,20,520],[33,258,68,640],[258,68,136,528],[33,68,136,528],[33,258,136,528],[33,258,68,528],[33,258,68,136]]
theorem q18_5_180_ok : q18_5_180.all (classSafe b18)=true := by decide +kernel
def q18_5_190 : List (List Nat) := [[258,68,520,144],[33,68,520,144],[33,258,520,144],[33,258,68,144],[33,258,68,520],[33,258,132,576],[258,132,72,528],[33,132,72,528],[33,258,72,528],[33,258,132,528]]
theorem q18_5_190_ok : q18_5_190.all (classSafe b18)=true := by decide +kernel
def q18_5_200 : List (List Nat) := [[33,258,132,72],[258,132,520,80],[33,132,520,80],[33,258,520,80],[33,258,132,80],[33,258,132,520],[33,258,72,144],[33,258,136,80],[33,514,144,320],[33,514,20,72]]
theorem q18_5_200_ok : q18_5_200.all (classSafe b18)=true := by decide +kernel
def q18_5_210 : List (List Nat) := [[514,20,136,320],[33,20,136,320],[33,514,136,320],[33,514,20,320],[33,514,20,136],[33,514,20,264],[514,68,136,272],[33,68,136,272],[33,514,136,272],[33,514,68,272]]
theorem q18_5_210_ok : q18_5_210.all (classSafe b18)=true := by decide +kernel
def q18_5_220 : List (List Nat) := [[33,514,68,136],[514,68,264,144],[33,68,264,144],[33,514,264,144],[33,514,68,144],[33,514,68,264],[33,514,132,320],[514,132,72,272],[33,132,72,272],[33,514,72,272]]
theorem q18_5_220_ok : q18_5_220.all (classSafe b18)=true := by decide +kernel
def q18_5_230 : List (List Nat) := [[33,514,132,272],[33,514,132,72],[514,132,264,80],[33,132,264,80],[33,514,264,80],[33,514,132,80],[33,514,132,264],[514,260,72,144],[33,260,72,144],[33,514,72,144]]
theorem q18_5_230_ok : q18_5_230.all (classSafe b18)=true := by decide +kernel
def q18_5_240 : List (List Nat) := [[33,514,260,144],[33,514,260,72],[514,260,136,80],[33,260,136,80],[33,514,136,80],[33,514,260,80],[33,514,260,136]]
theorem q18_5_240_ok : q18_5_240.all (classSafe b18)=true := by decide +kernel
def q18_branch5 : List (List Nat) := q18_5_0 ++ q18_5_10 ++ q18_5_20 ++ q18_5_30 ++ q18_5_40 ++ q18_5_50 ++ q18_5_60 ++ q18_5_70 ++ q18_5_80 ++ q18_5_90 ++ q18_5_100 ++ q18_5_110 ++ q18_5_120 ++ q18_5_130 ++ q18_5_140 ++ q18_5_150 ++ q18_5_160 ++ q18_5_170 ++ q18_5_180 ++ q18_5_190 ++ q18_5_200 ++ q18_5_210 ++ q18_5_220 ++ q18_5_230 ++ q18_5_240
theorem q18_branch5_cover : q18_branch5=branchOK b18 true 5 := by decide +kernel
theorem q18_branch5_ok : q18_branch5.all (classSafe b18)=true := by simp only [q18_branch5,List.all_append,Bool.and_self,q18_5_0_ok,q18_5_10_ok,q18_5_20_ok,q18_5_30_ok,q18_5_40_ok,q18_5_50_ok,q18_5_60_ok,q18_5_70_ok,q18_5_80_ok,q18_5_90_ok,q18_5_100_ok,q18_5_110_ok,q18_5_120_ok,q18_5_130_ok,q18_5_140_ok,q18_5_150_ok,q18_5_160_ok,q18_5_170_ok,q18_5_180_ok,q18_5_190_ok,q18_5_200_ok,q18_5_210_ok,q18_5_220_ok,q18_5_230_ok,q18_5_240_ok]
def q18_6_0 : List (List Nat) := [[65,6,288,640],[65,6,40,144],[6,40,272,640],[65,40,272,640],[65,6,272,640],[65,6,40,640],[65,6,40,272],[65,6,40,528],[6,136,272,544],[65,136,272,544]]
theorem q18_6_0_ok : q18_6_0.all (classSafe b18)=true := by decide +kernel
def q18_6_10 : List (List Nat) := [[65,6,272,544],[65,6,136,544],[65,6,136,272],[6,136,528,288],[65,136,528,288],[65,6,528,288],[65,6,136,288],[65,6,136,528],[65,6,264,640],[6,264,144,544]]
theorem q18_6_10_ok : q18_6_10.all (classSafe b18)=true := by decide +kernel
def q18_6_20 : List (List Nat) := [[65,264,144,544],[65,6,144,544],[65,6,264,544],[65,6,264,144],[6,264,528,160],[65,264,528,160],[65,6,528,160],[65,6,264,160],[65,6,264,528],[6,520,144,288]]
theorem q18_6_20_ok : q18_6_20.all (classSafe b18)=true := by decide +kernel
def q18_6_30 : List (List Nat) := [[65,520,144,288],[65,6,144,288],[65,6,520,288],[65,6,520,144],[6,520,272,160],[65,520,272,160],[65,6,272,160],[65,6,520,160],[65,6,520,272],[65,10,20,160]]
theorem q18_6_30_ok : q18_6_30.all (classSafe b18)=true := by decide +kernel
def q18_6_40 : List (List Nat) := [[10,20,288,640],[65,20,288,640],[65,10,288,640],[65,10,20,640],[65,10,20,288],[65,10,20,544],[65,10,36,144],[10,36,272,640],[65,36,272,640],[65,10,272,640]]
theorem q18_6_40_ok : q18_6_40.all (classSafe b18)=true := by decide +kernel
def q18_6_50 : List (List Nat) := [[65,10,36,640],[65,10,36,272],[65,10,36,528],[10,132,272,544],[65,132,272,544],[65,10,272,544],[65,10,132,544],[65,10,132,272],[10,132,528,288],[65,132,528,288]]
theorem q18_6_50_ok : q18_6_50.all (classSafe b18)=true := by decide +kernel
def q18_6_60 : List (List Nat) := [[65,10,528,288],[65,10,132,288],[65,10,132,528],[65,10,260,640],[10,260,144,544],[65,260,144,544],[65,10,144,544],[65,10,260,544],[65,10,260,144],[10,260,528,160]]
theorem q18_6_60_ok : q18_6_60.all (classSafe b18)=true := by decide +kernel
def q18_6_70 : List (List Nat) := [[65,260,528,160],[65,10,528,160],[65,10,260,160],[65,10,260,528],[65,10,144,288],[65,10,272,160],[65,18,288,640],[65,18,36,136],[18,36,264,640],[65,36,264,640]]
theorem q18_6_70_ok : q18_6_70.all (classSafe b18)=true := by decide +kernel
def q18_6_80 : List (List Nat) := [[65,18,264,640],[65,18,36,640],[65,18,36,264],[65,18,36,520],[65,18,132,40],[18,132,264,544],[65,132,264,544],[65,18,264,544],[65,18,132,544],[65,18,132,264]]
theorem q18_6_80_ok : q18_6_80.all (classSafe b18)=true := by decide +kernel
def q18_6_90 : List (List Nat) := [[18,132,520,288],[65,132,520,288],[65,18,520,288],[65,18,132,288],[65,18,132,520],[18,260,40,640],[65,260,40,640],[65,18,40,640],[65,18,260,640],[65,18,260,40]]
theorem q18_6_90_ok : q18_6_90.all (classSafe b18)=true := by decide +kernel
def q18_6_100 : List (List Nat) := [[18,260,136,544],[65,260,136,544],[65,18,136,544],[65,18,260,544],[65,18,260,136],[18,260,520,160],[65,260,520,160],[65,18,520,160],[65,18,260,160],[65,18,260,520]]
theorem q18_6_100_ok : q18_6_100.all (classSafe b18)=true := by decide +kernel
def q18_6_110 : List (List Nat) := [[65,18,136,288],[65,18,264,160],[65,34,272,640],[65,34,20,136],[34,20,264,640],[65,20,264,640],[65,34,264,640],[65,34,20,640],[65,34,20,264],[65,34,20,520]]
theorem q18_6_110_ok : q18_6_110.all (classSafe b18)=true := by decide +kernel
def q18_6_120 : List (List Nat) := [[34,132,264,528],[65,132,264,528],[65,34,264,528],[65,34,132,528],[65,34,132,264],[34,132,520,272],[65,132,520,272],[65,34,520,272],[65,34,132,272],[65,34,132,520]]
theorem q18_6_120_ok : q18_6_120.all (classSafe b18)=true := by decide +kernel
def q18_6_130 : List (List Nat) := [[65,34,260,640],[34,260,136,528],[65,260,136,528],[65,34,136,528],[65,34,260,528],[65,34,260,136],[34,260,520,144],[65,260,520,144],[65,34,520,144],[65,34,260,144]]
theorem q18_6_130_ok : q18_6_130.all (classSafe b18)=true := by decide +kernel
def q18_6_140 : List (List Nat) := [[65,34,260,520],[65,34,136,272],[65,34,264,144],[65,130,272,544],[65,130,528,288],[65,130,20,40],[130,20,264,544],[65,20,264,544],[65,130,264,544],[65,130,20,544]]
theorem q18_6_140_ok : q18_6_140.all (classSafe b18)=true := by decide +kernel
def q18_6_150 : List (List Nat) := [[65,130,20,264],[130,20,520,288],[65,20,520,288],[65,130,520,288],[65,130,20,288],[65,130,20,520],[130,36,264,528],[65,36,264,528],[65,130,264,528],[65,130,36,528]]
theorem q18_6_150_ok : q18_6_150.all (classSafe b18)=true := by decide +kernel
def q18_6_160 : List (List Nat) := [[65,130,36,264],[130,36,520,272],[65,36,520,272],[65,130,520,272],[65,130,36,272],[65,130,36,520],[65,130,260,544],[130,260,40,528],[65,260,40,528],[65,130,40,528]]
theorem q18_6_160_ok : q18_6_160.all (classSafe b18)=true := by decide +kernel
def q18_6_170 : List (List Nat) := [[65,130,260,528],[65,130,260,40],[65,130,260,520],[65,130,40,272],[65,258,144,544],[65,258,528,160],[258,20,40,640],[65,20,40,640],[65,258,40,640],[65,258,20,640]]
theorem q18_6_170_ok : q18_6_170.all (classSafe b18)=true := by decide +kernel
def q18_6_180 : List (List Nat) := [[65,258,20,40],[258,20,136,544],[65,20,136,544],[65,258,136,544],[65,258,20,544],[65,258,20,136],[258,20,520,160],[65,20,520,160],[65,258,520,160],[65,258,20,160]]
theorem q18_6_180_ok : q18_6_180.all (classSafe b18)=true := by decide +kernel
def q18_6_190 : List (List Nat) := [[65,258,20,520],[65,258,36,640],[258,36,136,528],[65,36,136,528],[65,258,136,528],[65,258,36,528],[65,258,36,136],[258,36,520,144],[65,36,520,144],[65,258,520,144]]
theorem q18_6_190_ok : q18_6_190.all (classSafe b18)=true := by decide +kernel
def q18_6_200 : List (List Nat) := [[65,258,36,144],[65,258,36,520],[65,258,132,544],[258,132,40,528],[65,132,40,528],[65,258,40,528],[65,258,132,528],[65,258,132,40],[65,258,132,520],[65,258,40,144]]
theorem q18_6_200_ok : q18_6_200.all (classSafe b18)=true := by decide +kernel
def q18_6_210 : List (List Nat) := [[65,514,144,288],[65,514,272,160],[65,514,20,40],[514,20,136,288],[65,20,136,288],[65,514,136,288],[65,514,20,288],[65,514,20,136],[514,20,264,160],[65,20,264,160]]
theorem q18_6_210_ok : q18_6_210.all (classSafe b18)=true := by decide +kernel
def q18_6_220 : List (List Nat) := [[65,514,264,160],[65,514,20,160],[65,514,20,264],[514,36,136,272],[65,36,136,272],[65,514,136,272],[65,514,36,272],[65,514,36,136],[514,36,264,144],[65,36,264,144]]
theorem q18_6_220_ok : q18_6_220.all (classSafe b18)=true := by decide +kernel
def q18_6_230 : List (List Nat) := [[65,514,264,144],[65,514,36,144],[65,514,36,264],[65,514,132,288],[514,132,40,272],[65,132,40,272],[65,514,40,272],[65,514,132,272],[65,514,132,40],[65,514,132,264]]
theorem q18_6_230_ok : q18_6_230.all (classSafe b18)=true := by decide +kernel
def q18_6_240 : List (List Nat) := [[65,514,260,160],[514,260,40,144],[65,260,40,144],[65,514,40,144],[65,514,260,144],[65,514,260,40],[65,514,260,136]]
theorem q18_6_240_ok : q18_6_240.all (classSafe b18)=true := by decide +kernel
def q18_branch6 : List (List Nat) := q18_6_0 ++ q18_6_10 ++ q18_6_20 ++ q18_6_30 ++ q18_6_40 ++ q18_6_50 ++ q18_6_60 ++ q18_6_70 ++ q18_6_80 ++ q18_6_90 ++ q18_6_100 ++ q18_6_110 ++ q18_6_120 ++ q18_6_130 ++ q18_6_140 ++ q18_6_150 ++ q18_6_160 ++ q18_6_170 ++ q18_6_180 ++ q18_6_190 ++ q18_6_200 ++ q18_6_210 ++ q18_6_220 ++ q18_6_230 ++ q18_6_240
theorem q18_branch6_cover : q18_branch6=branchOK b18 true 6 := by decide +kernel
theorem q18_branch6_ok : q18_branch6.all (classSafe b18)=true := by simp only [q18_branch6,List.all_append,Bool.and_self,q18_6_0_ok,q18_6_10_ok,q18_6_20_ok,q18_6_30_ok,q18_6_40_ok,q18_6_50_ok,q18_6_60_ok,q18_6_70_ok,q18_6_80_ok,q18_6_90_ok,q18_6_100_ok,q18_6_110_ok,q18_6_120_ok,q18_6_130_ok,q18_6_140_ok,q18_6_150_ok,q18_6_160_ok,q18_6_170_ok,q18_6_180_ok,q18_6_190_ok,q18_6_200_ok,q18_6_210_ok,q18_6_220_ok,q18_6_230_ok,q18_6_240_ok]
def q18_7_0 : List (List Nat) := [[129,6,288,576],[129,6,544,320],[129,6,40,80],[6,40,272,576],[129,40,272,576],[129,6,272,576],[129,6,40,576],[129,6,40,272],[6,40,528,320],[129,40,528,320]]
theorem q18_7_0_ok : q18_7_0.all (classSafe b18)=true := by decide +kernel
def q18_7_10 : List (List Nat) := [[129,6,528,320],[129,6,40,320],[129,6,40,528],[6,72,272,544],[129,72,272,544],[129,6,272,544],[129,6,72,544],[129,6,72,272],[6,72,528,288],[129,72,528,288]]
theorem q18_7_10_ok : q18_7_10.all (classSafe b18)=true := by decide +kernel
def q18_7_20 : List (List Nat) := [[129,6,528,288],[129,6,72,288],[129,6,72,528],[129,6,264,576],[6,264,80,544],[129,264,80,544],[129,6,80,544],[129,6,264,544],[129,6,264,80],[129,6,264,528]]
theorem q18_7_20_ok : q18_7_20.all (classSafe b18)=true := by decide +kernel
def q18_7_30 : List (List Nat) := [[129,6,520,320],[6,520,80,288],[129,520,80,288],[129,6,80,288],[129,6,520,288],[129,6,520,80],[129,6,520,272],[10,20,288,576],[129,20,288,576],[129,10,288,576]]
theorem q18_7_30_ok : q18_7_30.all (classSafe b18)=true := by decide +kernel
def q18_7_40 : List (List Nat) := [[129,10,20,576],[129,10,20,288],[10,20,544,320],[129,20,544,320],[129,10,544,320],[129,10,20,320],[129,10,20,544],[129,10,36,80],[10,36,272,576],[129,36,272,576]]
theorem q18_7_40_ok : q18_7_40.all (classSafe b18)=true := by decide +kernel
def q18_7_50 : List (List Nat) := [[129,10,272,576],[129,10,36,576],[129,10,36,272],[10,36,528,320],[129,36,528,320],[129,10,528,320],[129,10,36,320],[129,10,36,528],[10,68,272,544],[129,68,272,544]]
theorem q18_7_50_ok : q18_7_50.all (classSafe b18)=true := by decide +kernel
def q18_7_60 : List (List Nat) := [[129,10,272,544],[129,10,68,544],[129,10,68,272],[10,68,528,288],[129,68,528,288],[129,10,528,288],[129,10,68,288],[129,10,68,528],[129,10,260,576],[10,260,80,544]]
theorem q18_7_60_ok : q18_7_60.all (classSafe b18)=true := by decide +kernel
def q18_7_70 : List (List Nat) := [[129,260,80,544],[129,10,80,544],[129,10,260,544],[129,10,260,80],[129,10,260,528],[129,10,80,288],[129,18,288,576],[129,18,544,320],[129,18,36,72],[18,36,264,576]]
theorem q18_7_70_ok : q18_7_70.all (classSafe b18)=true := by decide +kernel
def q18_7_80 : List (List Nat) := [[129,36,264,576],[129,18,264,576],[129,18,36,576],[129,18,36,264],[18,36,520,320],[129,36,520,320],[129,18,520,320],[129,18,36,320],[129,18,36,520],[129,18,68,40]]
theorem q18_7_80_ok : q18_7_80.all (classSafe b18)=true := by decide +kernel
def q18_7_90 : List (List Nat) := [[18,68,264,544],[129,68,264,544],[129,18,264,544],[129,18,68,544],[129,18,68,264],[18,68,520,288],[129,68,520,288],[129,18,520,288],[129,18,68,288],[129,18,68,520]]
theorem q18_7_90_ok : q18_7_90.all (classSafe b18)=true := by decide +kernel
def q18_7_100 : List (List Nat) := [[18,260,40,576],[129,260,40,576],[129,18,40,576],[129,18,260,576],[129,18,260,40],[18,260,72,544],[129,260,72,544],[129,18,72,544],[129,18,260,544],[129,18,260,72]]
theorem q18_7_100_ok : q18_7_100.all (classSafe b18)=true := by decide +kernel
def q18_7_110 : List (List Nat) := [[129,18,260,520],[129,18,40,320],[129,18,72,288],[129,34,272,576],[129,34,528,320],[129,34,20,72],[34,20,264,576],[129,20,264,576],[129,34,264,576],[129,34,20,576]]
theorem q18_7_110_ok : q18_7_110.all (classSafe b18)=true := by decide +kernel
def q18_7_120 : List (List Nat) := [[129,34,20,264],[34,20,520,320],[129,20,520,320],[129,34,520,320],[129,34,20,320],[129,34,20,520],[34,68,264,528],[129,68,264,528],[129,34,264,528],[129,34,68,528]]
theorem q18_7_120_ok : q18_7_120.all (classSafe b18)=true := by decide +kernel
def q18_7_130 : List (List Nat) := [[129,34,68,264],[34,68,520,272],[129,68,520,272],[129,34,520,272],[129,34,68,272],[129,34,68,520],[129,34,260,576],[34,260,72,528],[129,260,72,528],[129,34,72,528]]
theorem q18_7_130_ok : q18_7_130.all (classSafe b18)=true := by decide +kernel
def q18_7_140 : List (List Nat) := [[129,34,260,528],[129,34,260,72],[34,260,520,80],[129,260,520,80],[129,34,520,80],[129,34,260,80],[129,34,260,520],[129,34,72,272],[129,34,264,80],[129,66,272,544]]
theorem q18_7_140_ok : q18_7_140.all (classSafe b18)=true := by decide +kernel
def q18_7_150 : List (List Nat) := [[129,66,528,288],[129,66,20,40],[66,20,264,544],[129,20,264,544],[129,66,264,544],[129,66,20,544],[129,66,20,264],[66,20,520,288],[129,20,520,288],[129,66,520,288]]
theorem q18_7_150_ok : q18_7_150.all (classSafe b18)=true := by decide +kernel
def q18_7_160 : List (List Nat) := [[129,66,20,288],[129,66,20,520],[66,36,264,528],[129,36,264,528],[129,66,264,528],[129,66,36,528],[129,66,36,264],[66,36,520,272],[129,36,520,272],[129,66,520,272]]
theorem q18_7_160_ok : q18_7_160.all (classSafe b18)=true := by decide +kernel
def q18_7_170 : List (List Nat) := [[129,66,36,272],[129,66,36,520],[129,66,260,544],[66,260,40,528],[129,260,40,528],[129,66,40,528],[129,66,260,528],[129,66,260,40],[129,66,260,520],[129,66,40,272]]
theorem q18_7_170_ok : q18_7_170.all (classSafe b18)=true := by decide +kernel
def q18_7_180 : List (List Nat) := [[129,258,80,544],[258,20,40,576],[129,20,40,576],[129,258,40,576],[129,258,20,576],[129,258,20,40],[258,20,72,544],[129,20,72,544],[129,258,72,544],[129,258,20,544]]
theorem q18_7_180_ok : q18_7_180.all (classSafe b18)=true := by decide +kernel
def q18_7_190 : List (List Nat) := [[129,258,20,72],[129,258,20,520],[129,258,36,576],[258,36,72,528],[129,36,72,528],[129,258,72,528],[129,258,36,528],[129,258,36,72],[258,36,520,80],[129,36,520,80]]
theorem q18_7_190_ok : q18_7_190.all (classSafe b18)=true := by decide +kernel
def q18_7_200 : List (List Nat) := [[129,258,520,80],[129,258,36,80],[129,258,36,520],[129,258,68,544],[258,68,40,528],[129,68,40,528],[129,258,40,528],[129,258,68,528],[129,258,68,40],[129,258,68,520]]
theorem q18_7_200_ok : q18_7_200.all (classSafe b18)=true := by decide +kernel
def q18_7_210 : List (List Nat) := [[129,258,40,80],[129,514,80,288],[514,20,40,320],[129,20,40,320],[129,514,40,320],[129,514,20,320],[129,514,20,40],[514,20,72,288],[129,20,72,288],[129,514,72,288]]
theorem q18_7_210_ok : q18_7_210.all (classSafe b18)=true := by decide +kernel
def q18_7_220 : List (List Nat) := [[129,514,20,288],[129,514,20,72],[129,514,20,264],[129,514,36,320],[514,36,72,272],[129,36,72,272],[129,514,72,272],[129,514,36,272],[129,514,36,72],[514,36,264,80]]
theorem q18_7_220_ok : q18_7_220.all (classSafe b18)=true := by decide +kernel
def q18_7_230 : List (List Nat) := [[129,36,264,80],[129,514,264,80],[129,514,36,80],[129,514,36,264],[129,514,68,288],[514,68,40,272],[129,68,40,272],[129,514,40,272],[129,514,68,272],[129,514,68,40]]
theorem q18_7_230_ok : q18_7_230.all (classSafe b18)=true := by decide +kernel
def q18_7_240 : List (List Nat) := [[129,514,68,264],[514,260,40,80],[129,260,40,80],[129,514,40,80],[129,514,260,80],[129,514,260,40],[129,514,260,72]]
theorem q18_7_240_ok : q18_7_240.all (classSafe b18)=true := by decide +kernel
def q18_branch7 : List (List Nat) := q18_7_0 ++ q18_7_10 ++ q18_7_20 ++ q18_7_30 ++ q18_7_40 ++ q18_7_50 ++ q18_7_60 ++ q18_7_70 ++ q18_7_80 ++ q18_7_90 ++ q18_7_100 ++ q18_7_110 ++ q18_7_120 ++ q18_7_130 ++ q18_7_140 ++ q18_7_150 ++ q18_7_160 ++ q18_7_170 ++ q18_7_180 ++ q18_7_190 ++ q18_7_200 ++ q18_7_210 ++ q18_7_220 ++ q18_7_230 ++ q18_7_240
theorem q18_branch7_cover : q18_branch7=branchOK b18 true 7 := by decide +kernel
theorem q18_branch7_ok : q18_branch7.all (classSafe b18)=true := by simp only [q18_branch7,List.all_append,Bool.and_self,q18_7_0_ok,q18_7_10_ok,q18_7_20_ok,q18_7_30_ok,q18_7_40_ok,q18_7_50_ok,q18_7_60_ok,q18_7_70_ok,q18_7_80_ok,q18_7_90_ok,q18_7_100_ok,q18_7_110_ok,q18_7_120_ok,q18_7_130_ok,q18_7_140_ok,q18_7_150_ok,q18_7_160_ok,q18_7_170_ok,q18_7_180_ok,q18_7_190_ok,q18_7_200_ok,q18_7_210_ok,q18_7_220_ok,q18_7_230_ok,q18_7_240_ok]
def q18_8_0 : List (List Nat) := [[257,6,160,576],[6,40,80,640],[257,40,80,640],[257,6,80,640],[257,6,40,640],[257,6,40,80],[6,40,144,576],[257,40,144,576],[257,6,144,576],[257,6,40,576]]
theorem q18_8_0_ok : q18_8_0.all (classSafe b18)=true := by decide +kernel
def q18_8_10 : List (List Nat) := [[257,6,40,144],[257,6,40,528],[257,6,72,640],[6,72,144,544],[257,72,144,544],[257,6,144,544],[257,6,72,544],[257,6,72,144],[6,72,528,160],[257,72,528,160]]
theorem q18_8_10_ok : q18_8_10.all (classSafe b18)=true := by decide +kernel
def q18_8_20 : List (List Nat) := [[257,6,528,160],[257,6,72,160],[257,6,72,528],[257,6,136,576],[6,136,80,544],[257,136,80,544],[257,6,80,544],[257,6,136,544],[257,6,136,80],[257,6,136,528]]
theorem q18_8_20_ok : q18_8_20.all (classSafe b18)=true := by decide +kernel
def q18_8_30 : List (List Nat) := [[6,520,80,160],[257,520,80,160],[257,6,80,160],[257,6,520,160],[257,6,520,80],[257,6,520,144],[257,10,20,640],[10,20,160,576],[257,20,160,576],[257,10,160,576]]
theorem q18_8_30_ok : q18_8_30.all (classSafe b18)=true := by decide +kernel
def q18_8_40 : List (List Nat) := [[257,10,20,576],[257,10,20,160],[257,10,20,544],[10,36,80,640],[257,36,80,640],[257,10,80,640],[257,10,36,640],[257,10,36,80],[10,36,144,576],[257,36,144,576]]
theorem q18_8_40_ok : q18_8_40.all (classSafe b18)=true := by decide +kernel
def q18_8_50 : List (List Nat) := [[257,10,144,576],[257,10,36,576],[257,10,36,144],[257,10,36,528],[257,10,68,640],[10,68,144,544],[257,68,144,544],[257,10,144,544],[257,10,68,544],[257,10,68,144]]
theorem q18_8_50_ok : q18_8_50.all (classSafe b18)=true := by decide +kernel
def q18_8_60 : List (List Nat) := [[10,68,528,160],[257,68,528,160],[257,10,528,160],[257,10,68,160],[257,10,68,528],[257,10,132,576],[10,132,80,544],[257,132,80,544],[257,10,80,544],[257,10,132,544]]
theorem q18_8_60_ok : q18_8_60.all (classSafe b18)=true := by decide +kernel
def q18_8_70 : List (List Nat) := [[257,10,132,80],[257,10,132,528],[257,10,80,160],[257,18,160,576],[18,36,72,640],[257,36,72,640],[257,18,72,640],[257,18,36,640],[257,18,36,72],[18,36,136,576]]
theorem q18_8_70_ok : q18_8_70.all (classSafe b18)=true := by decide +kernel
def q18_8_80 : List (List Nat) := [[257,36,136,576],[257,18,136,576],[257,18,36,576],[257,18,36,136],[257,18,36,520],[18,68,40,640],[257,68,40,640],[257,18,40,640],[257,18,68,640],[257,18,68,40]]
theorem q18_8_80_ok : q18_8_80.all (classSafe b18)=true := by decide +kernel
def q18_8_90 : List (List Nat) := [[18,68,136,544],[257,68,136,544],[257,18,136,544],[257,18,68,544],[257,18,68,136],[18,68,520,160],[257,68,520,160],[257,18,520,160],[257,18,68,160],[257,18,68,520]]
theorem q18_8_90_ok : q18_8_90.all (classSafe b18)=true := by decide +kernel
def q18_8_100 : List (List Nat) := [[18,132,40,576],[257,132,40,576],[257,18,40,576],[257,18,132,576],[257,18,132,40],[18,132,72,544],[257,132,72,544],[257,18,72,544],[257,18,132,544],[257,18,132,72]]
theorem q18_8_100_ok : q18_8_100.all (classSafe b18)=true := by decide +kernel
def q18_8_110 : List (List Nat) := [[257,18,132,520],[257,18,72,160],[257,34,80,640],[257,34,144,576],[34,20,72,640],[257,20,72,640],[257,34,72,640],[257,34,20,640],[257,34,20,72],[34,20,136,576]]
theorem q18_8_110_ok : q18_8_110.all (classSafe b18)=true := by decide +kernel
def q18_8_120 : List (List Nat) := [[257,20,136,576],[257,34,136,576],[257,34,20,576],[257,34,20,136],[257,34,20,520],[257,34,68,640],[34,68,136,528],[257,68,136,528],[257,34,136,528],[257,34,68,528]]
theorem q18_8_120_ok : q18_8_120.all (classSafe b18)=true := by decide +kernel
def q18_8_130 : List (List Nat) := [[257,34,68,136],[34,68,520,144],[257,68,520,144],[257,34,520,144],[257,34,68,144],[257,34,68,520],[257,34,132,576],[34,132,72,528],[257,132,72,528],[257,34,72,528]]
theorem q18_8_130_ok : q18_8_130.all (classSafe b18)=true := by decide +kernel
def q18_8_140 : List (List Nat) := [[257,34,132,528],[257,34,132,72],[34,132,520,80],[257,132,520,80],[257,34,520,80],[257,34,132,80],[257,34,132,520],[257,34,72,144],[257,34,136,80],[257,66,144,544]]
theorem q18_8_140_ok : q18_8_140.all (classSafe b18)=true := by decide +kernel
def q18_8_150 : List (List Nat) := [[257,66,528,160],[66,20,40,640],[257,20,40,640],[257,66,40,640],[257,66,20,640],[257,66,20,40],[66,20,136,544],[257,20,136,544],[257,66,136,544],[257,66,20,544]]
theorem q18_8_150_ok : q18_8_150.all (classSafe b18)=true := by decide +kernel
def q18_8_160 : List (List Nat) := [[257,66,20,136],[66,20,520,160],[257,20,520,160],[257,66,520,160],[257,66,20,160],[257,66,20,520],[257,66,36,640],[66,36,136,528],[257,36,136,528],[257,66,136,528]]
theorem q18_8_160_ok : q18_8_160.all (classSafe b18)=true := by decide +kernel
def q18_8_170 : List (List Nat) := [[257,66,36,528],[257,66,36,136],[66,36,520,144],[257,36,520,144],[257,66,520,144],[257,66,36,144],[257,66,36,520],[257,66,132,544],[66,132,40,528],[257,132,40,528]]
theorem q18_8_170_ok : q18_8_170.all (classSafe b18)=true := by decide +kernel
def q18_8_180 : List (List Nat) := [[257,66,40,528],[257,66,132,528],[257,66,132,40],[257,66,132,520],[257,66,40,144],[257,130,80,544],[130,20,40,576],[257,20,40,576],[257,130,40,576],[257,130,20,576]]
theorem q18_8_180_ok : q18_8_180.all (classSafe b18)=true := by decide +kernel
def q18_8_190 : List (List Nat) := [[257,130,20,40],[130,20,72,544],[257,20,72,544],[257,130,72,544],[257,130,20,544],[257,130,20,72],[257,130,20,520],[257,130,36,576],[130,36,72,528],[257,36,72,528]]
theorem q18_8_190_ok : q18_8_190.all (classSafe b18)=true := by decide +kernel
def q18_8_200 : List (List Nat) := [[257,130,72,528],[257,130,36,528],[257,130,36,72],[130,36,520,80],[257,36,520,80],[257,130,520,80],[257,130,36,80],[257,130,36,520],[257,130,68,544],[130,68,40,528]]
theorem q18_8_200_ok : q18_8_200.all (classSafe b18)=true := by decide +kernel
def q18_8_210 : List (List Nat) := [[257,68,40,528],[257,130,40,528],[257,130,68,528],[257,130,68,40],[257,130,68,520],[257,130,40,80],[257,514,80,160],[257,514,20,40],[514,20,72,160],[257,20,72,160]]
theorem q18_8_210_ok : q18_8_210.all (classSafe b18)=true := by decide +kernel
def q18_8_220 : List (List Nat) := [[257,514,72,160],[257,514,20,160],[257,514,20,72],[257,514,20,136],[514,36,72,144],[257,36,72,144],[257,514,72,144],[257,514,36,144],[257,514,36,72],[514,36,136,80]]
theorem q18_8_220_ok : q18_8_220.all (classSafe b18)=true := by decide +kernel
def q18_8_230 : List (List Nat) := [[257,36,136,80],[257,514,136,80],[257,514,36,80],[257,514,36,136],[257,514,68,160],[514,68,40,144],[257,68,40,144],[257,514,40,144],[257,514,68,144],[257,514,68,40]]
theorem q18_8_230_ok : q18_8_230.all (classSafe b18)=true := by decide +kernel
def q18_8_240 : List (List Nat) := [[257,514,68,136],[514,132,40,80],[257,132,40,80],[257,514,40,80],[257,514,132,80],[257,514,132,40],[257,514,132,72]]
theorem q18_8_240_ok : q18_8_240.all (classSafe b18)=true := by decide +kernel
def q18_branch8 : List (List Nat) := q18_8_0 ++ q18_8_10 ++ q18_8_20 ++ q18_8_30 ++ q18_8_40 ++ q18_8_50 ++ q18_8_60 ++ q18_8_70 ++ q18_8_80 ++ q18_8_90 ++ q18_8_100 ++ q18_8_110 ++ q18_8_120 ++ q18_8_130 ++ q18_8_140 ++ q18_8_150 ++ q18_8_160 ++ q18_8_170 ++ q18_8_180 ++ q18_8_190 ++ q18_8_200 ++ q18_8_210 ++ q18_8_220 ++ q18_8_230 ++ q18_8_240
theorem q18_branch8_cover : q18_branch8=branchOK b18 true 8 := by decide +kernel
theorem q18_branch8_ok : q18_branch8.all (classSafe b18)=true := by simp only [q18_branch8,List.all_append,Bool.and_self,q18_8_0_ok,q18_8_10_ok,q18_8_20_ok,q18_8_30_ok,q18_8_40_ok,q18_8_50_ok,q18_8_60_ok,q18_8_70_ok,q18_8_80_ok,q18_8_90_ok,q18_8_100_ok,q18_8_110_ok,q18_8_120_ok,q18_8_130_ok,q18_8_140_ok,q18_8_150_ok,q18_8_160_ok,q18_8_170_ok,q18_8_180_ok,q18_8_190_ok,q18_8_200_ok,q18_8_210_ok,q18_8_220_ok,q18_8_230_ok,q18_8_240_ok]
def q18_9_0 : List (List Nat) := [[513,6,160,320],[513,6,40,80],[6,40,144,320],[513,40,144,320],[513,6,144,320],[513,6,40,320],[513,6,40,144],[513,6,40,272],[6,72,144,288],[513,72,144,288]]
theorem q18_9_0_ok : q18_9_0.all (classSafe b18)=true := by decide +kernel
def q18_9_10 : List (List Nat) := [[513,6,144,288],[513,6,72,288],[513,6,72,144],[6,72,272,160],[513,72,272,160],[513,6,272,160],[513,6,72,160],[513,6,72,272],[513,6,136,320],[6,136,80,288]]
theorem q18_9_10_ok : q18_9_10.all (classSafe b18)=true := by decide +kernel
def q18_9_20 : List (List Nat) := [[513,136,80,288],[513,6,80,288],[513,6,136,288],[513,6,136,80],[513,6,136,272],[6,264,80,160],[513,264,80,160],[513,6,80,160],[513,6,264,160],[513,6,264,80]]
theorem q18_9_20_ok : q18_9_20.all (classSafe b18)=true := by decide +kernel
def q18_9_30 : List (List Nat) := [[513,6,264,144],[10,20,160,320],[513,20,160,320],[513,10,160,320],[513,10,20,320],[513,10,20,160],[513,10,20,288],[513,10,36,80],[10,36,144,320],[513,36,144,320]]
theorem q18_9_30_ok : q18_9_30.all (classSafe b18)=true := by decide +kernel
def q18_9_40 : List (List Nat) := [[513,10,144,320],[513,10,36,320],[513,10,36,144],[513,10,36,272],[10,68,144,288],[513,68,144,288],[513,10,144,288],[513,10,68,288],[513,10,68,144],[10,68,272,160]]
theorem q18_9_40_ok : q18_9_40.all (classSafe b18)=true := by decide +kernel
def q18_9_50 : List (List Nat) := [[513,68,272,160],[513,10,272,160],[513,10,68,160],[513,10,68,272],[513,10,132,320],[10,132,80,288],[513,132,80,288],[513,10,80,288],[513,10,132,288],[513,10,132,80]]
theorem q18_9_50_ok : q18_9_50.all (classSafe b18)=true := by decide +kernel
def q18_9_60 : List (List Nat) := [[513,10,132,272],[10,260,80,160],[513,260,80,160],[513,10,80,160],[513,10,260,160],[513,10,260,80],[513,10,260,144],[513,18,160,320],[513,18,36,72],[18,36,136,320]]
theorem q18_9_60_ok : q18_9_60.all (classSafe b18)=true := by decide +kernel
def q18_9_70 : List (List Nat) := [[513,36,136,320],[513,18,136,320],[513,18,36,320],[513,18,36,136],[513,18,36,264],[513,18,68,40],[18,68,136,288],[513,68,136,288],[513,18,136,288],[513,18,68,288]]
theorem q18_9_70_ok : q18_9_70.all (classSafe b18)=true := by decide +kernel
def q18_9_80 : List (List Nat) := [[513,18,68,136],[18,68,264,160],[513,68,264,160],[513,18,264,160],[513,18,68,160],[513,18,68,264],[18,132,40,320],[513,132,40,320],[513,18,40,320],[513,18,132,320]]
theorem q18_9_80_ok : q18_9_80.all (classSafe b18)=true := by decide +kernel
def q18_9_90 : List (List Nat) := [[513,18,132,40],[18,132,72,288],[513,132,72,288],[513,18,72,288],[513,18,132,288],[513,18,132,72],[513,18,132,264],[513,18,260,40],[18,260,72,160],[513,260,72,160]]
theorem q18_9_90_ok : q18_9_90.all (classSafe b18)=true := by decide +kernel
def q18_9_100 : List (List Nat) := [[513,18,72,160],[513,18,260,160],[513,18,260,72],[513,18,260,136],[513,34,144,320],[513,34,20,72],[34,20,136,320],[513,20,136,320],[513,34,136,320],[513,34,20,320]]
theorem q18_9_100_ok : q18_9_100.all (classSafe b18)=true := by decide +kernel
def q18_9_110 : List (List Nat) := [[513,34,20,136],[513,34,20,264],[34,68,136,272],[513,68,136,272],[513,34,136,272],[513,34,68,272],[513,34,68,136],[34,68,264,144],[513,68,264,144],[513,34,264,144]]
theorem q18_9_110_ok : q18_9_110.all (classSafe b18)=true := by decide +kernel
def q18_9_120 : List (List Nat) := [[513,34,68,144],[513,34,68,264],[513,34,132,320],[34,132,72,272],[513,132,72,272],[513,34,72,272],[513,34,132,272],[513,34,132,72],[34,132,264,80],[513,132,264,80]]
theorem q18_9_120_ok : q18_9_120.all (classSafe b18)=true := by decide +kernel
def q18_9_130 : List (List Nat) := [[513,34,264,80],[513,34,132,80],[513,34,132,264],[34,260,72,144],[513,260,72,144],[513,34,72,144],[513,34,260,144],[513,34,260,72],[34,260,136,80],[513,260,136,80]]
theorem q18_9_130_ok : q18_9_130.all (classSafe b18)=true := by decide +kernel
def q18_9_140 : List (List Nat) := [[513,34,136,80],[513,34,260,80],[513,34,260,136],[513,66,144,288],[513,66,272,160],[513,66,20,40],[66,20,136,288],[513,20,136,288],[513,66,136,288],[513,66,20,288]]
theorem q18_9_140_ok : q18_9_140.all (classSafe b18)=true := by decide +kernel
def q18_9_150 : List (List Nat) := [[513,66,20,136],[66,20,264,160],[513,20,264,160],[513,66,264,160],[513,66,20,160],[513,66,20,264],[66,36,136,272],[513,36,136,272],[513,66,136,272],[513,66,36,272]]
theorem q18_9_150_ok : q18_9_150.all (classSafe b18)=true := by decide +kernel
def q18_9_160 : List (List Nat) := [[513,66,36,136],[66,36,264,144],[513,36,264,144],[513,66,264,144],[513,66,36,144],[513,66,36,264],[513,66,132,288],[66,132,40,272],[513,132,40,272],[513,66,40,272]]
theorem q18_9_160_ok : q18_9_160.all (classSafe b18)=true := by decide +kernel
def q18_9_170 : List (List Nat) := [[513,66,132,272],[513,66,132,40],[513,66,132,264],[513,66,260,160],[66,260,40,144],[513,260,40,144],[513,66,40,144],[513,66,260,144],[513,66,260,40],[513,66,260,136]]
theorem q18_9_170_ok : q18_9_170.all (classSafe b18)=true := by decide +kernel
def q18_9_180 : List (List Nat) := [[513,130,80,288],[130,20,40,320],[513,20,40,320],[513,130,40,320],[513,130,20,320],[513,130,20,40],[130,20,72,288],[513,20,72,288],[513,130,72,288],[513,130,20,288]]
theorem q18_9_180_ok : q18_9_180.all (classSafe b18)=true := by decide +kernel
def q18_9_190 : List (List Nat) := [[513,130,20,72],[513,130,20,264],[513,130,36,320],[130,36,72,272],[513,36,72,272],[513,130,72,272],[513,130,36,272],[513,130,36,72],[130,36,264,80],[513,36,264,80]]
theorem q18_9_190_ok : q18_9_190.all (classSafe b18)=true := by decide +kernel
def q18_9_200 : List (List Nat) := [[513,130,264,80],[513,130,36,80],[513,130,36,264],[513,130,68,288],[130,68,40,272],[513,68,40,272],[513,130,40,272],[513,130,68,272],[513,130,68,40],[513,130,68,264]]
theorem q18_9_200_ok : q18_9_200.all (classSafe b18)=true := by decide +kernel
def q18_9_210 : List (List Nat) := [[130,260,40,80],[513,260,40,80],[513,130,40,80],[513,130,260,80],[513,130,260,40],[513,130,260,72],[513,258,80,160],[513,258,20,40],[258,20,72,160],[513,20,72,160]]
theorem q18_9_210_ok : q18_9_210.all (classSafe b18)=true := by decide +kernel
def q18_9_220 : List (List Nat) := [[513,258,72,160],[513,258,20,160],[513,258,20,72],[513,258,20,136],[258,36,72,144],[513,36,72,144],[513,258,72,144],[513,258,36,144],[513,258,36,72],[258,36,136,80]]
theorem q18_9_220_ok : q18_9_220.all (classSafe b18)=true := by decide +kernel
def q18_9_230 : List (List Nat) := [[513,36,136,80],[513,258,136,80],[513,258,36,80],[513,258,36,136],[513,258,68,160],[258,68,40,144],[513,68,40,144],[513,258,40,144],[513,258,68,144],[513,258,68,40]]
theorem q18_9_230_ok : q18_9_230.all (classSafe b18)=true := by decide +kernel
def q18_9_240 : List (List Nat) := [[513,258,68,136],[258,132,40,80],[513,132,40,80],[513,258,40,80],[513,258,132,80],[513,258,132,40],[513,258,132,72]]
theorem q18_9_240_ok : q18_9_240.all (classSafe b18)=true := by decide +kernel
def q18_branch9 : List (List Nat) := q18_9_0 ++ q18_9_10 ++ q18_9_20 ++ q18_9_30 ++ q18_9_40 ++ q18_9_50 ++ q18_9_60 ++ q18_9_70 ++ q18_9_80 ++ q18_9_90 ++ q18_9_100 ++ q18_9_110 ++ q18_9_120 ++ q18_9_130 ++ q18_9_140 ++ q18_9_150 ++ q18_9_160 ++ q18_9_170 ++ q18_9_180 ++ q18_9_190 ++ q18_9_200 ++ q18_9_210 ++ q18_9_220 ++ q18_9_230 ++ q18_9_240
theorem q18_branch9_cover : q18_branch9=branchOK b18 true 9 := by decide +kernel
theorem q18_branch9_ok : q18_branch9.all (classSafe b18)=true := by simp only [q18_branch9,List.all_append,Bool.and_self,q18_9_0_ok,q18_9_10_ok,q18_9_20_ok,q18_9_30_ok,q18_9_40_ok,q18_9_50_ok,q18_9_60_ok,q18_9_70_ok,q18_9_80_ok,q18_9_90_ok,q18_9_100_ok,q18_9_110_ok,q18_9_120_ok,q18_9_130_ok,q18_9_140_ok,q18_9_150_ok,q18_9_160_ok,q18_9_170_ok,q18_9_180_ok,q18_9_190_ok,q18_9_200_ok,q18_9_210_ok,q18_9_220_ok,q18_9_230_ok,q18_9_240_ok]
theorem numeric_5444_b18_cert {C : List Nat} (hC : C∈nearEligible b18) :
    classSafe b18 C=true := by
  obtain ⟨j,hj,h⟩ := branchCovers (near:=true) (B:=b18) (C:=C) hC
  have hjs : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
    simp at hj
    omega
  rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [←q18_branch1_cover] at h
    exact List.all_eq_true.mp q18_branch1_ok _ h
  · rw [←q18_branch2_cover] at h
    exact List.all_eq_true.mp q18_branch2_ok _ h
  · rw [←q18_branch3_cover] at h
    exact List.all_eq_true.mp q18_branch3_ok _ h
  · rw [←q18_branch4_cover] at h
    exact List.all_eq_true.mp q18_branch4_ok _ h
  · rw [←q18_branch5_cover] at h
    exact List.all_eq_true.mp q18_branch5_ok _ h
  · rw [←q18_branch6_cover] at h
    exact List.all_eq_true.mp q18_branch6_ok _ h
  · rw [←q18_branch7_cover] at h
    exact List.all_eq_true.mp q18_branch7_ok _ h
  · rw [←q18_branch8_cover] at h
    exact List.all_eq_true.mp q18_branch8_ok _ h
  · rw [←q18_branch9_cover] at h
    exact List.all_eq_true.mp q18_branch9_ok _ h
#print axioms numeric_5444_b18_cert
end B51Zero

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49

def FourPhysicalRainbow (A B C D : Matching (List Nat)) : Prop :=
  ∃ p∈A.blocks,∃ q∈B.blocks,∃ r∈C.blocks,∃ s∈D.blocks,
    Disjoint p q ∧ Disjoint p r ∧ Disjoint p s ∧ Disjoint q r ∧ Disjoint q s ∧ Disjoint r s

private theorem outer_support_subset {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hs : K.edges⊆H.edges) {e : List Nat} (he : e∈outsideLines H K) :
    (outerMatching hH hK hs e he).support⊆K.edges := by
  intro f hf
  obtain ⟨p,hp,hfp⟩ := List.mem_flatMap.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact (star_iff.mp hfp).1

theorem no_outer_rainbow_in_anchor {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup) :
    let hK := clear_valid hH Q
    let hSub := (clear_edges_sublist H Q).subset
    ¬FourPhysicalRainbow (outerMatching hH hK hSub e (star_anchor_outer ha he))
      (outerMatching hH hK hSub f (star_anchor_outer ha hf))
      (outerMatching hH hK hSub g (star_anchor_outer ha hg))
      (outerMatching hH hK hSub d (star_anchor_outer ha hd)) := by
  intro hK hSub hh
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ := hh
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact original_26_rainbow_four_forbidden hH ht hm hQ hQ4 ha he hf hg hd hN
    hx hy hz hw hpq hpr hps hqr hqs hrs

theorem lift_free_5444_cover_from_rows (hRows : ∀ R∈B51Zero.canonical5444,B51Zero.Pinned5444Rows R)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := outerMatching hH hK hSub e (star_anchor_outer ha he)
  let B := outerMatching hH hK hSub f (star_anchor_outer ha hf)
  let C := outerMatching hH hK hSub g (star_anchor_outer ha hg)
  let D := outerMatching hH hK hSub d (star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  have hCov := lift_free_outer_supports_cover hH ht hm hQ hQ4 h2 ha hf hg hd hfg hfd hgd hFree
  have hR : FourPhysicalRainbow A B C D := B51Zero.physical_5444_with_rows hRows hK.2.1 hmK A B C D
    (outer_support_subset hH hK hSub _) (outer_support_subset hH hK hSub _)
    (outer_support_subset hH hK hSub _) (outer_support_subset hH hK hSub _)
    ((outer_matching_length hH hK hSub _).trans h5e) ((outer_matching_length hH hK hSub _).trans h4f)
    ((outer_matching_length hH hK hSub _).trans h4g) (Nat.le_of_eq ((outer_matching_length hH hK hSub _).trans h4d).symm)
    (outer_matching_separated hH ha he hf hef) (outer_matching_separated hH ha he hg heg)
    (outer_matching_separated hH ha he hd hed) (outer_matching_separated hH ha hf hg hfg)
    (outer_matching_separated hH ha hf hd hfd) (outer_matching_separated hH ha hg hd hgd)
    hCov
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hR
#print axioms lift_free_5444_cover_from_rows
theorem lift_free_5444_cover_for_repr {R : List Nat} (hRows : B51Zero.Pinned5444Rows R)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (hAlign :
      let K := clear H Q
      let hK := clear_valid hH Q
      let hSub := (clear_edges_sublist H Q).subset
      ∃ V : List (List Nat), V.Perm K.edges ∧
        B51Zero.represents V (outerMatching hH hK hSub e (star_anchor_outer ha he)) B51Zero.a ∧
        B51Zero.represents V (outerMatching hH hK hSub f (star_anchor_outer ha hf)) R) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := outerMatching hH hK hSub e (star_anchor_outer ha he)
  let B := outerMatching hH hK hSub f (star_anchor_outer ha hf)
  let C := outerMatching hH hK hSub g (star_anchor_outer ha hg)
  let D := outerMatching hH hK hSub d (star_anchor_outer ha hd)
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  have hCov := lift_free_outer_supports_cover hH ht hm hQ hQ4 h2 ha hf hg hd hfg hfd hgd hFree
  obtain ⟨V,hV,hA,hB⟩ := hAlign
  have hVN := hV.nodup_iff.mpr hK.2.1
  have hVL : V.length=10 := hV.length_eq.trans hmK
  have onV {w : List Nat} (hw : w∈V) : w∈B.support ∨ w∈C.support ∨ w∈D.support :=
    hCov w (hV.subset hw)
  have hR : FourPhysicalRainbow A B C D := B51Zero.physical_5444_from_normalized hRows hVN hVL A B C D
    (fun _ h=>hV.symm.subset (outer_support_subset hH hK hSub _ h))
    (fun _ h=>hV.symm.subset (outer_support_subset hH hK hSub _ h))
    (fun _ h=>hV.symm.subset (outer_support_subset hH hK hSub _ h))
    (fun _ h=>hV.symm.subset (outer_support_subset hH hK hSub _ h))
    hA hB ((outer_matching_length hH hK hSub _).trans h4g)
    (Nat.le_of_eq ((outer_matching_length hH hK hSub _).trans h4d).symm)
    (outer_matching_separated hH ha he hg (fun eq=>(List.nodup_cons.mp hN).1 (by simp [eq])))
    (outer_matching_separated hH ha he hd (fun eq=>(List.nodup_cons.mp hN).1 (by simp [eq])))
    (outer_matching_separated hH ha hf hg hfg) (outer_matching_separated hH ha hf hd hfd)
    (outer_matching_separated hH ha hg hd hgd) (fun _ hx=>onV hx)
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hR
#print axioms lift_free_5444_cover_for_repr
theorem lift_free_5444_b18_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (hAlign :
      let K := clear H Q
      let hK := clear_valid hH Q
      let hSub := (clear_edges_sublist H Q).subset
      ∃ V : List (List Nat), V.Perm K.edges ∧
        B51Zero.represents V (outerMatching hH hK hSub e (star_anchor_outer ha he)) B51Zero.a ∧
        B51Zero.represents V (outerMatching hH hK hSub f (star_anchor_outer ha hf)) B51Zero.b18) : False := by
  exact lift_free_5444_cover_for_repr (fun _ h=>B51Zero.numeric_5444_b18_cert h)
    hH ht hm hQ hQ4 h2 ha he hf hg hd hN h4g h4d hFree hAlign
#print axioms lift_free_5444_b18_checked
end ShanRankNineArithmetic.B51Geometry
namespace ShanRankNineArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def weakResidual : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | 1, m, d, n => cheap 1 m d n && flagOK 1 m
  | t+2, m, d, n =>
    (cheap (t+2) m d n && flagOK (t+2) m) &&
      (List.range d).any (fun e => weakResidual (t+1) (m-d) (e+1) (n-1))

theorem weak_of_residual : ∀ t m d n, residual t m d n = true → weakResidual t m d n = true
  | 0, _, _, _, _ => rfl
  | 1, m, d, n, h => by
    change (cheap 1 m d n && flagOK 1 m && _) = true at h
    exact (Bool.and_eq_true_iff.mp h).1
  | t+2, m, d, n, h => by
    rw [residual, Bool.and_eq_true] at h
    rw [weakResidual, Bool.and_eq_true]
    refine ⟨(Bool.and_eq_true_iff.mp h.1).1, ?_⟩
    obtain ⟨e, he, hres⟩ := List.any_eq_true.mp h.2
    exact List.any_eq_true.mpr ⟨e, he, weak_of_residual (t+1) _ _ _ hres⟩

def weakSlice (t d : Nat) : Bool :=
  (List.range 27).all (fun m => !weakResidual t m d (cap t m d))
theorem slice_of_weak {t d : Nat} (h : weakSlice t d = true) : sliceCheck t d = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have hw := List.all_eq_true.mp h m hm
  change (!weakResidual t m d (cap t m d)) = true at hw
  change (!residual t m d (cap t m d)) = true
  cases hr : residual t m d (cap t m d) with
  | false => rfl
  | true => simp [weak_of_residual _ _ _ _ hr] at hw
/-- Finite certificate for the weak (histogram-free) rejection screen. -/
theorem weak_grid_ok :
    (List.range 8).all (fun i => (List.range 7).all (fun j => weakSlice (i+2) (j+2))) = true := by
  decide +kernel

theorem weakened_four_cell_certificate : FourCellCertificate := by
  apply cellCertificate_of_checks
  intro i j hi hj
  apply slice_of_weak
  have h := List.all_eq_true.mp weak_grid_ok i (List.mem_range.mpr hi)
  exact List.all_eq_true.mp h j (List.mem_range.mpr hj)

/-- No arithmetic or m=25 or maximum-degree-five input remains. -/
theorem rank_nine_coefficient_of_last_active_cell
    (last : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
      H.m=26 → H.maxDegree=4 → H.n=63 → False)
    (H : Hypergraph) (t : Nat) (hH : H.Valid) (ht : H.Tau t) :
    10*t≤H.n+H.m :=
  coefficient_from_four_cells_no_LoFaro_premise weakened_four_cell_certificate
    ⟨fun _ hv ha h9 hm hd hn => B50Common.b50_both_m25_cells_checked hv ha h9 hm hd (Or.inl hn),
     fun _ hv ha h9 hm hd hn => B50Common.b50_both_m25_cells_checked hv ha h9 hm hd (Or.inr hn),
     last,
     b49_cell_of_finite OML.ShanR9A0.finite_thirteen_matcher⟩ H t hH ht

#print axioms weak_grid_ok
#print axioms weakened_four_cell_certificate
#print axioms rank_nine_coefficient_of_last_active_cell
end ShanRankNineArithmetic

namespace ShanRankNineArithmetic

theorem rank_nine_coefficient_of_no_four_and_dense14
    (matcher : B51Geometry.Dense14Matcher)
    (noFour : ∀ (H : Hypergraph), H.Valid → H.Active → H.Tau 9 →
       H.m=26 → H.maxDegree=4 → H.n=63 → B50Common.NoFourQuadPacking H)
    (H : Hypergraph) (t : Nat) (hv : H.Valid) (ht : H.Tau t) :
    10*t≤H.n+H.m :=
  rank_nine_coefficient_of_last_active_cell
    (fun K hV hA hTau hm hd hn =>
      B51Geometry.eliminate_26_4_63_from_no_four_and_dense14 matcher
        hV hA hTau hm hd hn (noFour K hV hA hTau hm hd hn))
    H t hv ht

#print axioms rank_nine_coefficient_of_no_four_and_dense14
end ShanRankNineArithmetic
