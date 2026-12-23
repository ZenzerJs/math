import Std
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace OML.Loose5443
abbrev Mask := Nat
def loose : List Nat := [7,25,42]
def admissible (s f g : Nat) : Bool := (List.range 6).all fun i =>
  decide (([s,f,g] : List Nat).countP (fun m => m.testBit i) ≤ loose.countP (fun m => m.testBit i))
def countCodes (k : Nat) : List Nat := (List.range 64).filter fun m => (List.range 6).countP m.testBit == k
def c4 : List Nat := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60]
def c2 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
theorem count4 : c4 = countCodes 4 := by decide +kernel
theorem count2 : c2 = countCodes 2 := by decide +kernel
def relabelings : List (List Nat) := [[0,1,2,3,4,5],[0,3,4,1,2,5],[1,0,2,3,5,4],[1,3,5,0,2,4],[3,0,4,1,5,2],[3,1,5,0,4,2]]
def move (p : List Nat) (m : Nat) : Nat := (List.range 6).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< (p[i]?.getD 0)) else acc) 0
def reps : List (List Nat) := [[15,3,24],[15,3,48],[15,9,18],[15,9,34],[15,9,48],[15,17,34],[15,17,40],[15,18,33],[15,18,40],[23,3,40],[23,9,10],[23,9,34],[23,9,40],[23,10,33],[23,10,40],[30,3,9],[30,3,33],[30,3,40],[30,10,33],[53,3,10],[53,10,10]]
def images (s f g : Nat) (p : List Nat) : List Nat :=
  [move p s, min (move p f) (move p g), max (move p f) (move p g)]
def renamesOK (p : List Nat) : Bool :=
  decide (p.Perm (List.range 6)) && decide ((loose.map (move p)).Perm loose)
theorem relabelings_valid : relabelings.all renamesOK = true := by decide +kernel
def row (s : Nat) := c2.all fun f => c2.all fun g =>
  !admissible s f g || relabelings.any (fun p => reps.contains (images s f g p))
theorem row15 : row 15 = true := by decide +kernel
theorem row23 : row 23 = true := by decide +kernel
theorem row27 : row 27 = true := by decide +kernel
theorem row29 : row 29 = true := by decide +kernel
theorem row30 : row 30 = true := by decide +kernel
theorem row39 : row 39 = true := by decide +kernel
theorem row43 : row 43 = true := by decide +kernel
theorem row45 : row 45 = true := by decide +kernel
theorem row46 : row 46 = true := by decide +kernel
theorem row51 : row 51 = true := by decide +kernel
theorem row53 : row 53 = true := by decide +kernel
theorem row54 : row 54 = true := by decide +kernel
theorem row57 : row 57 = true := by decide +kernel
theorem row58 : row 58 = true := by decide +kernel
theorem row60 : row 60 = true := by decide +kernel
theorem rows : c4.all row = true := by
  simp only [c4,List.all_cons,List.all_nil,row15,row23,row27,row29,row30,row39,row43,row45,row46,row51,row53,row54,row57,row58,row60,Bool.and_self]
theorem representative_count : reps.length=21 ∧ reps.Nodup := by decide +kernel
theorem exhaustive {s f g : Nat} (hs : s ∈ countCodes 4) (hf : f ∈ countCodes 2) (hg : g ∈ countCodes 2)
    (hc : admissible s f g = true) :
    ∃ p : List Nat, p.Perm (List.range 6) ∧ (loose.map (move p)).Perm loose ∧ images s f g p ∈ reps := by
  rw [←count4] at hs
  rw [←count2] at hf hg
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rows s hs) f hf) g hg
  simp only [hc,Bool.not_true,Bool.false_or] at h
  obtain ⟨p,hp,hrep⟩ := List.any_eq_true.mp h
  have hv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp relabelings_valid p hp)
  exact ⟨p,of_decide_eq_true hv.1,of_decide_eq_true hv.2,List.contains_iff_mem.mp hrep⟩
def totalAdmitted (s : Nat) : Nat := (c2.map (fun f => c2.countP (admissible s f))).sum
private theorem countAt15 : totalAdmitted 15 = 30 := by decide +kernel
private theorem countAt23 : totalAdmitted 23 = 12 := by decide +kernel
private theorem countAt27 : totalAdmitted 27 = 30 := by decide +kernel
private theorem countAt29 : totalAdmitted 29 = 12 := by decide +kernel
private theorem countAt30 : totalAdmitted 30 = 12 := by decide +kernel
private theorem countAt39 : totalAdmitted 39 = 12 := by decide +kernel
private theorem countAt43 : totalAdmitted 43 = 30 := by decide +kernel
private theorem countAt45 : totalAdmitted 45 = 12 := by decide +kernel
private theorem countAt46 : totalAdmitted 46 = 12 := by decide +kernel
private theorem countAt51 : totalAdmitted 51 = 12 := by decide +kernel
private theorem countAt53 : totalAdmitted 53 = 5 := by decide +kernel
private theorem countAt54 : totalAdmitted 54 = 5 := by decide +kernel
private theorem countAt57 : totalAdmitted 57 = 12 := by decide +kernel
private theorem countAt58 : totalAdmitted 58 = 12 := by decide +kernel
private theorem countAt60 : totalAdmitted 60 = 5 := by decide +kernel
theorem exact_labelled_count : (c4.map totalAdmitted).sum = 213 := by
  simp only [c4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,countAt15,countAt23,countAt27,countAt29,countAt30,countAt39,countAt43,countAt45,countAt46,countAt51,countAt53,countAt54,countAt57,countAt58,countAt60] 
  decide +kernel
def repGood : List Nat → Bool
  | [s,f,g] => c4.contains s && c2.contains f && c2.contains g && decide (f≤g) && admissible s f g &&
      relabelings.all (fun p => !(reps.contains (images s f g p)) || (images s f g p == [s,f,g]))
  | _ => false
theorem rep_validation : reps.all repGood=true := by decide +kernel
#print axioms exact_labelled_count
#print axioms rep_validation
#print axioms exhaustive
def admitted10 (s f g : Nat) : Bool := (List.range 10).all fun i =>
  decide (([s,f,g] : List Nat).countP (fun m => m.testBit i) ≤ loose.countP (fun m => m.testBit i))

private theorem shrink_physical_code {s f g m k : Nat} (hm : m∈[s,f,g]) (hb : m<1024)
    (hk : (List.range 10).countP m.testBit=k) (hc : admitted10 s f g=true) :
    m∈countCodes k := by
  have hLate : ∀ i, 6≤i → i<10 → m.testBit i=false := by
    intro i hi hj
    cases hv : m.testBit i with
    | false => rfl
    | true =>
      have hcap := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr hj))
      have hz := (by decide +kernel : ∀ i∈List.range 10,6≤i→loose.countP (fun v=>v.testBit i)=0)
        i (List.mem_range.mpr hj) hi
      have hp : 0<([s,f,g] : List Nat).countP (fun v=>v.testBit i) := List.countP_pos_iff.mpr ⟨m,hm,hv⟩
      omega
  have hsmall : m<64 := by
    by_cases hz : m=0
    · omega
    have hbit := Nat.testBit_log2 hz
    have h10 : m.log2<10 := (Nat.log2_lt hz).mpr hb
    have h6 : m.log2<6 := by
      apply Classical.byContradiction
      intro hn
      have := hLate m.log2 (Nat.le_of_not_gt hn) h10
      simp_all
    exact (Nat.log2_lt hz).mp h6
  have heq : List.range 10= List.range 6 ++ [6,7,8,9] := by decide +kernel
  rw [heq,List.countP_append] at hk
  have hTail : ([6,7,8,9] : List Nat).countP m.testBit=0 := by
    simp [hLate 6 (by decide) (by decide),hLate 7 (by decide) (by decide),
      hLate 8 (by decide) (by decide),hLate 9 (by decide) (by decide)]
  rw [hTail,Nat.add_zero] at hk
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hsmall,beq_iff_eq.mpr hk⟩

theorem ten_label_transport {s f g : Nat} (hs : s<1024) (hf : f<1024) (hg : g<1024)
    (hs4 : (List.range 10).countP s.testBit = 4)
    (hf2 : (List.range 10).countP f.testBit = 2)
    (hg2 : (List.range 10).countP g.testBit = 2)
    (hc : admitted10 s f g = true) :
    ∃ p : List Nat, p.Perm (List.range 6) ∧ (loose.map (move p)).Perm loose ∧ images s f g p ∈ reps := by
  apply exhaustive (shrink_physical_code (by simp : s∈[s,f,g]) hs hs4 hc)
    (shrink_physical_code (by simp : f∈[s,f,g]) hf hf2 hc)
    (shrink_physical_code (by simp : g∈[s,f,g]) hg hg2 hc)
  apply List.all_eq_true.mpr
  intro i hi
  exact List.all_eq_true.mp hc i (List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) (by decide : 6<10)))
#print axioms ten_label_transport
end OML.Loose5443
