import Std
namespace Tree13.Infinite
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
abbrev Point := Fin 13
abbrev Kind := Sum (Fin 13) Bool
abbrev Vertex (h : Nat) := Sum (Fin 13 × Fin h) Bool
def lines : Array (List Nat) := #[[1,4,6,10],[0,4,5,9],[3,4,8,12],[2,4,7,11],
  [0,1,2,3],[1,9,11,12],[0,8,10,11],[3,7,9,10],[2,6,8,9],
  [1,5,7,8],[0,6,7,12],[3,5,6,11],[2,5,10,12]]
def signature (t : Kind) : List Nat :=
  match t with
  | .inl l => lines[l.val]!
  | .inr false => [0,1,3,4,5,6]
  | .inr true => [2,7,8,9,10,11]
def main (c : Point) (t : Kind) : Bool := decide (c.val ∈ signature t)
def extra (c : Point) (t : Kind) : Bool :=
  c.val == 12 && match t with | .inl _ => false | .inr _ => true
def shared (c : Point) (v w : Kind) : Bool :=
  main c v && main c w || extra c v && extra c w
theorem signatures_meet :
    (∀ l m : Fin 13, ∃ c : Point, shared c (.inl l) (.inl m) = true) ∧
    (∀ l : Fin 13, ∀ b : Bool, ∃ c : Point, shared c (.inl l) (.inr b) = true) ∧
    (∀ b d : Bool, ∃ c : Point, shared c (.inr b) (.inr d) = true) := by decide
def kind {h : Nat} (v : Vertex h) : Kind :=
  match v with
  | .inl (l,_) => .inl l
  | .inr b => .inr b
theorem pair_shared {h : Nat} (v w : Vertex h) :
    ∃ c : Point, shared c (kind v) (kind w) = true := by
  rcases v with ⟨l,i⟩ | b
  · rcases w with ⟨m,j⟩ | d
    · exact signatures_meet.1 l m
    · exact signatures_meet.2.1 l d
  · rcases w with ⟨m,j⟩ | d
    · obtain ⟨c,hc⟩ := signatures_meet.2.1 m b
      exact ⟨c, by simpa [shared, Bool.and_comm, kind] using hc⟩
    · exact signatures_meet.2.2 b d
def colour {h : Nat} (v w : Vertex h) : Point :=
  ((List.finRange 13).find? (fun c => shared c (kind v) (kind w))).getD 12
def incidentLines (c : Point) :=
  (List.finRange 13).filter (fun l => main c (.inl l))
def specialMain (c : Point) :=
  [false,true].filter (fun b => main c (.inr b))
def specialExtra (c : Point) :=
  [false,true].filter (fun b => extra c (.inr b))
theorem main_four : ∀ c : Point, (incidentLines c).length = 4 := by decide
theorem special_counts : ∀ c : Point,
    (specialMain c).length = if c.val = 12 then 0 else 1 := by decide
theorem special_extra_counts : ∀ c : Point,
    (specialExtra c).length = if c.val = 12 then 2 else 0 := by decide
theorem disjoint : ∀ c : Point, ∀ b : Bool,
    ¬ (main c (.inr b) = true ∧ extra c (.inr b) = true) := by decide
def mainMembers (h : Nat) (c : Point) : List (Vertex h) :=
  ((incidentLines c).flatMap fun l =>
    (List.finRange h).map (fun i => Sum.inl (l,i))) ++
  (specialMain c).map Sum.inr
def extraMembers (h : Nat) (c : Point) : List (Vertex h) :=
  (specialExtra c).map Sum.inr
theorem sum_const {α : Type} (l : List α) (n : Nat) :
    (l.map (fun _ => n)).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega
theorem main_length (h : Nat) (c : Point) :
    (mainMembers h c).length = 4*h + if c.val = 12 then 0 else 1 := by
  simp only [mainMembers, List.length_append, List.length_flatMap, List.length_map, List.length_finRange]
  rw [sum_const, main_four, special_counts]
theorem extra_length (h : Nat) (c : Point) :
    (extraMembers h c).length = if c.val = 12 then 2 else 0 := by
  simp [extraMembers, special_extra_counts]
theorem main_member {h : Nat} (c : Point) (v : Vertex h) :
    v ∈ mainMembers h c ↔ main c (kind v) = true := by
  rcases v with ⟨l,i⟩ | b
  · simp [mainMembers, incidentLines, List.mem_flatMap, List.mem_map, List.mem_filter, kind, List.mem_finRange]
  · simp [mainMembers, specialMain, List.mem_flatMap, List.mem_map, List.mem_filter, kind]
theorem extra_member {h : Nat} (c : Point) (v : Vertex h) :
    v ∈ extraMembers h c ↔ extra c (kind v) = true := by
  rcases v with ⟨l,i⟩ | b
  · simp [extraMembers, List.mem_map, kind, extra]
  · simp [extraMembers, specialExtra, List.mem_map, List.mem_filter, kind]
theorem rank_cap (h : Nat) (hh : 1 ≤ h) (c : Point) :
    ((mainMembers h c).length - 1) + ((extraMembers h c).length - 1) = 4*h := by
  rw [main_length, extra_length]
  split <;> simp_all <;> omega
theorem pair_cover {h : Nat} (v w : Vertex h) :
    ∃ c : Point, (v ∈ mainMembers h c ∧ w ∈ mainMembers h c) ∨
      (v ∈ extraMembers h c ∧ w ∈ extraMembers h c) := by
  obtain ⟨c,hc⟩ := pair_shared v w
  refine ⟨c, ?_⟩
  simpa [shared, main_member, extra_member] using hc
theorem layer_disjoint {h : Nat} (c : Point) (v : Vertex h) :
    ¬ (v ∈ mainMembers h c ∧ v ∈ extraMembers h c) := by
  rw [main_member, extra_member]
  rcases v with ⟨l,i⟩ | b
  · simp [kind, extra]
  · exact disjoint c b
def allVertices (h : Nat) : List (Vertex h) :=
  ((List.finRange 13).flatMap (fun l =>
    (List.finRange h).map (fun i => Sum.inl (l,i)))) ++ [.inr false,.inr true]
theorem allVertices_length (h : Nat) : (allVertices h).length = 13*h+2 := by
  simp only [allVertices, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, sum_const, List.length_cons, List.length_nil]
theorem allVertices_mem (h : Nat) (v : Vertex h) : v ∈ allVertices h := by
  rcases v with ⟨l,i⟩ | b
  · simp [allVertices, List.mem_flatMap, List.mem_map, List.mem_finRange]
  · cases b <;> simp [allVertices, List.mem_flatMap, List.mem_map]
#print axioms pair_cover
#print axioms rank_cap
#print axioms layer_disjoint
#print axioms allVertices_length
end Tree13.Infinite
