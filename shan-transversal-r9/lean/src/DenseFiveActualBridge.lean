import DenseFiveParts
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
def TurboFiveRowsChecked : Prop := ∀ t ∈ fiveRowsToCheck, turboRow 5 t.1 t.2.1 t.2.2 = false

theorem no_five_if_turborows {H : List Mask} {a b : Mask} (rows : TurboFiveRowsChecked)
    (hm : H.length = 24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hcap : RemainderBound 5 H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) : (residue H a b).length ≠ 5 := by
  intro he
  obtain ⟨u,w,hmw,hr⟩ := turbo_actual_five_six_row (Or.inl rfl) rfl he htr hl hN hno hcap hdeg ha hb hab
  have hm24 : H.length ∈ ([24,25] : List Nat) := by simpa using hm
  have hx : (H.length,u,w) ∈ fiveRowsToCheck := by
    rw [← exact_five_rows]
    exact List.mem_flatMap.mpr ⟨H.length,hm24,List.mem_map.mpr ⟨(u,w),hmw,rfl⟩⟩
  have hF := rows (H.length,u,w) hx
  change turboRow 5 H.length u w = false at hF
  rw [hr] at hF
  contradiction


#print axioms no_five_if_turborows
end ShanDenseSemantics.FanoMinus
