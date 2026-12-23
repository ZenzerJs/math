import B51Four5444PinIntegrated
namespace ShanDenseSemantics.AcceptanceAudit
theorem matcher_interface_exact :
    ShanRankNineArithmetic.B51Geometry.Dense14Matcher ↔
      (∀ {H : List Mask}, (H.length = 24 ∨ H.length = 25) → H.Nodup →
        (∀ t ∈ H, triple t) → Linear H → MinDegree H → HasFour H) :=
  ⟨fun matcher {_} hm hn ht hl hd => matcher _ hn ht hl hd hm,
   fun residual _ hn ht hl hd hm => residual hm hn ht hl hd⟩
#print axioms matcher_interface_exact
end ShanDenseSemantics.AcceptanceAudit
