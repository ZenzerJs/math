import F2435Rep9C10
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p50 : FanoMRV.Plan := #[(4, #[0,2,0,3,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(4, #[0,0,2,3,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,9,0]),(3, #[0,3,6,0,0,0,0]),(7, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[7,0,0,0,0,0,0]),(7, #[0,0,0,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[10,0,0,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
def p54 : FanoMRV.Plan := #[(5, #[2,0,0,0,14,0,0]),(3, #[0,3,4,5,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[6,0,8,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,9,0,0,11,0,0]),(9, #[0,0,0,10,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[12,0,0,13,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,15,16,17,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[18,0,21,0,0,0,0]),(15, #[0,19,0,0,0,0,0]),(8, #[20,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[0,0,22,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [8449,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
def p55 : FanoMRV.Plan := #[(9, #[2,0,0,4,0,0,0]),(13, #[0,0,0,3,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [8464,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
end ShanDenseSearch.Fano2435.Rep9
