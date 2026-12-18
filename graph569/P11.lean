import graph569.Data
namespace Price558.G569
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
theorem page11 : ∀ (x : Fin 48) (z : Tile), rowAt (528+x.val) z = true := by decide +kernel
theorem cpage11 : ∀ (x : Fin 48), capAt (528+x.val) = true := by decide +kernel
end Price558.G569
