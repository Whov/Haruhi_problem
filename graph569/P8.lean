import graph569.Data
namespace Price558.G569
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
theorem page8 : ∀ (x : Fin 48) (z : Tile), rowAt (384+x.val) z = true := by decide +kernel
theorem cpage8 : ∀ (x : Fin 48), capAt (384+x.val) = true := by decide +kernel
end Price558.G569
