import graph569.Data
namespace Price558.G569
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
theorem page28 : ∀ (x : Fin 48) (z : Tile), rowAt (1344+x.val) z = true := by decide +kernel
theorem cpage28 : ∀ (x : Fin 48), capAt (1344+x.val) = true := by decide +kernel
end Price558.G569
