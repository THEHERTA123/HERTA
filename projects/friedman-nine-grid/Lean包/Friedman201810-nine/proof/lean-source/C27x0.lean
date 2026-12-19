import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n27b0 : No 27 0 18 := blockNo 27 0 18 (by decide +kernel)
theorem n27b18 : No 27 18 51 := blockNo 27 18 33 (by decide +kernel)
theorem n27b51 : No 27 51 141 := blockNo 27 51 90 (by decide +kernel)
theorem n27b141 : No 27 141 360 := blockNo 27 141 219 (by decide +kernel)
theorem n27b360 : No 27 360 761 := blockNo 27 360 401 (by decide +kernel)
theorem n27b761 : No 27 761 1162 := blockNo 27 761 401 (by decide +kernel)
theorem n27b1162 : No 27 1162 1214 := blockNo 27 1162 52 (by decide +kernel)
end Fmin
