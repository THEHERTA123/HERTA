import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n20b0 : No 20 0 18 := blockNo 20 0 18 (by decide +kernel)
theorem n20b18 : No 20 18 39 := blockNo 20 18 21 (by decide +kernel)
theorem n20b39 : No 20 39 85 := blockNo 20 39 46 (by decide +kernel)
theorem n20b85 : No 20 85 180 := blockNo 20 85 95 (by decide +kernel)
theorem n20b180 : No 20 180 366 := blockNo 20 180 186 (by decide +kernel)
theorem n20b366 : No 20 366 697 := blockNo 20 366 331 (by decide +kernel)
theorem n20b697 : No 20 697 1098 := blockNo 20 697 401 (by decide +kernel)
theorem n20b1098 : No 20 1098 1499 := blockNo 20 1098 401 (by decide +kernel)
theorem n20b1499 : No 20 1499 1638 := blockNo 20 1499 139 (by decide +kernel)
end Fmin
