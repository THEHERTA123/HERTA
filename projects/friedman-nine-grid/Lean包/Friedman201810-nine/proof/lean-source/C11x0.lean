import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n11b0 : No 11 0 23 := blockNo 11 0 23 (by decide +kernel)
theorem n11b23 : No 11 23 36 := blockNo 11 23 13 (by decide +kernel)
theorem n11b36 : No 11 36 56 := blockNo 11 36 20 (by decide +kernel)
theorem n11b56 : No 11 56 86 := blockNo 11 56 30 (by decide +kernel)
theorem n11b86 : No 11 86 132 := blockNo 11 86 46 (by decide +kernel)
theorem n11b132 : No 11 132 201 := blockNo 11 132 69 (by decide +kernel)
theorem n11b201 : No 11 201 303 := blockNo 11 201 102 (by decide +kernel)
theorem n11b303 : No 11 303 452 := blockNo 11 303 149 (by decide +kernel)
theorem n11b452 : No 11 452 663 := blockNo 11 452 211 (by decide +kernel)
theorem n11b663 : No 11 663 955 := blockNo 11 663 292 (by decide +kernel)
end Fmin
