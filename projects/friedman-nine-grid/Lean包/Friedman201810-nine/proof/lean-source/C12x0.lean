import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n12b0 : No 12 0 22 := blockNo 12 0 22 (by decide +kernel)
theorem n12b22 : No 12 22 35 := blockNo 12 22 13 (by decide +kernel)
theorem n12b35 : No 12 35 56 := blockNo 12 35 21 (by decide +kernel)
theorem n12b56 : No 12 56 90 := blockNo 12 56 34 (by decide +kernel)
theorem n12b90 : No 12 90 143 := blockNo 12 90 53 (by decide +kernel)
theorem n12b143 : No 12 143 225 := blockNo 12 143 82 (by decide +kernel)
theorem n12b225 : No 12 225 350 := blockNo 12 225 125 (by decide +kernel)
theorem n12b350 : No 12 350 536 := blockNo 12 350 186 (by decide +kernel)
theorem n12b536 : No 12 536 802 := blockNo 12 536 266 (by decide +kernel)
theorem n12b802 : No 12 802 1169 := blockNo 12 802 367 (by decide +kernel)
end Fmin
