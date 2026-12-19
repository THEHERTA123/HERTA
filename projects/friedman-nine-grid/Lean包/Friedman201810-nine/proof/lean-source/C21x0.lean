import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n21b0 : No 21 0 18 := blockNo 21 0 18 (by decide +kernel)
theorem n21b18 : No 21 18 41 := blockNo 21 18 23 (by decide +kernel)
theorem n21b41 : No 21 41 92 := blockNo 21 41 51 (by decide +kernel)
theorem n21b92 : No 21 92 201 := blockNo 21 92 109 (by decide +kernel)
theorem n21b201 : No 21 201 417 := blockNo 21 201 216 (by decide +kernel)
theorem n21b417 : No 21 417 797 := blockNo 21 417 380 (by decide +kernel)
theorem n21b797 : No 21 797 1198 := blockNo 21 797 401 (by decide +kernel)
theorem n21b1198 : No 21 1198 1560 := blockNo 21 1198 362 (by decide +kernel)
end Fmin
