import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n9b0 : No 9 0 25 := blockNo 9 0 25 (by decide +kernel)
theorem n9b25 : No 9 25 37 := blockNo 9 25 12 (by decide +kernel)
theorem n9b37 : No 9 37 53 := blockNo 9 37 16 (by decide +kernel)
theorem n9b53 : No 9 53 76 := blockNo 9 53 23 (by decide +kernel)
theorem n9b76 : No 9 76 108 := blockNo 9 76 32 (by decide +kernel)
theorem n9b108 : No 9 108 153 := blockNo 9 108 45 (by decide +kernel)
theorem n9b153 : No 9 153 216 := blockNo 9 153 63 (by decide +kernel)
theorem n9b216 : No 9 216 304 := blockNo 9 216 88 (by decide +kernel)
theorem n9b304 : No 9 304 424 := blockNo 9 304 120 (by decide +kernel)
theorem n9b424 : No 9 424 587 := blockNo 9 424 163 (by decide +kernel)
end Fmin
