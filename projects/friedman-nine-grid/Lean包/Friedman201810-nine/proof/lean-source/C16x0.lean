import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n16b0 : No 16 0 19 := blockNo 16 0 19 (by decide +kernel)
theorem n16b19 : No 16 19 36 := blockNo 16 19 17 (by decide +kernel)
theorem n16b36 : No 16 36 67 := blockNo 16 36 31 (by decide +kernel)
theorem n16b67 : No 16 67 124 := blockNo 16 67 57 (by decide +kernel)
theorem n16b124 : No 16 124 226 := blockNo 16 124 102 (by decide +kernel)
theorem n16b226 : No 16 226 400 := blockNo 16 226 174 (by decide +kernel)
theorem n16b400 : No 16 400 680 := blockNo 16 400 280 (by decide +kernel)
theorem n16b680 : No 16 680 1081 := blockNo 16 680 401 (by decide +kernel)
theorem n16b1081 : No 16 1081 1482 := blockNo 16 1081 401 (by decide +kernel)
theorem n16b1482 : No 16 1482 1883 := blockNo 16 1482 401 (by decide +kernel)
end Fmin
