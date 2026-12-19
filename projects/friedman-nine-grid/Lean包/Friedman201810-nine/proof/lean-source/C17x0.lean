import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n17b0 : No 17 0 19 := blockNo 17 0 19 (by decide +kernel)
theorem n17b19 : No 17 19 37 := blockNo 17 19 18 (by decide +kernel)
theorem n17b37 : No 17 37 72 := blockNo 17 37 35 (by decide +kernel)
theorem n17b72 : No 17 72 138 := blockNo 17 72 66 (by decide +kernel)
theorem n17b138 : No 17 138 259 := blockNo 17 138 121 (by decide +kernel)
theorem n17b259 : No 17 259 469 := blockNo 17 259 210 (by decide +kernel)
theorem n17b469 : No 17 469 808 := blockNo 17 469 339 (by decide +kernel)
theorem n17b808 : No 17 808 1209 := blockNo 17 808 401 (by decide +kernel)
theorem n17b1209 : No 17 1209 1610 := blockNo 17 1209 401 (by decide +kernel)
theorem n17b1610 : No 17 1610 1928 := blockNo 17 1610 318 (by decide +kernel)
end Fmin
