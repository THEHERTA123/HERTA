import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n15b0 : No 15 0 20 := blockNo 15 0 20 (by decide +kernel)
theorem n15b20 : No 15 20 36 := blockNo 15 20 16 (by decide +kernel)
theorem n15b36 : No 15 36 65 := blockNo 15 36 29 (by decide +kernel)
theorem n15b65 : No 15 65 116 := blockNo 15 65 51 (by decide +kernel)
theorem n15b116 : No 15 116 204 := blockNo 15 116 88 (by decide +kernel)
theorem n15b204 : No 15 204 352 := blockNo 15 204 148 (by decide +kernel)
theorem n15b352 : No 15 352 589 := blockNo 15 352 237 (by decide +kernel)
theorem n15b589 : No 15 589 946 := blockNo 15 589 357 (by decide +kernel)
theorem n15b946 : No 15 946 1347 := blockNo 15 946 401 (by decide +kernel)
theorem n15b1347 : No 15 1347 1748 := blockNo 15 1347 401 (by decide +kernel)
end Fmin
