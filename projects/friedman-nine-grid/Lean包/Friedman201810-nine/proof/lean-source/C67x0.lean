import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n67b0 : No 67 0 33 := blockNo 67 0 33 (by decide +kernel)
theorem n67b33 : No 67 33 306 := blockNo 67 33 273 (by decide +kernel)
theorem n67b306 : No 67 306 489 := blockNo 67 306 183 (by decide +kernel)
end Fmin
