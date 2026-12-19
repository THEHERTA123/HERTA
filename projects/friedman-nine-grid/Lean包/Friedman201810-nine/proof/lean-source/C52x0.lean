import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n52b0 : No 52 0 24 := blockNo 52 0 24 (by decide +kernel)
theorem n52b24 : No 52 24 159 := blockNo 52 24 135 (by decide +kernel)
theorem n52b159 : No 52 159 560 := blockNo 52 159 401 (by decide +kernel)
theorem n52b560 : No 52 560 630 := blockNo 52 560 70 (by decide +kernel)
end Fmin
