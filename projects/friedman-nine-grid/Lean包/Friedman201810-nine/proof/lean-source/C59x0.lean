import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n59b0 : No 59 0 28 := blockNo 59 0 28 (by decide +kernel)
theorem n59b28 : No 59 28 221 := blockNo 59 28 193 (by decide +kernel)
theorem n59b221 : No 59 221 556 := blockNo 59 221 335 (by decide +kernel)
end Fmin
