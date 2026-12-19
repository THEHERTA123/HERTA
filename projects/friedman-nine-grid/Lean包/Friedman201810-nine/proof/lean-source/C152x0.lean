import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n152b0 : No 152 0 213 := blockNo 152 0 213 (by decide +kernel)
theorem n152b213 : No 152 213 216 := blockNo 152 213 3 (by decide +kernel)
end Fmin
