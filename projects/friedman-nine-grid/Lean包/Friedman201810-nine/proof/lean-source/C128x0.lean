import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n128b0 : No 128 0 131 := blockNo 128 0 131 (by decide +kernel)
theorem n128b131 : No 128 131 256 := blockNo 128 131 125 (by decide +kernel)
end Fmin
