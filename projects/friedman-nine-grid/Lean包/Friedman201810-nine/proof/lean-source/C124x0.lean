import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n124b0 : No 124 0 121 := blockNo 124 0 121 (by decide +kernel)
theorem n124b121 : No 124 121 265 := blockNo 124 121 144 (by decide +kernel)
end Fmin
