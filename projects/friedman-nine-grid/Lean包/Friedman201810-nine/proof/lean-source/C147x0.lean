import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n147b0 : No 147 0 196 := blockNo 147 0 196 (by decide +kernel)
theorem n147b196 : No 147 196 223 := blockNo 147 196 27 (by decide +kernel)
end Fmin
