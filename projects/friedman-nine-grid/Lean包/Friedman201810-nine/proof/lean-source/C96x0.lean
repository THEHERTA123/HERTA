import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n96b0 : No 96 0 66 := blockNo 96 0 66 (by decide +kernel)
theorem n96b66 : No 96 66 342 := blockNo 96 66 276 (by decide +kernel)
end Fmin
