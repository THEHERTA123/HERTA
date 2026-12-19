import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n78b0 : No 78 0 43 := blockNo 78 0 43 (by decide +kernel)
theorem n78b43 : No 78 43 420 := blockNo 78 43 377 (by decide +kernel)
end Fmin
