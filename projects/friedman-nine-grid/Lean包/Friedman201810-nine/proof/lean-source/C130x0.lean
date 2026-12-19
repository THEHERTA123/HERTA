import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n130b0 : No 130 0 140 := blockNo 130 0 140 (by decide +kernel)
theorem n130b140 : No 130 140 252 := blockNo 130 140 112 (by decide +kernel)
end Fmin
