import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n160b0 : No 160 0 205 := blockNo 160 0 205 (by decide +kernel)
end Fmin
