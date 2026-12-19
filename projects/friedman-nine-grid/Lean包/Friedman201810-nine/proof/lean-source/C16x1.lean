import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n16b1883 : No 16 1883 2048 := blockNo 16 1883 165 (by decide +kernel)
end Fmin
