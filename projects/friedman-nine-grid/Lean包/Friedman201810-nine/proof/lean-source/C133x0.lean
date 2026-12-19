import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n133b0 : No 133 0 148 := blockNo 133 0 148 (by decide +kernel)
theorem n133b148 : No 133 148 247 := blockNo 133 148 99 (by decide +kernel)
end Fmin
