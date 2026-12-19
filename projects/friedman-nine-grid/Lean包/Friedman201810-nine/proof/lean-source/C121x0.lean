import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n121b0 : No 121 0 115 := blockNo 121 0 115 (by decide +kernel)
theorem n121b115 : No 121 115 271 := blockNo 121 115 156 (by decide +kernel)
end Fmin
