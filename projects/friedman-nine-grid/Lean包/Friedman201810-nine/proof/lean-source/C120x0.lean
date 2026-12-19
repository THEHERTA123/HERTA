import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n120b0 : No 120 0 114 := blockNo 120 0 114 (by decide +kernel)
theorem n120b114 : No 120 114 273 := blockNo 120 114 159 (by decide +kernel)
end Fmin
