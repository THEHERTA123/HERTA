import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n81b0 : No 81 0 45 := blockNo 81 0 45 (by decide +kernel)
theorem n81b45 : No 81 45 405 := blockNo 81 45 360 (by decide +kernel)
end Fmin
