import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n113b0 : No 113 0 98 := blockNo 113 0 98 (by decide +kernel)
theorem n113b98 : No 113 98 290 := blockNo 113 98 192 (by decide +kernel)
end Fmin
