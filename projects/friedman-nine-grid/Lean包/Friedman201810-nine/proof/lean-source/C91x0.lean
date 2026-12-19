import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n91b0 : No 91 0 58 := blockNo 91 0 58 (by decide +kernel)
theorem n91b58 : No 91 58 360 := blockNo 91 58 302 (by decide +kernel)
end Fmin
