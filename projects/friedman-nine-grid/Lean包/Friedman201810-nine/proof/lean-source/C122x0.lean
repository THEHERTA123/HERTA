import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n122b0 : No 122 0 118 := blockNo 122 0 118 (by decide +kernel)
theorem n122b118 : No 122 118 269 := blockNo 122 118 151 (by decide +kernel)
end Fmin
