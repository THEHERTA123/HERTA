import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n169b0 : No 169 0 194 := blockNo 169 0 194 (by decide +kernel)
end Fmin
