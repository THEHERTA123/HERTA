import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n114b0 : No 114 0 100 := blockNo 114 0 100 (by decide +kernel)
theorem n114b100 : No 114 100 288 := blockNo 114 100 188 (by decide +kernel)
end Fmin
