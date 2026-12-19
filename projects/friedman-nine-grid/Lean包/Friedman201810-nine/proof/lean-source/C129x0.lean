import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n129b0 : No 129 0 134 := blockNo 129 0 134 (by decide +kernel)
theorem n129b134 : No 129 134 254 := blockNo 129 134 120 (by decide +kernel)
end Fmin
