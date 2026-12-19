import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n151b0 : No 151 0 209 := blockNo 151 0 209 (by decide +kernel)
theorem n151b209 : No 151 209 217 := blockNo 151 209 8 (by decide +kernel)
end Fmin
