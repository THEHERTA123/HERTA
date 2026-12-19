import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n117b0 : No 117 0 107 := blockNo 117 0 107 (by decide +kernel)
theorem n117b107 : No 117 107 280 := blockNo 117 107 173 (by decide +kernel)
end Fmin
