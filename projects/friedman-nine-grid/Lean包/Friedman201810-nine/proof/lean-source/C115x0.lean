import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n115b0 : No 115 0 103 := blockNo 115 0 103 (by decide +kernel)
theorem n115b103 : No 115 103 285 := blockNo 115 103 182 (by decide +kernel)
end Fmin
