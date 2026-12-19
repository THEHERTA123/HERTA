import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n103b0 : No 103 0 78 := blockNo 103 0 78 (by decide +kernel)
theorem n103b78 : No 103 78 319 := blockNo 103 78 241 (by decide +kernel)
end Fmin
