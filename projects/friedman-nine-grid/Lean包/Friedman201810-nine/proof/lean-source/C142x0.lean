import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n142b0 : No 142 0 179 := blockNo 142 0 179 (by decide +kernel)
theorem n142b179 : No 142 179 231 := blockNo 142 179 52 (by decide +kernel)
end Fmin
