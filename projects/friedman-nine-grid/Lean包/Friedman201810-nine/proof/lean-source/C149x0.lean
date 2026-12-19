import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n149b0 : No 149 0 204 := blockNo 149 0 204 (by decide +kernel)
theorem n149b204 : No 149 204 220 := blockNo 149 204 16 (by decide +kernel)
end Fmin
