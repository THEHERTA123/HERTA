import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n15b1748 : No 15 1748 2149 := blockNo 15 1748 401 (by decide +kernel)
theorem n15b2149 : No 15 2149 2184 := blockNo 15 2149 35 (by decide +kernel)
end Fmin
