import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n13b1378 : No 13 1378 1779 := blockNo 13 1378 401 (by decide +kernel)
theorem n13b1779 : No 13 1779 2180 := blockNo 13 1779 401 (by decide +kernel)
theorem n13b2180 : No 13 2180 2520 := blockNo 13 2180 340 (by decide +kernel)
end Fmin
