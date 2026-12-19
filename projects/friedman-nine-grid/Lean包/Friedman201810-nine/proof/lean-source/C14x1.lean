import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n14b1582 : No 14 1582 1983 := blockNo 14 1582 401 (by decide +kernel)
theorem n14b1983 : No 14 1983 2340 := blockNo 14 1983 357 (by decide +kernel)
end Fmin
