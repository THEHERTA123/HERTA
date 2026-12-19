import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n80b0 : No 80 0 44 := blockNo 80 0 44 (by decide +kernel)
theorem n80b44 : No 80 44 410 := blockNo 80 44 366 (by decide +kernel)
end Fmin
