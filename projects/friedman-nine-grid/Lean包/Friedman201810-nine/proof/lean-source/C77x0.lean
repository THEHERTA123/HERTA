import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n77b0 : No 77 0 41 := blockNo 77 0 41 (by decide +kernel)
theorem n77b41 : No 77 41 426 := blockNo 77 41 385 (by decide +kernel)
end Fmin
