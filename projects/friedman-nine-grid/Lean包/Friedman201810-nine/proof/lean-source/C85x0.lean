import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n85b0 : No 85 0 49 := blockNo 85 0 49 (by decide +kernel)
theorem n85b49 : No 85 49 386 := blockNo 85 49 337 (by decide +kernel)
end Fmin
