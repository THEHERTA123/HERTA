import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n86b0 : No 86 0 50 := blockNo 86 0 50 (by decide +kernel)
theorem n86b50 : No 86 50 381 := blockNo 86 50 331 (by decide +kernel)
end Fmin
