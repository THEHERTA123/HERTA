import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n87b0 : No 87 0 52 := blockNo 87 0 52 (by decide +kernel)
theorem n87b52 : No 87 52 377 := blockNo 87 52 325 (by decide +kernel)
end Fmin
