import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n104b0 : No 104 0 80 := blockNo 104 0 80 (by decide +kernel)
theorem n104b80 : No 104 80 315 := blockNo 104 80 235 (by decide +kernel)
end Fmin
