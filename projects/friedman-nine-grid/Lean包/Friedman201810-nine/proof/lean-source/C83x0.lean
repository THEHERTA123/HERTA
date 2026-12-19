import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n83b0 : No 83 0 47 := blockNo 83 0 47 (by decide +kernel)
theorem n83b47 : No 83 47 395 := blockNo 83 47 348 (by decide +kernel)
end Fmin
