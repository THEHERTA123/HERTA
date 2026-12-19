import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n74b0 : No 74 0 39 := blockNo 74 0 39 (by decide +kernel)
theorem n74b39 : No 74 39 396 := blockNo 74 39 357 (by decide +kernel)
theorem n74b396 : No 74 396 443 := blockNo 74 396 47 (by decide +kernel)
end Fmin
