import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n57b0 : No 57 0 27 := blockNo 57 0 27 (by decide +kernel)
theorem n57b27 : No 57 27 204 := blockNo 57 27 177 (by decide +kernel)
theorem n57b204 : No 57 204 575 := blockNo 57 204 371 (by decide +kernel)
end Fmin
