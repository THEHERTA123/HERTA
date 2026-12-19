import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n54b0 : No 54 0 25 := blockNo 54 0 25 (by decide +kernel)
theorem n54b25 : No 54 25 175 := blockNo 54 25 150 (by decide +kernel)
theorem n54b175 : No 54 175 576 := blockNo 54 175 401 (by decide +kernel)
theorem n54b576 : No 54 576 607 := blockNo 54 576 31 (by decide +kernel)
end Fmin
