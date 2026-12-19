import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n116b0 : No 116 0 104 := blockNo 116 0 104 (by decide +kernel)
theorem n116b104 : No 116 104 283 := blockNo 116 104 179 (by decide +kernel)
end Fmin
