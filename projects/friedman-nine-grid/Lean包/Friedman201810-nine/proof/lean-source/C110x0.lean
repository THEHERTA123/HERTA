import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n110b0 : No 110 0 91 := blockNo 110 0 91 (by decide +kernel)
theorem n110b91 : No 110 91 298 := blockNo 110 91 207 (by decide +kernel)
end Fmin
