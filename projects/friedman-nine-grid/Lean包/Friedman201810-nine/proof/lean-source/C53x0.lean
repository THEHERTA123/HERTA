import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n53b0 : No 53 0 24 := blockNo 53 0 24 (by decide +kernel)
theorem n53b24 : No 53 24 164 := blockNo 53 24 140 (by decide +kernel)
theorem n53b164 : No 53 164 565 := blockNo 53 164 401 (by decide +kernel)
theorem n53b565 : No 53 565 619 := blockNo 53 565 54 (by decide +kernel)
end Fmin
