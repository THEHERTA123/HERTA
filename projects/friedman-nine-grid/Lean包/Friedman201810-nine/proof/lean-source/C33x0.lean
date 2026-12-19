import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n33b0 : No 33 0 18 := blockNo 33 0 18 (by decide +kernel)
theorem n33b18 : No 33 18 64 := blockNo 33 18 46 (by decide +kernel)
theorem n33b64 : No 33 64 211 := blockNo 33 64 147 (by decide +kernel)
theorem n33b211 : No 33 211 589 := blockNo 33 211 378 (by decide +kernel)
theorem n33b589 : No 33 589 990 := blockNo 33 589 401 (by decide +kernel)
theorem n33b990 : No 33 990 993 := blockNo 33 990 3 (by decide +kernel)
end Fmin
