import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n95b0 : No 95 0 64 := blockNo 95 0 64 (by decide +kernel)
theorem n95b64 : No 95 64 345 := blockNo 95 64 281 (by decide +kernel)
end Fmin
