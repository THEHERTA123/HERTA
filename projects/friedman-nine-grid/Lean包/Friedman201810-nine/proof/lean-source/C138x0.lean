import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n138b0 : No 138 0 164 := blockNo 138 0 164 (by decide +kernel)
theorem n138b164 : No 138 164 238 := blockNo 138 164 74 (by decide +kernel)
end Fmin
