import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n119b0 : No 119 0 110 := blockNo 119 0 110 (by decide +kernel)
theorem n119b110 : No 119 110 276 := blockNo 119 110 166 (by decide +kernel)
end Fmin
