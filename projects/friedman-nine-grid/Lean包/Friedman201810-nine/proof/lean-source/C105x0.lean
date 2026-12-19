import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n105b0 : No 105 0 83 := blockNo 105 0 83 (by decide +kernel)
theorem n105b83 : No 105 83 312 := blockNo 105 83 229 (by decide +kernel)
end Fmin
