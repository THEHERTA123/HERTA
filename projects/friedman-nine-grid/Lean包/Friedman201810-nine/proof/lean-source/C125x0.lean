import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n125b0 : No 125 0 125 := blockNo 125 0 125 (by decide +kernel)
theorem n125b125 : No 125 125 263 := blockNo 125 125 138 (by decide +kernel)
end Fmin
