import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n141b0 : No 141 0 174 := blockNo 141 0 174 (by decide +kernel)
theorem n141b174 : No 141 174 233 := blockNo 141 174 59 (by decide +kernel)
end Fmin
