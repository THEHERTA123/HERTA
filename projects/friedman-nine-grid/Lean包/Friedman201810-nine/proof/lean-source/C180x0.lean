import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n180b0 : No 180 0 182 := blockNo 180 0 182 (by decide +kernel)
end Fmin
