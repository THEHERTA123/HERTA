import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n170b0 : No 170 0 193 := blockNo 170 0 193 (by decide +kernel)
end Fmin
