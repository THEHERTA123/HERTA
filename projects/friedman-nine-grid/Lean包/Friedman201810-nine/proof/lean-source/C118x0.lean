import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n118b0 : No 118 0 108 := blockNo 118 0 108 (by decide +kernel)
theorem n118b108 : No 118 108 278 := blockNo 118 108 170 (by decide +kernel)
end Fmin
