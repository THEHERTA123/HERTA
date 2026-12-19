import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n126b0 : No 126 0 128 := blockNo 126 0 128 (by decide +kernel)
theorem n126b128 : No 126 128 260 := blockNo 126 128 132 (by decide +kernel)
end Fmin
