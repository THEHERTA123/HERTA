import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n106b0 : No 106 0 84 := blockNo 106 0 84 (by decide +kernel)
theorem n106b84 : No 106 84 310 := blockNo 106 84 226 (by decide +kernel)
end Fmin
