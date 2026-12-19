import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n143b0 : No 143 0 183 := blockNo 143 0 183 (by decide +kernel)
theorem n143b183 : No 143 183 230 := blockNo 143 183 47 (by decide +kernel)
end Fmin
