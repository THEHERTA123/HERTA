import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n150b0 : No 150 0 206 := blockNo 150 0 206 (by decide +kernel)
theorem n150b206 : No 150 206 219 := blockNo 150 206 13 (by decide +kernel)
end Fmin
