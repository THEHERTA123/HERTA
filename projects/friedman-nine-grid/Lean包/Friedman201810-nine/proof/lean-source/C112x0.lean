import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n112b0 : No 112 0 96 := blockNo 112 0 96 (by decide +kernel)
theorem n112b96 : No 112 96 293 := blockNo 112 96 197 (by decide +kernel)
end Fmin
