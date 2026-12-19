import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n93b0 : No 93 0 60 := blockNo 93 0 60 (by decide +kernel)
theorem n93b60 : No 93 60 353 := blockNo 93 60 293 (by decide +kernel)
end Fmin
