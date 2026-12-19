import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n101b0 : No 101 0 74 := blockNo 101 0 74 (by decide +kernel)
theorem n101b74 : No 101 74 325 := blockNo 101 74 251 (by decide +kernel)
end Fmin
