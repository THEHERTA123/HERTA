import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n100b0 : No 100 0 73 := blockNo 100 0 73 (by decide +kernel)
theorem n100b73 : No 100 73 328 := blockNo 100 73 255 (by decide +kernel)
end Fmin
