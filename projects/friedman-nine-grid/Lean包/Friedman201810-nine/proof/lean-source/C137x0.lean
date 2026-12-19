import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n137b0 : No 137 0 160 := blockNo 137 0 160 (by decide +kernel)
theorem n137b160 : No 137 160 240 := blockNo 137 160 80 (by decide +kernel)
end Fmin
