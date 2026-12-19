import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n48b0 : No 48 0 22 := blockNo 48 0 22 (by decide +kernel)
theorem n48b22 : No 48 22 130 := blockNo 48 22 108 (by decide +kernel)
theorem n48b130 : No 48 130 531 := blockNo 48 130 401 (by decide +kernel)
theorem n48b531 : No 48 531 683 := blockNo 48 531 152 (by decide +kernel)
end Fmin
