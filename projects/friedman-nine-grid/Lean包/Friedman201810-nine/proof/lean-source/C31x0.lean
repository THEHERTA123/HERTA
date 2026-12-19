import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n31b0 : No 31 0 18 := blockNo 31 0 18 (by decide +kernel)
theorem n31b18 : No 31 18 59 := blockNo 31 18 41 (by decide +kernel)
theorem n31b59 : No 31 59 184 := blockNo 31 59 125 (by decide +kernel)
theorem n31b184 : No 31 184 502 := blockNo 31 184 318 (by decide +kernel)
theorem n31b502 : No 31 502 903 := blockNo 31 502 401 (by decide +kernel)
theorem n31b903 : No 31 903 1057 := blockNo 31 903 154 (by decide +kernel)
end Fmin
