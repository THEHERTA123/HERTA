import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n29b0 : No 29 0 18 := blockNo 29 0 18 (by decide +kernel)
theorem n29b18 : No 29 18 55 := blockNo 29 18 37 (by decide +kernel)
theorem n29b55 : No 29 55 162 := blockNo 29 55 107 (by decide +kernel)
theorem n29b162 : No 29 162 429 := blockNo 29 162 267 (by decide +kernel)
theorem n29b429 : No 29 429 830 := blockNo 29 429 401 (by decide +kernel)
theorem n29b830 : No 29 830 1130 := blockNo 29 830 300 (by decide +kernel)
end Fmin
