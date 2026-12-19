import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n1b0 : No 1 0 72 := blockNo 1 0 72 (by decide +kernel)
theorem n1b72 : No 1 72 102 := blockNo 1 72 30 (by decide +kernel)
theorem n1b102 : No 1 102 125 := blockNo 1 102 23 (by decide +kernel)
theorem n1b125 : No 1 125 145 := blockNo 1 125 20 (by decide +kernel)
theorem n1b145 : No 1 145 162 := blockNo 1 145 17 (by decide +kernel)
theorem n1b162 : No 1 162 178 := blockNo 1 162 16 (by decide +kernel)
theorem n1b178 : No 1 178 193 := blockNo 1 178 15 (by decide +kernel)
theorem n1b193 : No 1 193 206 := blockNo 1 193 13 (by decide +kernel)
theorem n1b206 : No 1 206 219 := blockNo 1 206 13 (by decide +kernel)
theorem n1b219 : No 1 219 231 := blockNo 1 219 12 (by decide +kernel)
end Fmin
