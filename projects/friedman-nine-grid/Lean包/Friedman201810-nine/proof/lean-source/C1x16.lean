import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n1b30024 : No 1 30024 30425 := blockNo 1 30024 401 (by decide +kernel)
theorem n1b30425 : No 1 30425 30826 := blockNo 1 30425 401 (by decide +kernel)
theorem n1b30826 : No 1 30826 31227 := blockNo 1 30826 401 (by decide +kernel)
theorem n1b31227 : No 1 31227 31628 := blockNo 1 31227 401 (by decide +kernel)
theorem n1b31628 : No 1 31628 32029 := blockNo 1 31628 401 (by decide +kernel)
theorem n1b32029 : No 1 32029 32430 := blockNo 1 32029 401 (by decide +kernel)
theorem n1b32430 : No 1 32430 32760 := blockNo 1 32430 330 (by decide +kernel)
end Fmin
