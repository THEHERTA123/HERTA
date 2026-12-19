import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n6b0 : No 6 0 30 := blockNo 6 0 30 (by decide +kernel)
theorem n6b30 : No 6 30 43 := blockNo 6 30 13 (by decide +kernel)
theorem n6b43 : No 6 43 55 := blockNo 6 43 12 (by decide +kernel)
theorem n6b55 : No 6 55 70 := blockNo 6 55 15 (by decide +kernel)
theorem n6b70 : No 6 70 89 := blockNo 6 70 19 (by decide +kernel)
theorem n6b89 : No 6 89 113 := blockNo 6 89 24 (by decide +kernel)
theorem n6b113 : No 6 113 143 := blockNo 6 113 30 (by decide +kernel)
theorem n6b143 : No 6 143 181 := blockNo 6 143 38 (by decide +kernel)
theorem n6b181 : No 6 181 229 := blockNo 6 181 48 (by decide +kernel)
theorem n6b229 : No 6 229 289 := blockNo 6 229 60 (by decide +kernel)
end Fmin
