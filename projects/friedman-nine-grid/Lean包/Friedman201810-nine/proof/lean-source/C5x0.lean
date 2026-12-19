import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n5b0 : No 5 0 33 := blockNo 5 0 33 (by decide +kernel)
theorem n5b33 : No 5 33 47 := blockNo 5 33 14 (by decide +kernel)
theorem n5b47 : No 5 47 58 := blockNo 5 47 11 (by decide +kernel)
theorem n5b58 : No 5 58 71 := blockNo 5 58 13 (by decide +kernel)
theorem n5b71 : No 5 71 87 := blockNo 5 71 16 (by decide +kernel)
theorem n5b87 : No 5 87 106 := blockNo 5 87 19 (by decide +kernel)
theorem n5b106 : No 5 106 129 := blockNo 5 106 23 (by decide +kernel)
theorem n5b129 : No 5 129 157 := blockNo 5 129 28 (by decide +kernel)
theorem n5b157 : No 5 157 191 := blockNo 5 157 34 (by decide +kernel)
theorem n5b191 : No 5 191 232 := blockNo 5 191 41 (by decide +kernel)
end Fmin
