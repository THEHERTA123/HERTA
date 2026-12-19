import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n3b0 : No 3 0 42 := blockNo 3 0 42 (by decide +kernel)
theorem n3b42 : No 3 42 60 := blockNo 3 42 18 (by decide +kernel)
theorem n3b60 : No 3 60 74 := blockNo 3 60 14 (by decide +kernel)
theorem n3b74 : No 3 74 85 := blockNo 3 74 11 (by decide +kernel)
theorem n3b85 : No 3 85 96 := blockNo 3 85 11 (by decide +kernel)
theorem n3b96 : No 3 96 108 := blockNo 3 96 12 (by decide +kernel)
theorem n3b108 : No 3 108 122 := blockNo 3 108 14 (by decide +kernel)
theorem n3b122 : No 3 122 138 := blockNo 3 122 16 (by decide +kernel)
theorem n3b138 : No 3 138 156 := blockNo 3 138 18 (by decide +kernel)
theorem n3b156 : No 3 156 176 := blockNo 3 156 20 (by decide +kernel)
end Fmin
