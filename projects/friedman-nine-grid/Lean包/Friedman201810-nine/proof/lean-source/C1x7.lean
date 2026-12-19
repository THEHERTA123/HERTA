import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n1b2503 : No 1 2503 2599 := blockNo 1 2503 96 (by decide +kernel)
theorem n1b2599 : No 1 2599 2699 := blockNo 1 2599 100 (by decide +kernel)
theorem n1b2699 : No 1 2699 2802 := blockNo 1 2699 103 (by decide +kernel)
theorem n1b2802 : No 1 2802 2909 := blockNo 1 2802 107 (by decide +kernel)
theorem n1b2909 : No 1 2909 3019 := blockNo 1 2909 110 (by decide +kernel)
theorem n1b3019 : No 1 3019 3133 := blockNo 1 3019 114 (by decide +kernel)
theorem n1b3133 : No 1 3133 3252 := blockNo 1 3133 119 (by decide +kernel)
theorem n1b3252 : No 1 3252 3375 := blockNo 1 3252 123 (by decide +kernel)
theorem n1b3375 : No 1 3375 3502 := blockNo 1 3375 127 (by decide +kernel)
theorem n1b3502 : No 1 3502 3632 := blockNo 1 3502 130 (by decide +kernel)
end Fmin
