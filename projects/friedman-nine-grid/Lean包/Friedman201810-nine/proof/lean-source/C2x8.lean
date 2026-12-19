import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n2b15045 : No 2 15045 15446 := blockNo 2 15045 401 (by decide +kernel)
theorem n2b15446 : No 2 15446 15847 := blockNo 2 15446 401 (by decide +kernel)
theorem n2b15847 : No 2 15847 16248 := blockNo 2 15847 401 (by decide +kernel)
theorem n2b16248 : No 2 16248 16380 := blockNo 2 16248 132 (by decide +kernel)
end Fmin
