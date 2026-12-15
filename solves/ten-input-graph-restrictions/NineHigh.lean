-- Nine-vertex specialization of the search credited in NineEngine.lean.
import NineEngine

namespace PEqualNP.Outside.NineVertex
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pieceHigh : chkT topC [] (pr [(1, 12), (2, 12), (4, 12), (8, 12), (32, 12), (128, 12), (64, 11), (256, 11), (1024, 11), (512, 10), (2048, 10), (8192, 10)] 0) (1, 0) 0 14 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] FF 1 = false := by decide +kernel

end PEqualNP.Outside.NineVertex
