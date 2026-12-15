-- Nine-vertex specialization of the search credited in NineEngine.lean.
import NineEngine

namespace PEqualNP.Outside.NineVertex
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pieceZero : chkT topC [] (pr [(1, 12), (2, 12), (4, 12), (8, 12), (32, 12), (128, 12), (64, 11), (256, 11), (1024, 11), (512, 10), (2048, 10), (8192, 10)] 0) (1, 0) 0 14 [0] FF 1 = false := by decide +kernel

end PEqualNP.Outside.NineVertex
