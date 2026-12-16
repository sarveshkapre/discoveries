import Guide
namespace WitnessDescent.Reverse.Joint

def tapeNine : String := include_str "guide.txt"

set_option maxHeartbeats 0 in
theorem nine_cert : verified 9 88 79 tapeNine.toUTF8 = true := by native_decide

end WitnessDescent.Reverse.Joint
