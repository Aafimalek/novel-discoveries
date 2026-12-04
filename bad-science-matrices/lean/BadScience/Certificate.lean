import BadScience.Finite
namespace BadScience
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_check : check 257 board 0 zero = true := by decide +kernel
#print axioms finite_check
end BadScience
