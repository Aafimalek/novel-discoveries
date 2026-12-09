import SparseHistogram
-- Concrete witnesses for b = 33 through 40 from certificates.csv.

namespace Golomb

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem both33 : IsThreshold 33 147 ∧ IsMinDiameter 146 179 211 := by
  apply optimaOfTwoWords 33 147 211 8 5
    (certificateWord 211 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 128, 137, 142, 150, 154, 162, 168, 176, 179, 187, 194, 202, 204])
    (certificateWord 211 [6, 7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 128, 137, 142, 150, 154, 162, 168, 176, 179, 187, 194, 202, 204])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=66)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=66)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both34 : IsThreshold 34 154 ∧ IsMinDiameter 153 187 220 := by
  apply optimaOfTwoWords 34 154 220 8 6
    (certificateWord 220 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 128, 137, 146, 151, 159, 163, 171, 177, 185, 188, 196, 203, 211, 213])
    (certificateWord 220 [6, 7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 128, 137, 146, 151, 159, 163, 171, 177, 185, 188, 196, 203, 211, 213])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=68)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=68)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both35 : IsThreshold 35 161 ∧ IsMinDiameter 160 195 229 := by
  apply optimaOfTwoWords 35 161 229 8 7
    (certificateWord 229 [8, 17, 26, 35, 44, 53, 58, 66, 70, 78, 84, 92, 95, 103, 110, 118, 120, 128, 136, 141, 148, 152, 159, 165, 172, 175, 182, 189, 194, 200, 204, 210, 216, 221])
    (certificateWord 229 [4, 8, 17, 26, 35, 44, 53, 58, 66, 70, 78, 84, 92, 95, 103, 110, 118, 120, 128, 136, 141, 148, 152, 159, 165, 172, 175, 182, 189, 194, 200, 204, 210, 216, 221])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=70)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=70)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both36 : IsThreshold 36 168 ∧ IsMinDiameter 167 203 238 := by
  apply optimaOfTwoWords 36 168 238 8 8
    (certificateWord 238 [8, 17, 26, 35, 44, 53, 62, 67, 75, 79, 87, 93, 101, 104, 112, 119, 127, 129, 137, 145, 150, 157, 161, 168, 174, 181, 184, 191, 198, 203, 209, 213, 219, 225, 230])
    (certificateWord 238 [4, 8, 17, 26, 35, 44, 53, 62, 67, 75, 79, 87, 93, 101, 104, 112, 119, 127, 129, 137, 145, 150, 157, 161, 168, 174, 181, 184, 191, 198, 203, 209, 213, 219, 225, 230])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=72)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=72)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both37 : IsThreshold 37 176 ∧ IsMinDiameter 175 212 248 := by
  apply optimaOfTwoWords 37 176 248 9 1
    (certificateWord 248 [8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239])
    (certificateWord 248 [7, 8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=74)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=74)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both38 : IsThreshold 38 184 ∧ IsMinDiameter 183 221 258 := by
  apply optimaOfTwoWords 38 184 258 9 2
    (certificateWord 258 [8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249])
    (certificateWord 258 [7, 8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=76)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=76)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both39 : IsThreshold 39 192 ∧ IsMinDiameter 191 230 268 := by
  apply optimaOfTwoWords 39 192 268 9 3
    (certificateWord 268 [8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249, 259])
    (certificateWord 268 [7, 8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249, 259])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=78)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=78)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

theorem both40 : IsThreshold 40 200 ∧ IsMinDiameter 199 239 278 := by
  apply optimaOfTwoWords 40 200 278 9 4
    (certificateWord 278 [8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249, 259, 269])
    (certificateWord 278 [7, 8, 13, 22, 28, 37, 41, 50, 57, 66, 69, 78, 86, 95, 97, 106, 114, 119, 127, 133, 141, 145, 153, 160, 168, 171, 179, 186, 191, 198, 204, 211, 215, 222, 228, 233, 239, 249, 259, 269])
  · decide
  · decide
  · decide
  · decide
  · apply realizesSparse (D:=80)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel
  · apply realizesSparse (D:=80)
    · apply adjacentSorted_sound; decide +kernel
    all_goals decide +kernel

#print axioms both40

end Golomb
