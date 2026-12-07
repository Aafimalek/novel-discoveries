import FiniteCore
-- Concrete certificate rows b = 4 through 32 from certificates.csv.
-- Each row is checked against the actual Boolean-word predicate in the kernel.

namespace Golomb

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem both4 : IsThreshold 4 4 ∧ IsMinDiameter 3 7 10 := by
  apply optimaOfCertificate 4 4 10 3 1 5 [2, 4, 7]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both5 : IsThreshold 5 6 ∧ IsMinDiameter 5 10 14 := by
  apply optimaOfCertificate 5 6 14 3 2 5 [2, 4, 7, 11]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both6 : IsThreshold 6 8 ∧ IsMinDiameter 7 13 18 := by
  apply optimaOfCertificate 6 8 18 3 3 4 [3, 7, 10, 12, 15]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both7 : IsThreshold 7 11 ∧ IsMinDiameter 10 17 23 := by
  apply optimaOfCertificate 7 11 23 4 1 4 [3, 6, 11, 14, 18, 20]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both8 : IsThreshold 8 14 ∧ IsMinDiameter 13 21 28 := by
  apply optimaOfCertificate 8 14 28 4 2 4 [3, 6, 11, 16, 19, 23, 25]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both9 : IsThreshold 9 17 ∧ IsMinDiameter 16 25 33 := by
  apply optimaOfCertificate 9 17 33 4 3 2 [4, 9, 12, 16, 18, 22, 26, 29]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both10 : IsThreshold 10 20 ∧ IsMinDiameter 19 29 38 := by
  apply optimaOfCertificate 10 20 38 4 4 2 [4, 9, 14, 17, 21, 23, 27, 31, 34]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both11 : IsThreshold 11 24 ∧ IsMinDiameter 23 34 44 := by
  apply optimaOfCertificate 11 24 44 5 1 6 [4, 7, 12, 16, 21, 23, 28, 32, 35, 39]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both12 : IsThreshold 12 28 ∧ IsMinDiameter 27 39 50 := by
  apply optimaOfCertificate 12 28 50 5 2 6 [4, 7, 12, 16, 21, 23, 28, 32, 35, 39, 45]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both13 : IsThreshold 13 32 ∧ IsMinDiameter 31 44 56 := by
  apply optimaOfCertificate 13 32 56 5 3 6 [4, 7, 12, 16, 21, 23, 28, 32, 35, 39, 45, 51]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both14 : IsThreshold 14 36 ∧ IsMinDiameter 35 49 62 := by
  apply optimaOfCertificate 14 36 62 5 4 6 [4, 7, 12, 16, 21, 23, 28, 32, 35, 39, 45, 51, 57]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both15 : IsThreshold 15 40 ∧ IsMinDiameter 39 54 68 := by
  apply optimaOfCertificate 15 40 68 5 5 3 [5, 11, 17, 23, 28, 31, 36, 40, 45, 47, 52, 56, 59, 63]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both16 : IsThreshold 16 45 ∧ IsMinDiameter 44 60 75 := by
  apply optimaOfCertificate 16 45 75 6 1 6 [5, 9, 14, 17, 22, 27, 31, 38, 42, 48, 51, 57, 62, 68, 70]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both17 : IsThreshold 17 50 ∧ IsMinDiameter 49 66 82 := by
  apply optimaOfCertificate 17 50 82 6 2 6 [5, 9, 14, 17, 22, 27, 31, 38, 45, 49, 55, 58, 64, 69, 75, 77]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both18 : IsThreshold 18 55 ∧ IsMinDiameter 54 72 89 := by
  apply optimaOfCertificate 18 55 89 6 3 6 [5, 9, 14, 17, 22, 27, 31, 38, 45, 52, 56, 62, 65, 71, 76, 82, 84]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both19 : IsThreshold 19 60 ∧ IsMinDiameter 59 78 96 := by
  apply optimaOfCertificate 19 60 96 6 4 6 [5, 9, 14, 17, 22, 27, 31, 38, 45, 52, 59, 63, 69, 72, 78, 83, 89, 91]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both20 : IsThreshold 20 65 ∧ IsMinDiameter 64 84 103 := by
  apply optimaOfCertificate 20 65 103 6 5 3 [6, 13, 20, 27, 31, 37, 40, 46, 51, 57, 59, 65, 71, 75, 80, 83, 88, 93, 97]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both21 : IsThreshold 21 70 ∧ IsMinDiameter 69 90 110 := by
  apply optimaOfCertificate 21 70 110 6 6 3 [6, 13, 20, 27, 34, 38, 44, 47, 53, 58, 64, 66, 72, 78, 82, 87, 90, 95, 100, 104]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both22 : IsThreshold 22 76 ∧ IsMinDiameter 75 97 118 := by
  apply optimaOfCertificate 22 76 118 7 1 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both23 : IsThreshold 23 82 ∧ IsMinDiameter 81 104 126 := by
  apply optimaOfCertificate 23 82 126 7 2 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111, 119]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both24 : IsThreshold 24 88 ∧ IsMinDiameter 87 111 134 := by
  apply optimaOfCertificate 24 88 134 7 3 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111, 119, 127]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both25 : IsThreshold 25 94 ∧ IsMinDiameter 93 118 142 := by
  apply optimaOfCertificate 25 94 142 7 4 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111, 119, 127, 135]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both26 : IsThreshold 26 100 ∧ IsMinDiameter 99 125 150 := by
  apply optimaOfCertificate 26 100 150 7 5 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111, 119, 127, 135, 143]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both27 : IsThreshold 27 106 ∧ IsMinDiameter 105 132 158 := by
  apply optimaOfCertificate 27 106 158 7 6 5 [6, 10, 17, 22, 29, 32, 39, 45, 52, 54, 61, 67, 71, 77, 82, 88, 91, 97, 102, 106, 111, 119, 127, 135, 143, 151]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both28 : IsThreshold 28 112 ∧ IsMinDiameter 111 139 166 := by
  apply optimaOfCertificate 28 112 166 7 7 4 [7, 15, 23, 31, 39, 47, 54, 58, 65, 70, 77, 80, 87, 93, 100, 102, 109, 115, 119, 125, 130, 136, 139, 145, 150, 154, 159]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both29 : IsThreshold 29 119 ∧ IsMinDiameter 118 147 175 := by
  apply optimaOfCertificate 29 119 175 8 1 6 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 106, 114, 118, 126, 132, 140, 143, 151, 158, 166, 168]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both30 : IsThreshold 30 126 ∧ IsMinDiameter 125 155 184 := by
  apply optimaOfCertificate 30 126 184 8 2 6 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 115, 123, 127, 135, 141, 149, 152, 160, 167, 175, 177]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both31 : IsThreshold 31 133 ∧ IsMinDiameter 132 163 193 := by
  apply optimaOfCertificate 31 133 193 8 3 6 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 124, 132, 136, 144, 150, 158, 161, 169, 176, 184, 186]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

theorem both32 : IsThreshold 32 140 ∧ IsMinDiameter 139 171 202 := by
  apply optimaOfCertificate 32 140 202 8 4 6 [7, 12, 19, 23, 30, 36, 43, 46, 53, 60, 65, 71, 75, 81, 87, 92, 101, 110, 119, 128, 133, 141, 145, 153, 159, 167, 170, 178, 185, 193, 195]
  · decide
  · decide
  · decide
  · decide
  · apply realizesCertificateWord <;> decide +kernel
  · apply realizesCertificateWord <;> decide +kernel

#print axioms both32

end Golomb
