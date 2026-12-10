import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide

-- Real dependency core, transported to dense variable numbering.
def compactCNF : CNF Nat := [
  [(42, true), (1, true)],
  [(43, true), (4, true)],
  [(44, true), (7, true)],
  [(45, true), (26, true)],
  [(46, true), (27, true)],
  [(47, true), (28, true)],
  [(48, true), (29, true)],
  [(49, true), (30, true)],
  [(50, true), (31, true)],
  [(51, true), (32, true)],
  [(52, true), (33, true)],
  [(53, true), (22, true)],
  [(54, true), (23, true)],
  [(55, true), (24, true)],
  [(56, true), (25, true)],
  [(57, true), (0, true)],
  [(58, true), (2, true)],
  [(59, true), (6, true)],
  [(60, true), (9, true)],
  [(61, true), (10, true)],
  [(62, true), (11, true)],
  [(63, true), (12, true)],
  [(64, true), (13, true)],
  [(65, true), (38, true)],
  [(66, true), (39, true)],
  [(67, true), (40, true)],
  [(68, true), (17, true)],
  [(69, true), (18, true)],
  [(70, true), (19, true)],
  [(71, true), (41, true)],
  [(72, false), (21, true), (8, true), (42, false), (43, false), (44, false), (45, false), (46, false), (47, false), (48, false), (49, false), (50, false), (51, false), (52, false), (53, false), (54, false), (55, false), (56, false), (57, false), (58, false), (59, false), (60, false), (61, false), (62, false), (63, false), (64, false), (65, false), (66, false), (67, false), (68, false), (69, false), (70, false), (71, false)],
  [(72, true)],
  [(73, false), (25, false), (20, false)],
  [(73, true)],
  [(74, false), (41, false), (37, false)],
  [(74, true)],
  [(75, true), (14, false)],
  [(76, false), (75, false), (15, false)],
  [(77, true), (76, true)],
  [(78, false), (77, false), (16, false)],
  [(79, true), (78, true)],
  [(80, true), (79, false)],
  [(81, true), (80, false)],
  [(82, true), (81, false)],
  [(83, false), (82, false), (20, false)],
  [(84, true), (83, true)],
  [(85, false), (84, false), (3, false)],
  [(86, true), (85, true)],
  [(87, true), (86, false)],
  [(88, true), (87, false)],
  [(89, true), (88, false)],
  [(90, true), (89, false)],
  [(91, true), (90, false)],
  [(92, true), (91, false)],
  [(93, true), (92, false)],
  [(94, true), (93, false)],
  [(95, true), (94, false)],
  [(96, true), (95, false)],
  [(97, true), (96, false)],
  [(98, true), (97, false)],
  [(99, false), (97, false), (22, false)],
  [(100, true), (99, true)],
  [(101, true), (98, false)],
  [(102, false), (98, false), (23, false)],
  [(103, true), (100, false)],
  [(103, true), (102, true)],
  [(104, false), (101, false), (24, false)],
  [(105, true), (103, false)],
  [(105, true), (104, true)],
  [(106, true), (105, false)],
  [(107, true), (106, false)],
  [(107, false)],
  [(108, true), (34, false)],
  [(109, false), (108, false), (35, false)],
  [(110, true), (109, true)],
  [(111, false), (110, false), (36, false)],
  [(112, true), (111, true)],
  [(113, false), (112, false), (37, false)],
  [(114, true), (113, true)],
  [(115, false), (114, false), (5, false)],
  [(116, true), (115, true)],
  [(117, true), (116, false)],
  [(118, true), (117, false)],
  [(119, true), (118, false)],
  [(120, true), (119, false)],
  [(121, true), (120, false)],
  [(122, true), (121, false)],
  [(123, true), (122, false)],
  [(124, true), (123, false)],
  [(125, true), (124, false)],
  [(126, false), (124, false), (38, false)],
  [(127, true), (126, true)],
  [(128, true), (125, false)],
  [(129, false), (125, false), (39, false)],
  [(130, true), (127, false)],
  [(130, true), (129, true)],
  [(131, false), (128, false), (40, false)],
  [(132, true), (130, false)],
  [(132, true), (131, true)],
  [(133, true), (132, false)],
  [(134, true), (133, false)],
  [(135, true), (134, false)],
  [(136, true), (135, false)],
  [(137, true), (136, false)],
  [(137, false)],
  [(0, false)],
  [(3, true)],
  [(1, false)],
  [(5, true)],
  [(2, false)],
  [(4, false)],
  [(6, false)],
  [(7, false)],
  [(21, false)],
  [(8, false)],
  [(9, false)],
  [(26, false)],
  [(10, false)],
  [(27, false)],
  [(11, false)],
  [(28, false)],
  [(12, false)],
  [(29, false)],
  [(13, false)],
  [(30, false)],
  [(14, true)],
  [(31, false)],
  [(15, true)],
  [(32, false)],
  [(16, true)],
  [(33, false)],
  [(17, false)],
  [(34, true)],
  [(18, false)],
  [(35, true)],
  [(19, false)],
  [(36, true)],
  [(20, true)],
  [(37, true)]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directOrder17Core : compactCNF.Unsat := by
  intro a
  cases hs : compactCNF.eval a with
  | false => rfl
  | true =>
    exfalso
    have hcl : ∀ c ∈ compactCNF, CNF.Clause.eval a c = true :=
      List.all_eq_true.mp hs
    have h0 := hcl [(72, true)] (by decide)
    have u0 : a 72 = true := by
      simpa [CNF.Clause.eval] using h0
    have h1 := hcl [(73, true)] (by decide)
    have u1 : a 73 = true := by
      simpa [CNF.Clause.eval] using h1
    have h2 := hcl [(74, true)] (by decide)
    have u2 : a 74 = true := by
      simpa [CNF.Clause.eval] using h2
    have h3 := hcl [(107, false)] (by decide)
    have u3 : a 107 = false := by
      simpa [CNF.Clause.eval] using h3
    have h4 := hcl [(137, false)] (by decide)
    have u4 : a 137 = false := by
      simpa [CNF.Clause.eval] using h4
    have h5 := hcl [(0, false)] (by decide)
    have u5 : a 0 = false := by
      simpa [CNF.Clause.eval] using h5
    have h6 := hcl [(3, true)] (by decide)
    have u6 : a 3 = true := by
      simpa [CNF.Clause.eval] using h6
    have h7 := hcl [(1, false)] (by decide)
    have u7 : a 1 = false := by
      simpa [CNF.Clause.eval] using h7
    have h8 := hcl [(5, true)] (by decide)
    have u8 : a 5 = true := by
      simpa [CNF.Clause.eval] using h8
    have h9 := hcl [(2, false)] (by decide)
    have u9 : a 2 = false := by
      simpa [CNF.Clause.eval] using h9
    have h10 := hcl [(4, false)] (by decide)
    have u10 : a 4 = false := by
      simpa [CNF.Clause.eval] using h10
    have h11 := hcl [(6, false)] (by decide)
    have u11 : a 6 = false := by
      simpa [CNF.Clause.eval] using h11
    have h12 := hcl [(7, false)] (by decide)
    have u12 : a 7 = false := by
      simpa [CNF.Clause.eval] using h12
    have h13 := hcl [(21, false)] (by decide)
    have u13 : a 21 = false := by
      simpa [CNF.Clause.eval] using h13
    have h14 := hcl [(8, false)] (by decide)
    have u14 : a 8 = false := by
      simpa [CNF.Clause.eval] using h14
    have h15 := hcl [(9, false)] (by decide)
    have u15 : a 9 = false := by
      simpa [CNF.Clause.eval] using h15
    have h16 := hcl [(26, false)] (by decide)
    have u16 : a 26 = false := by
      simpa [CNF.Clause.eval] using h16
    have h17 := hcl [(10, false)] (by decide)
    have u17 : a 10 = false := by
      simpa [CNF.Clause.eval] using h17
    have h18 := hcl [(27, false)] (by decide)
    have u18 : a 27 = false := by
      simpa [CNF.Clause.eval] using h18
    have h19 := hcl [(11, false)] (by decide)
    have u19 : a 11 = false := by
      simpa [CNF.Clause.eval] using h19
    have h20 := hcl [(28, false)] (by decide)
    have u20 : a 28 = false := by
      simpa [CNF.Clause.eval] using h20
    have h21 := hcl [(12, false)] (by decide)
    have u21 : a 12 = false := by
      simpa [CNF.Clause.eval] using h21
    have h22 := hcl [(29, false)] (by decide)
    have u22 : a 29 = false := by
      simpa [CNF.Clause.eval] using h22
    have h23 := hcl [(13, false)] (by decide)
    have u23 : a 13 = false := by
      simpa [CNF.Clause.eval] using h23
    have h24 := hcl [(30, false)] (by decide)
    have u24 : a 30 = false := by
      simpa [CNF.Clause.eval] using h24
    have h25 := hcl [(14, true)] (by decide)
    have u25 : a 14 = true := by
      simpa [CNF.Clause.eval] using h25
    have h26 := hcl [(31, false)] (by decide)
    have u26 : a 31 = false := by
      simpa [CNF.Clause.eval] using h26
    have h27 := hcl [(15, true)] (by decide)
    have u27 : a 15 = true := by
      simpa [CNF.Clause.eval] using h27
    have h28 := hcl [(32, false)] (by decide)
    have u28 : a 32 = false := by
      simpa [CNF.Clause.eval] using h28
    have h29 := hcl [(16, true)] (by decide)
    have u29 : a 16 = true := by
      simpa [CNF.Clause.eval] using h29
    have h30 := hcl [(33, false)] (by decide)
    have u30 : a 33 = false := by
      simpa [CNF.Clause.eval] using h30
    have h31 := hcl [(17, false)] (by decide)
    have u31 : a 17 = false := by
      simpa [CNF.Clause.eval] using h31
    have h32 := hcl [(34, true)] (by decide)
    have u32 : a 34 = true := by
      simpa [CNF.Clause.eval] using h32
    have h33 := hcl [(18, false)] (by decide)
    have u33 : a 18 = false := by
      simpa [CNF.Clause.eval] using h33
    have h34 := hcl [(35, true)] (by decide)
    have u34 : a 35 = true := by
      simpa [CNF.Clause.eval] using h34
    have h35 := hcl [(19, false)] (by decide)
    have u35 : a 19 = false := by
      simpa [CNF.Clause.eval] using h35
    have h36 := hcl [(36, true)] (by decide)
    have u36 : a 36 = true := by
      simpa [CNF.Clause.eval] using h36
    have h37 := hcl [(20, true)] (by decide)
    have u37 : a 20 = true := by
      simpa [CNF.Clause.eval] using h37
    have h38 := hcl [(37, true)] (by decide)
    have u38 : a 37 = true := by
      simpa [CNF.Clause.eval] using h38
    have h39 := hcl [(107, true), (106, false)] (by decide)
    have u39 : a 106 = false := by
      simpa [CNF.Clause.eval, u3] using h39
    have h40 := hcl [(137, true), (136, false)] (by decide)
    have u40 : a 136 = false := by
      simpa [CNF.Clause.eval, u4] using h40
    have h41 := hcl [(57, true), (0, true)] (by decide)
    have u41 : a 57 = true := by
      simpa [CNF.Clause.eval, u5] using h41
    have h42 := hcl [(42, true), (1, true)] (by decide)
    have u42 : a 42 = true := by
      simpa [CNF.Clause.eval, u7] using h42
    have h43 := hcl [(58, true), (2, true)] (by decide)
    have u43 : a 58 = true := by
      simpa [CNF.Clause.eval, u9] using h43
    have h44 := hcl [(43, true), (4, true)] (by decide)
    have u44 : a 43 = true := by
      simpa [CNF.Clause.eval, u10] using h44
    have h45 := hcl [(59, true), (6, true)] (by decide)
    have u45 : a 59 = true := by
      simpa [CNF.Clause.eval, u11] using h45
    have h46 := hcl [(44, true), (7, true)] (by decide)
    have u46 : a 44 = true := by
      simpa [CNF.Clause.eval, u12] using h46
    have h47 := hcl [(60, true), (9, true)] (by decide)
    have u47 : a 60 = true := by
      simpa [CNF.Clause.eval, u15] using h47
    have h48 := hcl [(45, true), (26, true)] (by decide)
    have u48 : a 45 = true := by
      simpa [CNF.Clause.eval, u16] using h48
    have h49 := hcl [(61, true), (10, true)] (by decide)
    have u49 : a 61 = true := by
      simpa [CNF.Clause.eval, u17] using h49
    have h50 := hcl [(46, true), (27, true)] (by decide)
    have u50 : a 46 = true := by
      simpa [CNF.Clause.eval, u18] using h50
    have h51 := hcl [(62, true), (11, true)] (by decide)
    have u51 : a 62 = true := by
      simpa [CNF.Clause.eval, u19] using h51
    have h52 := hcl [(47, true), (28, true)] (by decide)
    have u52 : a 47 = true := by
      simpa [CNF.Clause.eval, u20] using h52
    have h53 := hcl [(63, true), (12, true)] (by decide)
    have u53 : a 63 = true := by
      simpa [CNF.Clause.eval, u21] using h53
    have h54 := hcl [(48, true), (29, true)] (by decide)
    have u54 : a 48 = true := by
      simpa [CNF.Clause.eval, u22] using h54
    have h55 := hcl [(64, true), (13, true)] (by decide)
    have u55 : a 64 = true := by
      simpa [CNF.Clause.eval, u23] using h55
    have h56 := hcl [(49, true), (30, true)] (by decide)
    have u56 : a 49 = true := by
      simpa [CNF.Clause.eval, u24] using h56
    have h57 := hcl [(75, true), (14, false)] (by decide)
    have u57 : a 75 = true := by
      simpa [CNF.Clause.eval, u25] using h57
    have h58 := hcl [(50, true), (31, true)] (by decide)
    have u58 : a 50 = true := by
      simpa [CNF.Clause.eval, u26] using h58
    have h59 := hcl [(51, true), (32, true)] (by decide)
    have u59 : a 51 = true := by
      simpa [CNF.Clause.eval, u28] using h59
    have h60 := hcl [(52, true), (33, true)] (by decide)
    have u60 : a 52 = true := by
      simpa [CNF.Clause.eval, u30] using h60
    have h61 := hcl [(68, true), (17, true)] (by decide)
    have u61 : a 68 = true := by
      simpa [CNF.Clause.eval, u31] using h61
    have h62 := hcl [(108, true), (34, false)] (by decide)
    have u62 : a 108 = true := by
      simpa [CNF.Clause.eval, u32] using h62
    have h63 := hcl [(69, true), (18, true)] (by decide)
    have u63 : a 69 = true := by
      simpa [CNF.Clause.eval, u33] using h63
    have h64 := hcl [(70, true), (19, true)] (by decide)
    have u64 : a 70 = true := by
      simpa [CNF.Clause.eval, u35] using h64
    have h65 := hcl [(73, false), (25, false), (20, false)] (by decide)
    have u65 : a 25 = false := by
      simpa [CNF.Clause.eval, u1, u37] using h65
    have h66 := hcl [(74, false), (41, false), (37, false)] (by decide)
    have u66 : a 41 = false := by
      simpa [CNF.Clause.eval, u2, u38] using h66
    have h67 := hcl [(106, true), (105, false)] (by decide)
    have u67 : a 105 = false := by
      simpa [CNF.Clause.eval, u39] using h67
    have h68 := hcl [(136, true), (135, false)] (by decide)
    have u68 : a 135 = false := by
      simpa [CNF.Clause.eval, u40] using h68
    have h69 := hcl [(76, false), (75, false), (15, false)] (by decide)
    have u69 : a 76 = false := by
      simpa [CNF.Clause.eval, u57, u27] using h69
    have h70 := hcl [(109, false), (108, false), (35, false)] (by decide)
    have u70 : a 109 = false := by
      simpa [CNF.Clause.eval, u62, u34] using h70
    have h71 := hcl [(56, true), (25, true)] (by decide)
    have u71 : a 56 = true := by
      simpa [CNF.Clause.eval, u65] using h71
    have h72 := hcl [(71, true), (41, true)] (by decide)
    have u72 : a 71 = true := by
      simpa [CNF.Clause.eval, u66] using h72
    have h73 := hcl [(105, true), (103, false)] (by decide)
    have u73 : a 103 = false := by
      simpa [CNF.Clause.eval, u67] using h73
    have h74 := hcl [(105, true), (104, true)] (by decide)
    have u74 : a 104 = true := by
      simpa [CNF.Clause.eval, u67] using h74
    have h75 := hcl [(135, true), (134, false)] (by decide)
    have u75 : a 134 = false := by
      simpa [CNF.Clause.eval, u68] using h75
    have h76 := hcl [(77, true), (76, true)] (by decide)
    have u76 : a 77 = true := by
      simpa [CNF.Clause.eval, u69] using h76
    have h77 := hcl [(110, true), (109, true)] (by decide)
    have u77 : a 110 = true := by
      simpa [CNF.Clause.eval, u70] using h77
    have h78 := hcl [(103, true), (100, false)] (by decide)
    have u78 : a 100 = false := by
      simpa [CNF.Clause.eval, u73] using h78
    have h79 := hcl [(103, true), (102, true)] (by decide)
    have u79 : a 102 = true := by
      simpa [CNF.Clause.eval, u73] using h79
    have h80 := hcl [(134, true), (133, false)] (by decide)
    have u80 : a 133 = false := by
      simpa [CNF.Clause.eval, u75] using h80
    have h81 := hcl [(78, false), (77, false), (16, false)] (by decide)
    have u81 : a 78 = false := by
      simpa [CNF.Clause.eval, u76, u29] using h81
    have h82 := hcl [(111, false), (110, false), (36, false)] (by decide)
    have u82 : a 111 = false := by
      simpa [CNF.Clause.eval, u77, u36] using h82
    have h83 := hcl [(100, true), (99, true)] (by decide)
    have u83 : a 99 = true := by
      simpa [CNF.Clause.eval, u78] using h83
    have h84 := hcl [(133, true), (132, false)] (by decide)
    have u84 : a 132 = false := by
      simpa [CNF.Clause.eval, u80] using h84
    have h85 := hcl [(79, true), (78, true)] (by decide)
    have u85 : a 79 = true := by
      simpa [CNF.Clause.eval, u81] using h85
    have h86 := hcl [(112, true), (111, true)] (by decide)
    have u86 : a 112 = true := by
      simpa [CNF.Clause.eval, u82] using h86
    have h87 := hcl [(132, true), (130, false)] (by decide)
    have u87 : a 130 = false := by
      simpa [CNF.Clause.eval, u84] using h87
    have h88 := hcl [(132, true), (131, true)] (by decide)
    have u88 : a 131 = true := by
      simpa [CNF.Clause.eval, u84] using h88
    have h89 := hcl [(80, true), (79, false)] (by decide)
    have u89 : a 80 = true := by
      simpa [CNF.Clause.eval, u85] using h89
    have h90 := hcl [(113, false), (112, false), (37, false)] (by decide)
    have u90 : a 113 = false := by
      simpa [CNF.Clause.eval, u86, u38] using h90
    have h91 := hcl [(130, true), (127, false)] (by decide)
    have u91 : a 127 = false := by
      simpa [CNF.Clause.eval, u87] using h91
    have h92 := hcl [(130, true), (129, true)] (by decide)
    have u92 : a 129 = true := by
      simpa [CNF.Clause.eval, u87] using h92
    have h93 := hcl [(81, true), (80, false)] (by decide)
    have u93 : a 81 = true := by
      simpa [CNF.Clause.eval, u89] using h93
    have h94 := hcl [(114, true), (113, true)] (by decide)
    have u94 : a 114 = true := by
      simpa [CNF.Clause.eval, u90] using h94
    have h95 := hcl [(127, true), (126, true)] (by decide)
    have u95 : a 126 = true := by
      simpa [CNF.Clause.eval, u91] using h95
    have h96 := hcl [(82, true), (81, false)] (by decide)
    have u96 : a 82 = true := by
      simpa [CNF.Clause.eval, u93] using h96
    have h97 := hcl [(115, false), (114, false), (5, false)] (by decide)
    have u97 : a 115 = false := by
      simpa [CNF.Clause.eval, u94, u8] using h97
    have h98 := hcl [(83, false), (82, false), (20, false)] (by decide)
    have u98 : a 83 = false := by
      simpa [CNF.Clause.eval, u96, u37] using h98
    have h99 := hcl [(116, true), (115, true)] (by decide)
    have u99 : a 116 = true := by
      simpa [CNF.Clause.eval, u97] using h99
    have h100 := hcl [(84, true), (83, true)] (by decide)
    have u100 : a 84 = true := by
      simpa [CNF.Clause.eval, u98] using h100
    have h101 := hcl [(117, true), (116, false)] (by decide)
    have u101 : a 117 = true := by
      simpa [CNF.Clause.eval, u99] using h101
    have h102 := hcl [(85, false), (84, false), (3, false)] (by decide)
    have u102 : a 85 = false := by
      simpa [CNF.Clause.eval, u100, u6] using h102
    have h103 := hcl [(118, true), (117, false)] (by decide)
    have u103 : a 118 = true := by
      simpa [CNF.Clause.eval, u101] using h103
    have h104 := hcl [(86, true), (85, true)] (by decide)
    have u104 : a 86 = true := by
      simpa [CNF.Clause.eval, u102] using h104
    have h105 := hcl [(119, true), (118, false)] (by decide)
    have u105 : a 119 = true := by
      simpa [CNF.Clause.eval, u103] using h105
    have h106 := hcl [(87, true), (86, false)] (by decide)
    have u106 : a 87 = true := by
      simpa [CNF.Clause.eval, u104] using h106
    have h107 := hcl [(120, true), (119, false)] (by decide)
    have u107 : a 120 = true := by
      simpa [CNF.Clause.eval, u105] using h107
    have h108 := hcl [(88, true), (87, false)] (by decide)
    have u108 : a 88 = true := by
      simpa [CNF.Clause.eval, u106] using h108
    have h109 := hcl [(121, true), (120, false)] (by decide)
    have u109 : a 121 = true := by
      simpa [CNF.Clause.eval, u107] using h109
    have h110 := hcl [(89, true), (88, false)] (by decide)
    have u110 : a 89 = true := by
      simpa [CNF.Clause.eval, u108] using h110
    have h111 := hcl [(122, true), (121, false)] (by decide)
    have u111 : a 122 = true := by
      simpa [CNF.Clause.eval, u109] using h111
    have h112 := hcl [(90, true), (89, false)] (by decide)
    have u112 : a 90 = true := by
      simpa [CNF.Clause.eval, u110] using h112
    have h113 := hcl [(123, true), (122, false)] (by decide)
    have u113 : a 123 = true := by
      simpa [CNF.Clause.eval, u111] using h113
    have h114 := hcl [(91, true), (90, false)] (by decide)
    have u114 : a 91 = true := by
      simpa [CNF.Clause.eval, u112] using h114
    have h115 := hcl [(124, true), (123, false)] (by decide)
    have u115 : a 124 = true := by
      simpa [CNF.Clause.eval, u113] using h115
    have h116 := hcl [(92, true), (91, false)] (by decide)
    have u116 : a 92 = true := by
      simpa [CNF.Clause.eval, u114] using h116
    have h117 := hcl [(125, true), (124, false)] (by decide)
    have u117 : a 125 = true := by
      simpa [CNF.Clause.eval, u115] using h117
    have h118 := hcl [(126, false), (124, false), (38, false)] (by decide)
    have u118 : a 38 = false := by
      simpa [CNF.Clause.eval, u95, u115] using h118
    have h119 := hcl [(93, true), (92, false)] (by decide)
    have u119 : a 93 = true := by
      simpa [CNF.Clause.eval, u116] using h119
    have h120 := hcl [(128, true), (125, false)] (by decide)
    have u120 : a 128 = true := by
      simpa [CNF.Clause.eval, u117] using h120
    have h121 := hcl [(129, false), (125, false), (39, false)] (by decide)
    have u121 : a 39 = false := by
      simpa [CNF.Clause.eval, u92, u117] using h121
    have h122 := hcl [(65, true), (38, true)] (by decide)
    have u122 : a 65 = true := by
      simpa [CNF.Clause.eval, u118] using h122
    have h123 := hcl [(94, true), (93, false)] (by decide)
    have u123 : a 94 = true := by
      simpa [CNF.Clause.eval, u119] using h123
    have h124 := hcl [(131, false), (128, false), (40, false)] (by decide)
    have u124 : a 40 = false := by
      simpa [CNF.Clause.eval, u88, u120] using h124
    have h125 := hcl [(66, true), (39, true)] (by decide)
    have u125 : a 66 = true := by
      simpa [CNF.Clause.eval, u121] using h125
    have h126 := hcl [(95, true), (94, false)] (by decide)
    have u126 : a 95 = true := by
      simpa [CNF.Clause.eval, u123] using h126
    have h127 := hcl [(67, true), (40, true)] (by decide)
    have u127 : a 67 = true := by
      simpa [CNF.Clause.eval, u124] using h127
    have h128 := hcl [(96, true), (95, false)] (by decide)
    have u128 : a 96 = true := by
      simpa [CNF.Clause.eval, u126] using h128
    have h129 := hcl [(97, true), (96, false)] (by decide)
    have u129 : a 97 = true := by
      simpa [CNF.Clause.eval, u128] using h129
    have h130 := hcl [(98, true), (97, false)] (by decide)
    have u130 : a 98 = true := by
      simpa [CNF.Clause.eval, u129] using h130
    have h131 := hcl [(99, false), (97, false), (22, false)] (by decide)
    have u131 : a 22 = false := by
      simpa [CNF.Clause.eval, u83, u129] using h131
    have h132 := hcl [(101, true), (98, false)] (by decide)
    have u132 : a 101 = true := by
      simpa [CNF.Clause.eval, u130] using h132
    have h133 := hcl [(102, false), (98, false), (23, false)] (by decide)
    have u133 : a 23 = false := by
      simpa [CNF.Clause.eval, u79, u130] using h133
    have h134 := hcl [(53, true), (22, true)] (by decide)
    have u134 : a 53 = true := by
      simpa [CNF.Clause.eval, u131] using h134
    have h135 := hcl [(104, false), (101, false), (24, false)] (by decide)
    have u135 : a 24 = false := by
      simpa [CNF.Clause.eval, u74, u132] using h135
    have h136 := hcl [(54, true), (23, true)] (by decide)
    have u136 : a 54 = true := by
      simpa [CNF.Clause.eval, u133] using h136
    have h137 := hcl [(55, true), (24, true)] (by decide)
    have u137 : a 55 = true := by
      simpa [CNF.Clause.eval, u135] using h137
    have h138 := hcl [(72, false), (21, true), (8, true), (42, false), (43, false), (44, false), (45, false), (46, false), (47, false), (48, false), (49, false), (50, false), (51, false), (52, false), (53, false), (54, false), (55, false), (56, false), (57, false), (58, false), (59, false), (60, false), (61, false), (62, false), (63, false), (64, false), (65, false), (66, false), (67, false), (68, false), (69, false), (70, false), (71, false)] (by decide)
    simp [CNF.Clause.eval, u0, u13, u14, u42, u44, u46, u48, u50, u52, u54, u56, u58, u59, u60, u134, u136, u137, u71, u41, u43, u45, u47, u49, u51, u53, u55, u122, u125, u127, u61, u63, u64, u72] at h138

#print axioms directOrder17Core
