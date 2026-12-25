import T21.ClassOpen
import T21.GenC00T
import T21.GenC10T
import T21.GenC20T
import T21.GenC30T
import T21.GenC01T
import T21.GenC11T
import T21.GenC21T
import T21.GenC31T
import T21.GenC32T

/-! # The 130 hulls that the nine-label tables leave

The hulls `F<k>` are sorted by the least energy. Every hull is an open fact `h<k>`: it is a row of the list `FL` or
impossible. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T21.Left
open T21.Gen
/-- class 10, hull 108, least energy U + -0.0000 (numerical) -/
noncomputable def F0 : ℕ := hullAt Gen.C10.HH 108
/-- class 00, hull 16, least energy U + 0.0002 (numerical) -/
noncomputable def F1 : ℕ := hullAt Gen.C00.HH 16
/-- class 10, hull 94, least energy U + 0.0015 (numerical) -/
noncomputable def F2 : ℕ := hullAt Gen.C10.HH 94
/-- class 00, hull 13, least energy U + 0.0135 (numerical) -/
noncomputable def F3 : ℕ := hullAt Gen.C00.HH 13
/-- class 10, hull 99, least energy U + 0.0144 (numerical) -/
noncomputable def F4 : ℕ := hullAt Gen.C10.HH 99
/-- class 00, hull 12, least energy U + 0.0156 (numerical) -/
noncomputable def F5 : ℕ := hullAt Gen.C00.HH 12
/-- class 00, hull 7, least energy U + 0.0174 (numerical) -/
noncomputable def F6 : ℕ := hullAt Gen.C00.HH 7
/-- class 10, hull 91, least energy U + 0.0175 (numerical) -/
noncomputable def F7 : ℕ := hullAt Gen.C10.HH 91
/-- class 00, hull 8, least energy U + 0.0181 (numerical) -/
noncomputable def F8 : ℕ := hullAt Gen.C00.HH 8
/-- class 00, hull 15, least energy U + 0.0189 (numerical) -/
noncomputable def F9 : ℕ := hullAt Gen.C00.HH 15
/-- class 10, hull 87, least energy U + 0.0194 (numerical) -/
noncomputable def F10 : ℕ := hullAt Gen.C10.HH 87
/-- class 10, hull 95, least energy U + 0.0202 (numerical) -/
noncomputable def F11 : ℕ := hullAt Gen.C10.HH 95
/-- class 20, hull 324, least energy U + 0.0202 (numerical) -/
noncomputable def F12 : ℕ := hullAt Gen.C20.HB1 68
/-- class 20, hull 332, least energy U + 0.0205 (numerical) -/
noncomputable def F13 : ℕ := hullAt Gen.C20.HB1 76
/-- class 30, hull 435, least energy U + 0.0240 (numerical) -/
noncomputable def F14 : ℕ := hullAt Gen.C30.HB1 179
/-- class 10, hull 104, least energy U + 0.0270 (numerical) -/
noncomputable def F15 : ℕ := hullAt Gen.C10.HH 104
/-- class 21, hull 3095, least energy U + 0.0286 (numerical) -/
noncomputable def F16 : ℕ := hullAt Gen.C21.HB12 23
/-- class 10, hull 101, least energy U + 0.0322 (numerical) -/
noncomputable def F17 : ℕ := hullAt Gen.C10.HH 101
/-- class 21, hull 3097, least energy U + 0.0362 (numerical) -/
noncomputable def F18 : ℕ := hullAt Gen.C21.HB12 25
/-- class 10, hull 85, least energy U + 0.0394 (numerical) -/
noncomputable def F19 : ℕ := hullAt Gen.C10.HH 85
/-- class 20, hull 325, least energy U + 0.0423 (numerical) -/
noncomputable def F20 : ℕ := hullAt Gen.C20.HB1 69
/-- class 10, hull 86, least energy U + 0.0423 (numerical) -/
noncomputable def F21 : ℕ := hullAt Gen.C10.HH 86
/-- class 10, hull 97, least energy U + 0.0429 (numerical) -/
noncomputable def F22 : ℕ := hullAt Gen.C10.HH 97
/-- class 20, hull 326, least energy U + 0.0437 (numerical) -/
noncomputable def F23 : ℕ := hullAt Gen.C20.HB1 70
/-- class 21, hull 3096, least energy U + 0.0445 (numerical) -/
noncomputable def F24 : ℕ := hullAt Gen.C21.HB12 24
/-- class 00, hull 14, least energy U + 0.0449 (numerical) -/
noncomputable def F25 : ℕ := hullAt Gen.C00.HH 14
/-- class 20, hull 333, least energy U + 0.0449 (numerical) -/
noncomputable def F26 : ℕ := hullAt Gen.C20.HB1 77
/-- class 10, hull 103, least energy U + 0.0464 (numerical) -/
noncomputable def F27 : ℕ := hullAt Gen.C10.HH 103
/-- class 00, hull 10, least energy U + 0.0473 (numerical) -/
noncomputable def F28 : ℕ := hullAt Gen.C00.HH 10
/-- class 10, hull 90, least energy U + 0.0484 (numerical) -/
noncomputable def F29 : ℕ := hullAt Gen.C10.HH 90
/-- class 11, hull 584, least energy U + 0.0487 (numerical) -/
noncomputable def F30 : ℕ := hullAt Gen.C11.HB2 72
/-- class 00, hull 9, least energy U + 0.0501 (numerical) -/
noncomputable def F31 : ℕ := hullAt Gen.C00.HH 9
/-- class 11, hull 595, least energy U + 0.0528 (numerical) -/
noncomputable def F32 : ℕ := hullAt Gen.C11.HB2 83
/-- class 11, hull 587, least energy U + 0.0530 (numerical) -/
noncomputable def F33 : ℕ := hullAt Gen.C11.HB2 75
/-- class 00, hull 4, least energy U + 0.0547 (numerical) -/
noncomputable def F34 : ℕ := hullAt Gen.C00.HH 4
/-- class 10, hull 100, least energy U + 0.0548 (numerical) -/
noncomputable def F35 : ℕ := hullAt Gen.C10.HH 100
/-- class 31, hull 6677, least energy U + 0.0554 (numerical) -/
noncomputable def F36 : ℕ := hullAt Gen.C31.HB26 21
/-- class 10, hull 70, least energy U + 0.0567 (numerical) -/
noncomputable def F37 : ℕ := hullAt Gen.C10.HH 70
/-- class 21, hull 3098, least energy U + 0.0622 (numerical) -/
noncomputable def F38 : ℕ := hullAt Gen.C21.HB12 26
/-- class 31, hull 6684, least energy U + 0.0628 (numerical) -/
noncomputable def F39 : ℕ := hullAt Gen.C31.HB26 28
/-- class 20, hull 273, least energy U + 0.0637 (numerical) -/
noncomputable def F40 : ℕ := hullAt Gen.C20.HB1 17
/-- class 01, hull 31, least energy U + 0.0644 (numerical) -/
noncomputable def F41 : ℕ := hullAt Gen.C01.HH 31
/-- class 01, hull 39, least energy U + 0.0644 (numerical) -/
noncomputable def F42 : ℕ := hullAt Gen.C01.HH 39
/-- class 10, hull 88, least energy U + 0.0656 (numerical) -/
noncomputable def F43 : ℕ := hullAt Gen.C10.HH 88
/-- class 11, hull 468, least energy U + 0.0662 (numerical) -/
noncomputable def F44 : ℕ := hullAt Gen.C11.HB1 212
/-- class 11, hull 469, least energy U + 0.0664 (numerical) -/
noncomputable def F45 : ℕ := hullAt Gen.C11.HB1 213
/-- class 10, hull 96, least energy U + 0.0678 (numerical) -/
noncomputable def F46 : ℕ := hullAt Gen.C10.HH 96
/-- class 21, hull 3058, least energy U + 0.0685 (numerical) -/
noncomputable def F47 : ℕ := hullAt Gen.C21.HB11 242
/-- class 21, hull 2955, least energy U + 0.0709 (numerical) -/
noncomputable def F48 : ℕ := hullAt Gen.C21.HB11 139
/-- class 11, hull 516, least energy U + 0.0715 (numerical) -/
noncomputable def F49 : ℕ := hullAt Gen.C11.HB2 4
/-- class 31, hull 6682, least energy U + 0.0717 (numerical) -/
noncomputable def F50 : ℕ := hullAt Gen.C31.HB26 26
/-- class 11, hull 499, least energy U + 0.0720 (numerical) -/
noncomputable def F51 : ℕ := hullAt Gen.C11.HB1 243
/-- class 21, hull 2954, least energy U + 0.0720 (numerical) -/
noncomputable def F52 : ℕ := hullAt Gen.C21.HB11 138
/-- class 10, hull 69, least energy U + 0.0720 (numerical) -/
noncomputable def F53 : ℕ := hullAt Gen.C10.HH 69
/-- class 01, hull 38, least energy U + 0.0723 (numerical) -/
noncomputable def F54 : ℕ := hullAt Gen.C01.HH 38
/-- class 21, hull 2917, least energy U + 0.0723 (numerical) -/
noncomputable def F55 : ℕ := hullAt Gen.C21.HB11 101
/-- class 11, hull 441, least energy U + 0.0723 (numerical) -/
noncomputable def F56 : ℕ := hullAt Gen.C11.HB1 185
/-- class 32, hull 802, least energy U + 0.0735 (numerical) -/
noncomputable def F57 : ℕ := hullAt Gen.C32.HB3 34
/-- class 21, hull 3059, least energy U + 0.0745 (numerical) -/
noncomputable def F58 : ℕ := hullAt Gen.C21.HB11 243
/-- class 01, hull 32, least energy U + 0.0747 (numerical) -/
noncomputable def F59 : ℕ := hullAt Gen.C01.HH 32
/-- class 01, hull 40, least energy U + 0.0751 (numerical) -/
noncomputable def F60 : ℕ := hullAt Gen.C01.HH 40
/-- class 31, hull 6639, least energy U + 0.0760 (numerical) -/
noncomputable def F61 : ℕ := hullAt Gen.C31.HB25 239
/-- class 21, hull 3046, least energy U + 0.0760 (numerical) -/
noncomputable def F62 : ℕ := hullAt Gen.C21.HB11 230
/-- class 11, hull 586, least energy U + 0.0763 (numerical) -/
noncomputable def F63 : ℕ := hullAt Gen.C11.HB2 74
/-- class 11, hull 514, least energy U + 0.0767 (numerical) -/
noncomputable def F64 : ℕ := hullAt Gen.C11.HB2 2
/-- class 01, hull 17, least energy U + 0.0775 (numerical) -/
noncomputable def F65 : ℕ := hullAt Gen.C01.HH 17
/-- class 11, hull 449, least energy U + 0.0778 (numerical) -/
noncomputable def F66 : ℕ := hullAt Gen.C11.HB1 193
/-- class 11, hull 450, least energy U + 0.0779 (numerical) -/
noncomputable def F67 : ℕ := hullAt Gen.C11.HB1 194
/-- class 10, hull 84, least energy U + 0.0781 (numerical) -/
noncomputable def F68 : ℕ := hullAt Gen.C10.HH 84
/-- class 10, hull 78, least energy U + 0.0791 (numerical) -/
noncomputable def F69 : ℕ := hullAt Gen.C10.HH 78
/-- class 10, hull 77, least energy U + 0.0791 (numerical) -/
noncomputable def F70 : ℕ := hullAt Gen.C10.HH 77
/-- class 11, hull 498, least energy U + 0.0806 (numerical) -/
noncomputable def F71 : ℕ := hullAt Gen.C11.HB1 242
/-- class 20, hull 305, least energy U + 0.0808 (numerical) -/
noncomputable def F72 : ℕ := hullAt Gen.C20.HB1 49
/-- class 11, hull 560, least energy U + 0.0811 (numerical) -/
noncomputable def F73 : ℕ := hullAt Gen.C11.HB2 48
/-- class 11, hull 561, least energy U + 0.0815 (numerical) -/
noncomputable def F74 : ℕ := hullAt Gen.C11.HB2 49
/-- class 11, hull 557, least energy U + 0.0817 (numerical) -/
noncomputable def F75 : ℕ := hullAt Gen.C11.HB2 45
/-- class 10, hull 75, least energy U + 0.0825 (numerical) -/
noncomputable def F76 : ℕ := hullAt Gen.C10.HH 75
/-- class 00, hull 11, least energy U + 0.0830 (numerical) -/
noncomputable def F77 : ℕ := hullAt Gen.C00.HH 11
/-- class 20, hull 331, least energy U + 0.0855 (numerical) -/
noncomputable def F78 : ℕ := hullAt Gen.C20.HB1 75
/-- class 31, hull 6680, least energy U + 0.0855 (numerical) -/
noncomputable def F79 : ℕ := hullAt Gen.C31.HB26 24
/-- class 11, hull 580, least energy U + 0.0856 (numerical) -/
noncomputable def F80 : ℕ := hullAt Gen.C11.HB2 68
/-- class 01, hull 29, least energy U + 0.0877 (numerical) -/
noncomputable def F81 : ℕ := hullAt Gen.C01.HH 29
/-- class 21, hull 2913, least energy U + 0.0883 (numerical) -/
noncomputable def F82 : ℕ := hullAt Gen.C21.HB11 97
/-- class 01, hull 35, least energy U + 0.0883 (numerical) -/
noncomputable def F83 : ℕ := hullAt Gen.C01.HH 35
/-- class 20, hull 330, least energy U + 0.0885 (numerical) -/
noncomputable def F84 : ℕ := hullAt Gen.C20.HB1 74
/-- class 10, hull 76, least energy U + 0.0905 (numerical) -/
noncomputable def F85 : ℕ := hullAt Gen.C10.HH 76
/-- class 10, hull 92, least energy U + 0.0908 (numerical) -/
noncomputable def F86 : ℕ := hullAt Gen.C10.HH 92
/-- class 10, hull 48, least energy U + 0.0920 (numerical) -/
noncomputable def F87 : ℕ := hullAt Gen.C10.HH 48
/-- class 20, hull 272, least energy U + 0.0933 (numerical) -/
noncomputable def F88 : ℕ := hullAt Gen.C20.HB1 16
/-- class 01, hull 41, least energy U + 0.0939 (numerical) -/
noncomputable def F89 : ℕ := hullAt Gen.C01.HH 41
/-- class 10, hull 106, least energy U + 0.0945 (numerical) -/
noncomputable def F90 : ℕ := hullAt Gen.C10.HH 106
/-- class 11, hull 600, least energy U + 0.0987 (numerical) -/
noncomputable def F91 : ℕ := hullAt Gen.C11.HB2 88
/-- class 20, hull 316, least energy U + 0.0994 (numerical) -/
noncomputable def F92 : ℕ := hullAt Gen.C20.HB1 60
/-- class 11, hull 467, least energy U + 0.1013 (numerical) -/
noncomputable def F93 : ℕ := hullAt Gen.C11.HB1 211
/-- class 11, hull 500, least energy U + 0.1013 (numerical) -/
noncomputable def F94 : ℕ := hullAt Gen.C11.HB1 244
/-- class 11, hull 489, least energy U + 0.1019 (numerical) -/
noncomputable def F95 : ℕ := hullAt Gen.C11.HB1 233
/-- class 10, hull 67, least energy U + 0.1022 (numerical) -/
noncomputable def F96 : ℕ := hullAt Gen.C10.HH 67
/-- class 11, hull 511, least energy U + 0.1026 (numerical) -/
noncomputable def F97 : ℕ := hullAt Gen.C11.HB1 255
/-- class 20, hull 271, least energy U + 0.1046 (numerical) -/
noncomputable def F98 : ℕ := hullAt Gen.C20.HB1 15
/-- class 20, hull 314, least energy U + 0.1046 (numerical) -/
noncomputable def F99 : ℕ := hullAt Gen.C20.HB1 58
/-- class 21, hull 2940, least energy U + 0.1046 (numerical) -/
noncomputable def F100 : ℕ := hullAt Gen.C21.HB11 124
/-- class 10, hull 98, least energy U + 0.1047 (numerical) -/
noncomputable def F101 : ℕ := hullAt Gen.C10.HH 98
/-- class 01, hull 33, least energy U + 0.1058 (numerical) -/
noncomputable def F102 : ℕ := hullAt Gen.C01.HH 33
/-- class 01, hull 36, least energy U + 0.1058 (numerical) -/
noncomputable def F103 : ℕ := hullAt Gen.C01.HH 36
/-- class 11, hull 444, least energy U + 0.1060 (numerical) -/
noncomputable def F104 : ℕ := hullAt Gen.C11.HB1 188
/-- class 30, hull 425, least energy U + 0.1065 (numerical) -/
noncomputable def F105 : ℕ := hullAt Gen.C30.HB1 169
/-- class 11, hull 598, least energy U + 0.1066 (numerical) -/
noncomputable def F106 : ℕ := hullAt Gen.C11.HB2 86
/-- class 30, hull 431, least energy U + 0.1066 (numerical) -/
noncomputable def F107 : ℕ := hullAt Gen.C30.HB1 175
/-- class 21, hull 3069, least energy U + 0.1090 (numerical) -/
noncomputable def F108 : ℕ := hullAt Gen.C21.HB11 253
/-- class 21, hull 3076, least energy U + 0.1090 (numerical) -/
noncomputable def F109 : ℕ := hullAt Gen.C21.HB12 4
/-- class 21, hull 2951, least energy U + 0.1121 (numerical) -/
noncomputable def F110 : ℕ := hullAt Gen.C21.HB11 135
/-- class 01, hull 16, least energy U + 0.1128 (numerical) -/
noncomputable def F111 : ℕ := hullAt Gen.C01.HH 16
/-- class 11, hull 478, least energy U + 0.1143 (numerical) -/
noncomputable def F112 : ℕ := hullAt Gen.C11.HB1 222
/-- class 01, hull 15, least energy U + 0.1158 (numerical) -/
noncomputable def F113 : ℕ := hullAt Gen.C01.HH 15
/-- class 11, hull 451, least energy U + 0.1165 (numerical) -/
noncomputable def F114 : ℕ := hullAt Gen.C11.HB1 195
/-- class 11, hull 534, least energy U + 0.1176 (numerical) -/
noncomputable def F115 : ℕ := hullAt Gen.C11.HB2 22
/-- class 11, hull 556, least energy U + 0.1188 (numerical) -/
noncomputable def F116 : ℕ := hullAt Gen.C11.HB2 44
/-- class 21, hull 2734, least energy U + 0.1199 (numerical) -/
noncomputable def F117 : ℕ := hullAt Gen.C21.HB10 174
/-- class 20, hull 320, least energy U + 0.1202 (numerical) -/
noncomputable def F118 : ℕ := hullAt Gen.C20.HB1 64
/-- class 00, hull 5, least energy U + 0.1207 (numerical) -/
noncomputable def F119 : ℕ := hullAt Gen.C00.HH 5
/-- class 20, hull 321, least energy U + 0.1209 (numerical) -/
noncomputable def F120 : ℕ := hullAt Gen.C20.HB1 65
/-- class 11, hull 452, least energy U + 0.1221 (numerical) -/
noncomputable def F121 : ℕ := hullAt Gen.C11.HB1 196
/-- class 01, hull 23, least energy U + 0.1272 (numerical) -/
noncomputable def F122 : ℕ := hullAt Gen.C01.HH 23
/-- class 10, hull 102, least energy U + 0.1302 (numerical) -/
noncomputable def F123 : ℕ := hullAt Gen.C10.HH 102
/-- class 01, hull 34, least energy U + 0.1313 (numerical) -/
noncomputable def F124 : ℕ := hullAt Gen.C01.HH 34
/-- class 10, hull 54, least energy U + 0.1332 (numerical) -/
noncomputable def F125 : ℕ := hullAt Gen.C10.HH 54
/-- class 00, hull 2, least energy U + 0.1338 (numerical) -/
noncomputable def F126 : ℕ := hullAt Gen.C00.HH 2
/-- class 10, hull 105, least energy U + 0.1368 (numerical) -/
noncomputable def F127 : ℕ := hullAt Gen.C10.HH 105
/-- class 30, hull 429, least energy U + 0.1457 (numerical) -/
noncomputable def F128 : ℕ := hullAt Gen.C30.HB1 173
/-- class 00, hull 6, least energy U + 0.1541 (numerical) -/
noncomputable def F129 : ℕ := hullAt Gen.C00.HH 6
/-- **What is still needed for the hulls that are left** -/
structure Open (FL : List ℕ) : Prop where
  h0 : RowOr FL F0
  h1 : RowOr FL F1
  h2 : RowOr FL F2
  h3 : RowOr FL F3
  h4 : RowOr FL F4
  h5 : RowOr FL F5
  h6 : RowOr FL F6
  h7 : RowOr FL F7
  h8 : RowOr FL F8
  h9 : RowOr FL F9
  h10 : RowOr FL F10
  h11 : RowOr FL F11
  h12 : RowOr FL F12
  h13 : RowOr FL F13
  h14 : RowOr FL F14
  h15 : RowOr FL F15
  h16 : RowOr FL F16
  h17 : RowOr FL F17
  h18 : RowOr FL F18
  h19 : RowOr FL F19
  h20 : RowOr FL F20
  h21 : RowOr FL F21
  h22 : RowOr FL F22
  h23 : RowOr FL F23
  h24 : RowOr FL F24
  h25 : RowOr FL F25
  h26 : RowOr FL F26
  h27 : RowOr FL F27
  h28 : RowOr FL F28
  h29 : RowOr FL F29
  h30 : RowOr FL F30
  h31 : RowOr FL F31
  h32 : RowOr FL F32
  h33 : RowOr FL F33
  h34 : RowOr FL F34
  h35 : RowOr FL F35
  h36 : RowOr FL F36
  h37 : RowOr FL F37
  h38 : RowOr FL F38
  h39 : RowOr FL F39
  h40 : RowOr FL F40
  h41 : RowOr FL F41
  h42 : RowOr FL F42
  h43 : RowOr FL F43
  h44 : RowOr FL F44
  h45 : RowOr FL F45
  h46 : RowOr FL F46
  h47 : RowOr FL F47
  h48 : RowOr FL F48
  h49 : RowOr FL F49
  h50 : RowOr FL F50
  h51 : RowOr FL F51
  h52 : RowOr FL F52
  h53 : RowOr FL F53
  h54 : RowOr FL F54
  h55 : RowOr FL F55
  h56 : RowOr FL F56
  h57 : RowOr FL F57
  h58 : RowOr FL F58
  h59 : RowOr FL F59
  h60 : RowOr FL F60
  h61 : RowOr FL F61
  h62 : RowOr FL F62
  h63 : RowOr FL F63
  h64 : RowOr FL F64
  h65 : RowOr FL F65
  h66 : RowOr FL F66
  h67 : RowOr FL F67
  h68 : RowOr FL F68
  h69 : RowOr FL F69
  h70 : RowOr FL F70
  h71 : RowOr FL F71
  h72 : RowOr FL F72
  h73 : RowOr FL F73
  h74 : RowOr FL F74
  h75 : RowOr FL F75
  h76 : RowOr FL F76
  h77 : RowOr FL F77
  h78 : RowOr FL F78
  h79 : RowOr FL F79
  h80 : RowOr FL F80
  h81 : RowOr FL F81
  h82 : RowOr FL F82
  h83 : RowOr FL F83
  h84 : RowOr FL F84
  h85 : RowOr FL F85
  h86 : RowOr FL F86
  h87 : RowOr FL F87
  h88 : RowOr FL F88
  h89 : RowOr FL F89
  h90 : RowOr FL F90
  h91 : RowOr FL F91
  h92 : RowOr FL F92
  h93 : RowOr FL F93
  h94 : RowOr FL F94
  h95 : RowOr FL F95
  h96 : RowOr FL F96
  h97 : RowOr FL F97
  h98 : RowOr FL F98
  h99 : RowOr FL F99
  h100 : RowOr FL F100
  h101 : RowOr FL F101
  h102 : RowOr FL F102
  h103 : RowOr FL F103
  h104 : RowOr FL F104
  h105 : RowOr FL F105
  h106 : RowOr FL F106
  h107 : RowOr FL F107
  h108 : RowOr FL F108
  h109 : RowOr FL F109
  h110 : RowOr FL F110
  h111 : RowOr FL F111
  h112 : RowOr FL F112
  h113 : RowOr FL F113
  h114 : RowOr FL F114
  h115 : RowOr FL F115
  h116 : RowOr FL F116
  h117 : RowOr FL F117
  h118 : RowOr FL F118
  h119 : RowOr FL F119
  h120 : RowOr FL F120
  h121 : RowOr FL F121
  h122 : RowOr FL F122
  h123 : RowOr FL F123
  h124 : RowOr FL F124
  h125 : RowOr FL F125
  h126 : RowOr FL F126
  h127 : RowOr FL F127
  h128 : RowOr FL F128
  h129 : RowOr FL F129
end T21.Left
