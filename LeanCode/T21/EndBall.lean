import T21.EndAll
import T21.EndCoorK
import T21.LiftPos
import T21.RefKind
import T21.TabClose
import T21.RefStat
import T21.RefPairs

/-! **The end ball**: a minimizer with an aligned distance at most `1 / 25` from the critical configuration is congruent to it. -/

namespace T21.Ref.Lift.End
open Finset CAP CAP.Interval CAP.PSD T21.Ref.Cert
open scoped RealInnerProductSpace

/-! ### The table is the critical configuration -/

theorem near_sound {u : Ball} {x : ℝ} {n : ℕ} (hu : FEnc pr Ref.bi u x) (h : nearQ u n = true) :
    |2 ^ 34 * x - ((n : ℝ) - 2 ^ 36)| ≤ 1 := by
  rw [nearQ, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3 : 1 ≤ n := Nat.le_of_ble_eq_true h3
  have hv : FEnc pr Ref.bi (ops.add u (ops.nat 4)) (x + (4 : ℕ)) := fadd_sound hu (fenc_nat 4)
  have a := gtQ_sound (by norm_num) h1 hv
  have b := ltQ_sound (by norm_num) h2 hv
  rw [div_lt_iff₀ (by norm_num)] at a
  rw [lt_div_iff₀ (by norm_num)] at b
  have e : ((Nat.sub n 1 : ℕ) : ℝ) = n - 1 := by rw [show Nat.sub n 1 = n - 1 from rfl, Nat.cast_sub h3]; simp
  rw [e] at a
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith

theorem dec_slot (z k : ℕ) : ((dec 37 37 z k : ℤ) : ℝ) = (slot 37 z k : ℝ) - 2 ^ 36 := by
  have e : dec 37 37 z k = ((slot 37 z k : ℕ) : ℤ) - ((2 ^ 36 : ℕ) : ℤ) := by
    have : slot 37 z k &&& mask 37 = slot 37 z k := by
      rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show slot 37 z k < 2 ^ 37 from slot_lt _ _ _)]
    change ((Nat.land (slot 37 z k) (mask 37) : ℕ) : ℤ) - _ = _
    rw [show Nat.land (slot 37 z k) (mask 37) = slot 37 z k from this]
    rfl
  rw [e]; push_cast; ring

theorem coor_one {p : PN} (h : Critical p) (i : Fin 21) (m : Fin 3) (e : coorOk i m = true) :
    |2 ^ 34 * conf p i m - ((slot 37 xt (3 * i + m) : ℝ) - 2 ^ 36)| ≤ 1 := by
  unfold coorOk at e
  simp only [frcN_eq, frcB_eq] at e
  have he := near_env h
  have z : FEnc pr Ref.bi (bz ops envNear 0 0 i m).v (zR p i m) := (has_z (k := 0) (l := 0) he i m).v
  have r : FEnc pr Ref.bi (brad ops envNear 0 0 i).v (rR p i) := (has_rad (k := 0) (l := 0) he i).v
  rw [conf_val]
  exact near_sound (fmul_sound z r) e

theorem close {p : PN} (h : Critical p) (i : Fin 21) : Close (xP tab i) (conf p i) := by
  have e (k : ℕ) := dec_slot xt k
  refine ⟨?_, ?_, ?_⟩
  · rw [show (xP tab i).x = dec 37 37 xt (3 * i) from rfl, e]; exact coor_one h i 0 (allN_sound coor0 i.isLt)
  · rw [show (xP tab i).y = dec 37 37 xt (3 * i + 1) from rfl, e]; exact coor_one h i 1 (allN_sound coor1 i.isLt)
  · rw [show (xP tab i).z = dec 37 37 xt (3 * i + 2) from rfl, e]; exact coor_one h i 2 (allN_sound coor2 i.isLt)

/-! ### The certificate -/

theorem snoc {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) (h' : f n = true) : allN f (n + 1) = true :=
  Bool.and_eq_true_iff.mpr ⟨h', h⟩

theorem rows33 : allN (rowOk tab dat) 33 = true := by
  have h : allN (rowOk tab dat) 0 = true := rfl
  have h : allN (rowOk tab dat) 1 = true := snoc h r0
  have h : allN (rowOk tab dat) 2 = true := snoc h r1
  have h : allN (rowOk tab dat) 3 = true := snoc h r2
  have h : allN (rowOk tab dat) 4 = true := snoc h r3
  have h : allN (rowOk tab dat) 5 = true := snoc h r4
  have h : allN (rowOk tab dat) 6 = true := snoc h r5
  have h : allN (rowOk tab dat) 7 = true := snoc h r6
  have h : allN (rowOk tab dat) 8 = true := snoc h r7
  have h : allN (rowOk tab dat) 9 = true := snoc h r8
  have h : allN (rowOk tab dat) 10 = true := snoc h r9
  have h : allN (rowOk tab dat) 11 = true := snoc h r10
  have h : allN (rowOk tab dat) 12 = true := snoc h r11
  have h : allN (rowOk tab dat) 13 = true := snoc h r12
  have h : allN (rowOk tab dat) 14 = true := snoc h r13
  have h : allN (rowOk tab dat) 15 = true := snoc h r14
  have h : allN (rowOk tab dat) 16 = true := snoc h r15
  have h : allN (rowOk tab dat) 17 = true := snoc h r16
  have h : allN (rowOk tab dat) 18 = true := snoc h r17
  have h : allN (rowOk tab dat) 19 = true := snoc h r18
  have h : allN (rowOk tab dat) 20 = true := snoc h r19
  have h : allN (rowOk tab dat) 21 = true := snoc h r20
  have h : allN (rowOk tab dat) 22 = true := snoc h r21
  have h : allN (rowOk tab dat) 23 = true := snoc h r22
  have h : allN (rowOk tab dat) 24 = true := snoc h r23
  have h : allN (rowOk tab dat) 25 = true := snoc h r24
  have h : allN (rowOk tab dat) 26 = true := snoc h r25
  have h : allN (rowOk tab dat) 27 = true := snoc h r26
  have h : allN (rowOk tab dat) 28 = true := snoc h r27
  have h : allN (rowOk tab dat) 29 = true := snoc h r28
  have h : allN (rowOk tab dat) 30 = true := snoc h r29
  have h : allN (rowOk tab dat) 31 = true := snoc h r30
  have h : allN (rowOk tab dat) 32 = true := snoc h r31
  have h : allN (rowOk tab dat) 33 = true := snoc h r32
  exact h
theorem rows66 : allN (rowOk tab dat) 66 = true := by
  have h := rows33
  have h : allN (rowOk tab dat) 34 = true := snoc h r33
  have h : allN (rowOk tab dat) 35 = true := snoc h r34
  have h : allN (rowOk tab dat) 36 = true := snoc h r35
  have h : allN (rowOk tab dat) 37 = true := snoc h r36
  have h : allN (rowOk tab dat) 38 = true := snoc h r37
  have h : allN (rowOk tab dat) 39 = true := snoc h r38
  have h : allN (rowOk tab dat) 40 = true := snoc h r39
  have h : allN (rowOk tab dat) 41 = true := snoc h r40
  have h : allN (rowOk tab dat) 42 = true := snoc h r41
  have h : allN (rowOk tab dat) 43 = true := snoc h r42
  have h : allN (rowOk tab dat) 44 = true := snoc h r43
  have h : allN (rowOk tab dat) 45 = true := snoc h r44
  have h : allN (rowOk tab dat) 46 = true := snoc h r45
  have h : allN (rowOk tab dat) 47 = true := snoc h r46
  have h : allN (rowOk tab dat) 48 = true := snoc h r47
  have h : allN (rowOk tab dat) 49 = true := snoc h r48
  have h : allN (rowOk tab dat) 50 = true := snoc h r49
  have h : allN (rowOk tab dat) 51 = true := snoc h r50
  have h : allN (rowOk tab dat) 52 = true := snoc h r51
  have h : allN (rowOk tab dat) 53 = true := snoc h r52
  have h : allN (rowOk tab dat) 54 = true := snoc h r53
  have h : allN (rowOk tab dat) 55 = true := snoc h r54
  have h : allN (rowOk tab dat) 56 = true := snoc h r55
  have h : allN (rowOk tab dat) 57 = true := snoc h r56
  have h : allN (rowOk tab dat) 58 = true := snoc h r57
  have h : allN (rowOk tab dat) 59 = true := snoc h r58
  have h : allN (rowOk tab dat) 60 = true := snoc h r59
  have h : allN (rowOk tab dat) 61 = true := snoc h r60
  have h : allN (rowOk tab dat) 62 = true := snoc h r61
  have h : allN (rowOk tab dat) 63 = true := snoc h r62
  have h : allN (rowOk tab dat) 64 = true := snoc h r63
  have h : allN (rowOk tab dat) 65 = true := snoc h r64
  have h : allN (rowOk tab dat) 66 = true := snoc h r65
  exact h
theorem rows99 : allN (rowOk tab dat) 99 = true := by
  have h := rows66
  have h : allN (rowOk tab dat) 67 = true := snoc h r66
  have h : allN (rowOk tab dat) 68 = true := snoc h r67
  have h : allN (rowOk tab dat) 69 = true := snoc h r68
  have h : allN (rowOk tab dat) 70 = true := snoc h r69
  have h : allN (rowOk tab dat) 71 = true := snoc h r70
  have h : allN (rowOk tab dat) 72 = true := snoc h r71
  have h : allN (rowOk tab dat) 73 = true := snoc h r72
  have h : allN (rowOk tab dat) 74 = true := snoc h r73
  have h : allN (rowOk tab dat) 75 = true := snoc h r74
  have h : allN (rowOk tab dat) 76 = true := snoc h r75
  have h : allN (rowOk tab dat) 77 = true := snoc h r76
  have h : allN (rowOk tab dat) 78 = true := snoc h r77
  have h : allN (rowOk tab dat) 79 = true := snoc h r78
  have h : allN (rowOk tab dat) 80 = true := snoc h r79
  have h : allN (rowOk tab dat) 81 = true := snoc h r80
  have h : allN (rowOk tab dat) 82 = true := snoc h r81
  have h : allN (rowOk tab dat) 83 = true := snoc h r82
  have h : allN (rowOk tab dat) 84 = true := snoc h r83
  have h : allN (rowOk tab dat) 85 = true := snoc h r84
  have h : allN (rowOk tab dat) 86 = true := snoc h r85
  have h : allN (rowOk tab dat) 87 = true := snoc h r86
  have h : allN (rowOk tab dat) 88 = true := snoc h r87
  have h : allN (rowOk tab dat) 89 = true := snoc h r88
  have h : allN (rowOk tab dat) 90 = true := snoc h r89
  have h : allN (rowOk tab dat) 91 = true := snoc h r90
  have h : allN (rowOk tab dat) 92 = true := snoc h r91
  have h : allN (rowOk tab dat) 93 = true := snoc h r92
  have h : allN (rowOk tab dat) 94 = true := snoc h r93
  have h : allN (rowOk tab dat) 95 = true := snoc h r94
  have h : allN (rowOk tab dat) 96 = true := snoc h r95
  have h : allN (rowOk tab dat) 97 = true := snoc h r96
  have h : allN (rowOk tab dat) 98 = true := snoc h r97
  have h : allN (rowOk tab dat) 99 = true := snoc h r98
  exact h
theorem rows132 : allN (rowOk tab dat) 132 = true := by
  have h := rows99
  have h : allN (rowOk tab dat) 100 = true := snoc h r99
  have h : allN (rowOk tab dat) 101 = true := snoc h r100
  have h : allN (rowOk tab dat) 102 = true := snoc h r101
  have h : allN (rowOk tab dat) 103 = true := snoc h r102
  have h : allN (rowOk tab dat) 104 = true := snoc h r103
  have h : allN (rowOk tab dat) 105 = true := snoc h r104
  have h : allN (rowOk tab dat) 106 = true := snoc h r105
  have h : allN (rowOk tab dat) 107 = true := snoc h r106
  have h : allN (rowOk tab dat) 108 = true := snoc h r107
  have h : allN (rowOk tab dat) 109 = true := snoc h r108
  have h : allN (rowOk tab dat) 110 = true := snoc h r109
  have h : allN (rowOk tab dat) 111 = true := snoc h r110
  have h : allN (rowOk tab dat) 112 = true := snoc h r111
  have h : allN (rowOk tab dat) 113 = true := snoc h r112
  have h : allN (rowOk tab dat) 114 = true := snoc h r113
  have h : allN (rowOk tab dat) 115 = true := snoc h r114
  have h : allN (rowOk tab dat) 116 = true := snoc h r115
  have h : allN (rowOk tab dat) 117 = true := snoc h r116
  have h : allN (rowOk tab dat) 118 = true := snoc h r117
  have h : allN (rowOk tab dat) 119 = true := snoc h r118
  have h : allN (rowOk tab dat) 120 = true := snoc h r119
  have h : allN (rowOk tab dat) 121 = true := snoc h r120
  have h : allN (rowOk tab dat) 122 = true := snoc h r121
  have h : allN (rowOk tab dat) 123 = true := snoc h r122
  have h : allN (rowOk tab dat) 124 = true := snoc h r123
  have h : allN (rowOk tab dat) 125 = true := snoc h r124
  have h : allN (rowOk tab dat) 126 = true := snoc h r125
  have h : allN (rowOk tab dat) 127 = true := snoc h r126
  have h : allN (rowOk tab dat) 128 = true := snoc h r127
  have h : allN (rowOk tab dat) 129 = true := snoc h r128
  have h : allN (rowOk tab dat) 130 = true := snoc h r129
  have h : allN (rowOk tab dat) 131 = true := snoc h r130
  have h : allN (rowOk tab dat) 132 = true := snoc h r131
  exact h
theorem rows165 : allN (rowOk tab dat) 165 = true := by
  have h := rows132
  have h : allN (rowOk tab dat) 133 = true := snoc h r132
  have h : allN (rowOk tab dat) 134 = true := snoc h r133
  have h : allN (rowOk tab dat) 135 = true := snoc h r134
  have h : allN (rowOk tab dat) 136 = true := snoc h r135
  have h : allN (rowOk tab dat) 137 = true := snoc h r136
  have h : allN (rowOk tab dat) 138 = true := snoc h r137
  have h : allN (rowOk tab dat) 139 = true := snoc h r138
  have h : allN (rowOk tab dat) 140 = true := snoc h r139
  have h : allN (rowOk tab dat) 141 = true := snoc h r140
  have h : allN (rowOk tab dat) 142 = true := snoc h r141
  have h : allN (rowOk tab dat) 143 = true := snoc h r142
  have h : allN (rowOk tab dat) 144 = true := snoc h r143
  have h : allN (rowOk tab dat) 145 = true := snoc h r144
  have h : allN (rowOk tab dat) 146 = true := snoc h r145
  have h : allN (rowOk tab dat) 147 = true := snoc h r146
  have h : allN (rowOk tab dat) 148 = true := snoc h r147
  have h : allN (rowOk tab dat) 149 = true := snoc h r148
  have h : allN (rowOk tab dat) 150 = true := snoc h r149
  have h : allN (rowOk tab dat) 151 = true := snoc h r150
  have h : allN (rowOk tab dat) 152 = true := snoc h r151
  have h : allN (rowOk tab dat) 153 = true := snoc h r152
  have h : allN (rowOk tab dat) 154 = true := snoc h r153
  have h : allN (rowOk tab dat) 155 = true := snoc h r154
  have h : allN (rowOk tab dat) 156 = true := snoc h r155
  have h : allN (rowOk tab dat) 157 = true := snoc h r156
  have h : allN (rowOk tab dat) 158 = true := snoc h r157
  have h : allN (rowOk tab dat) 159 = true := snoc h r158
  have h : allN (rowOk tab dat) 160 = true := snoc h r159
  have h : allN (rowOk tab dat) 161 = true := snoc h r160
  have h : allN (rowOk tab dat) 162 = true := snoc h r161
  have h : allN (rowOk tab dat) 163 = true := snoc h r162
  have h : allN (rowOk tab dat) 164 = true := snoc h r163
  have h : allN (rowOk tab dat) 165 = true := snoc h r164
  exact h
theorem rows198 : allN (rowOk tab dat) 198 = true := by
  have h := rows165
  have h : allN (rowOk tab dat) 166 = true := snoc h r165
  have h : allN (rowOk tab dat) 167 = true := snoc h r166
  have h : allN (rowOk tab dat) 168 = true := snoc h r167
  have h : allN (rowOk tab dat) 169 = true := snoc h r168
  have h : allN (rowOk tab dat) 170 = true := snoc h r169
  have h : allN (rowOk tab dat) 171 = true := snoc h r170
  have h : allN (rowOk tab dat) 172 = true := snoc h r171
  have h : allN (rowOk tab dat) 173 = true := snoc h r172
  have h : allN (rowOk tab dat) 174 = true := snoc h r173
  have h : allN (rowOk tab dat) 175 = true := snoc h r174
  have h : allN (rowOk tab dat) 176 = true := snoc h r175
  have h : allN (rowOk tab dat) 177 = true := snoc h r176
  have h : allN (rowOk tab dat) 178 = true := snoc h r177
  have h : allN (rowOk tab dat) 179 = true := snoc h r178
  have h : allN (rowOk tab dat) 180 = true := snoc h r179
  have h : allN (rowOk tab dat) 181 = true := snoc h r180
  have h : allN (rowOk tab dat) 182 = true := snoc h r181
  have h : allN (rowOk tab dat) 183 = true := snoc h r182
  have h : allN (rowOk tab dat) 184 = true := snoc h r183
  have h : allN (rowOk tab dat) 185 = true := snoc h r184
  have h : allN (rowOk tab dat) 186 = true := snoc h r185
  have h : allN (rowOk tab dat) 187 = true := snoc h r186
  have h : allN (rowOk tab dat) 188 = true := snoc h r187
  have h : allN (rowOk tab dat) 189 = true := snoc h r188
  have h : allN (rowOk tab dat) 190 = true := snoc h r189
  have h : allN (rowOk tab dat) 191 = true := snoc h r190
  have h : allN (rowOk tab dat) 192 = true := snoc h r191
  have h : allN (rowOk tab dat) 193 = true := snoc h r192
  have h : allN (rowOk tab dat) 194 = true := snoc h r193
  have h : allN (rowOk tab dat) 195 = true := snoc h r194
  have h : allN (rowOk tab dat) 196 = true := snoc h r195
  have h : allN (rowOk tab dat) 197 = true := snoc h r196
  have h : allN (rowOk tab dat) 198 = true := snoc h r197
  exact h
theorem rows231 : allN (rowOk tab dat) 231 = true := by
  have h := rows198
  have h : allN (rowOk tab dat) 199 = true := snoc h r198
  have h : allN (rowOk tab dat) 200 = true := snoc h r199
  have h : allN (rowOk tab dat) 201 = true := snoc h r200
  have h : allN (rowOk tab dat) 202 = true := snoc h r201
  have h : allN (rowOk tab dat) 203 = true := snoc h r202
  have h : allN (rowOk tab dat) 204 = true := snoc h r203
  have h : allN (rowOk tab dat) 205 = true := snoc h r204
  have h : allN (rowOk tab dat) 206 = true := snoc h r205
  have h : allN (rowOk tab dat) 207 = true := snoc h r206
  have h : allN (rowOk tab dat) 208 = true := snoc h r207
  have h : allN (rowOk tab dat) 209 = true := snoc h r208
  have h : allN (rowOk tab dat) 210 = true := snoc h r209
  have h : allN (rowOk tab dat) 211 = true := snoc h r210
  have h : allN (rowOk tab dat) 212 = true := snoc h r211
  have h : allN (rowOk tab dat) 213 = true := snoc h r212
  have h : allN (rowOk tab dat) 214 = true := snoc h r213
  have h : allN (rowOk tab dat) 215 = true := snoc h r214
  have h : allN (rowOk tab dat) 216 = true := snoc h r215
  have h : allN (rowOk tab dat) 217 = true := snoc h r216
  have h : allN (rowOk tab dat) 218 = true := snoc h r217
  have h : allN (rowOk tab dat) 219 = true := snoc h r218
  have h : allN (rowOk tab dat) 220 = true := snoc h r219
  have h : allN (rowOk tab dat) 221 = true := snoc h r220
  have h : allN (rowOk tab dat) 222 = true := snoc h r221
  have h : allN (rowOk tab dat) 223 = true := snoc h r222
  have h : allN (rowOk tab dat) 224 = true := snoc h r223
  have h : allN (rowOk tab dat) 225 = true := snoc h r224
  have h : allN (rowOk tab dat) 226 = true := snoc h r225
  have h : allN (rowOk tab dat) 227 = true := snoc h r226
  have h : allN (rowOk tab dat) 228 = true := snoc h r227
  have h : allN (rowOk tab dat) 229 = true := snoc h r228
  have h : allN (rowOk tab dat) 230 = true := snoc h r229
  have h : allN (rowOk tab dat) 231 = true := snoc h r230
  exact h

theorem ok : LiftOk tab dat 69 cols1 cols2 where
  n1 := rfl
  n2 := rfl
  psd1 := psd1
  psd2 := psd2
  coef := coef
  node := node
  coup := coup
  own := own
  cross i j h := allN_sound (allN_sound cross j.isLt) h
  row s := allN_sound rows231 s.isLt
  lt i j h := Nat.blt_eq.mp (allN_sound (allN_sound lt j.isLt) h)
  mu := ⟨show (0 : ℤ) ≤ 20615843021 by norm_num, show (20615843021 : ℤ) ≤ 2 ^ 40 by norm_num⟩
  om := ⟨show (0 : ℤ) ≤ 515396075520 by norm_num, show (515396075520 : ℤ) ≤ 2 ^ 60 by norm_num⟩

theorem classes : ClassOk tab 100 69 (16 / 10000) (fun _ => 6300) (fun _ => 20000) := by
  intro k hk s h1 h2
  have V : (3518437209 : ℕ) ≤ 2 ^ 40 := by norm_num
  have R : 2 * (16 / 10000 : ℝ) * 2 ^ 40 < (3518437209 : ℕ) := by norm_num
  interval_cases k
  · exact slot_sound s0 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s1 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s2 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s3 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s4 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s5 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s6 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s7 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s8 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s9 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s10 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s11 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s12 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s13 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s14 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s15 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s16 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s17 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s18 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s19 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s20 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s21 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s22 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s23 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s24 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s25 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s26 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s27 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s28 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s29 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s30 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s31 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s32 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s33 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s34 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s35 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s36 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s37 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s38 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s39 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s40 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s41 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s42 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s43 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s44 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s45 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s46 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s47 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s48 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s49 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s50 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s51 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s52 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s53 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s54 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s55 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s56 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s57 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s58 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s59 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s60 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s61 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s62 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s63 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s64 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s65 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s66 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s67 (by norm_num) V R (by norm_num) h1 h2
  · exact slot_sound s68 (by norm_num) V R (by norm_num) h1 h2

end T21.Ref.Lift.End

namespace T21.Ref
open Finset T21.Ref.Cert
open scoped RealInnerProductSpace

/-- **The end ball**, aligned form. -/
theorem end_aligned {p : PN} (h : Critical p) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) (G : Gauge (conf p) (Y - conf p))
    (hR : mass (Y - conf p) ≤ 16 / 10000) : 249 / 2 ^ 20 * mass (Y - conf p) ≤ 3 * (energy Y - energy (conf p)) := by
  have hX := conf_unit p
  have two : ∀ i j : Fin 21, i < j → |chord Y i j - chord (conf p) i j| ≤ 6 / 100 := fun i j hij => by
    have a : |chord Y i j - chord (conf p) i j| ≤ ‖(Y - conf p) i - (Y - conf p) j‖ := by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq (congrArg _ ?_))
      simp only [Pi.sub_apply]; abel
    have b : ‖(Y - conf p) i‖ ^ 2 + ‖(Y - conf p) j‖ ^ 2 ≤ mass (Y - conf p) := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖(Y - conf p) k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have c := norm_sub_le ((Y - conf p) i) ((Y - conf p) j)
    refine a.trans (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    nlinarith [sq_nonneg (‖(Y - conf p) i‖ - ‖(Y - conf p) j‖), norm_nonneg ((Y - conf p) i - (Y - conf p) j)]
  have hi : ∀ i j, chord Y i j ≤ 2 := fun i j => (norm_sub_le _ _).trans (by rw [hY, hY]; norm_num)
  have K := table_compare (γ := (100 : ℕ) / 100) (R2 := 16 / 10000) (lam := 249 / 2 ^ 20) (pen := 0) (S := softV Lift.End.tab) hX hY sy G hR
    (wf Lift.End.tab) (lo := fun _ _ => (6300 : ℕ) / 10000) (hi := fun _ _ => (20000 : ℕ) / 10000) (fun i j hij => ⟨?_, ?_, ?_⟩) ?_
  · have f : ∀ i, force (conf p) i = 0 := h.stationary
    simp only [f, inner_zero_left, sum_const_zero] at K
    push_cast at K
    linarith
  · have a := h.chord_gt hij.ne
    have b := (abs_le.mp (two i j hij)).1
    push_cast; linarith
  · push_cast; linarith [hi i j]
  · have c := chord_close (Lift.End.close h i) (Lift.End.close h j) (hX i) (hX j)
      (Lift.allN_sound (Lift.allN_sound Lift.End.cho j.isLt) hij)
    exact Lift.End.classes _ (Lift.End.ok.lt i j hij) _ c.1 c.2
  · intro d hd g hm _
    have q := Lift.End.ok.pos hX (Lift.End.close h) hd g (hm.trans (by norm_num)) (θ := 1) (by
      rw [show Lift.End.dat.ga = 655359767 from rfl]; push_cast; linarith)
    rw [show Lift.End.tab.la = 419 from rfl] at q
    have s : ((Lift.End.tab.W.kap : ℤ) : ℝ) = 0 := by rw [show Lift.End.tab.W.kap = 0 from rfl]; norm_num
    rw [s] at q
    norm_num at q ⊢
    linarith

/-- **The end ball**: a minimizer with a distance at most `1 / 25` from the critical configuration is congruent to it. -/
theorem end_ball {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y) (hd : mass (Y - conf p) ≤ (1 / 25) ^ 2) :
    Congruent Y (conf p) := by
  obtain ⟨Q, G, l⟩ := align_near (conf_unit p) hY.1.2
  have K := end_aligned h (Y := Q ∘ Y) (fun i => by rw [Function.comp_apply, Q.norm_map, hY.1.2]) (stationary_map (stationary_of_minimizes hY) Q) G
    (l.trans (hd.trans (by norm_num)))
  rw [energy_map] at K
  have m := hY.2 _ h.admissible
  have z : mass (Q ∘ Y - conf p) ≤ 0 := by linarith
  refine ⟨Q.symm, 1, fun i => ?_⟩
  have a : ‖(Q ∘ Y - conf p) i‖ ^ 2 ≤ 0 := (single_le_sum (f := fun k => ‖(Q ∘ Y - conf p) k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans z
  have b : (Q ∘ Y - conf p) i = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm a (sq_nonneg _))
  have c : Q (Y i) = conf p i := sub_eq_zero.mp b
  rw [Equiv.Perm.one_apply, ← c, Q.symm_apply_apply]
end T21.Ref
