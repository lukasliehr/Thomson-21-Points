import T21.HullAll
import T21.HullCertPT10_103
import T21.HullCertPT10_85
import T21.HullCertPT20_325
import T21.HullCertPT20_326
import T21.HullCertPT21_3097
import T21.HullCertPX1X
import T21.HullCertPX2X
import T21.NearX10
import T21.NearX11
import T21.NearX12
import T21.NearX13
import T21.NearX15
import T21.NearX16
import T21.NearX17
import T21.NearX21
import T21.NearX3
import T21.NearX4
import T21.NearX5
import T21.NearX6
import T21.NearX7
import T21.NearX8
import T21.NearX9

/-! # The open hulls with a proof are filled in; 3 of 130 are left. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T21.Left
open T21.Gen
/-- **The hulls that are still open** -/
structure Rest (FL : List ℕ) : Prop where
  h0 : RowOr FL F0
  h1 : RowOr FL F1
  h2 : RowOr FL F2
theorem open_of {FL : List ℕ} (h07 : Known) (r : Rest FL) : Open FL where
  h0 := r.h0
  h1 := r.h1
  h2 := r.h2
  h3 := (.inr (Near.X3.no h07))
  h4 := (.inr (Near.X4.no h07))
  h5 := (.inr (Near.X5.no h07))
  h6 := (.inr (Near.X6.no h07))
  h7 := (.inr (Near.X7.no h07))
  h8 := (.inr (Near.X8.no h07))
  h9 := (.inr (Near.X9.no h07))
  h10 := (.inr (Near.X10.no h07))
  h11 := (.inr (Near.X11.no h07))
  h12 := (.inr (Near.X12.no h07))
  h13 := (.inr (Near.X13.no h07))
  h14 := .inr (HC1.PX2.all30_1 h07 179 (by decide))
  h15 := (.inr (Near.X15.no h07))
  h16 := (.inr (Near.X16.no h07))
  h17 := (.inr (Near.X17.no h07))
  h18 := (.inr (HC1.PT21_3097.no h07))
  h19 := (.inr (HC1.PT10_85.no h07))
  h20 := (.inr (HC1.PT20_325.no h07))
  h21 := (.inr (Near.X21.no h07))
  h22 := .inr (HC1.PX2.all10 h07 97 (by decide))
  h23 := (.inr (HC1.PT20_326.no h07))
  h24 := .inr (HC1.PX1.all21_12 h07 24 (by decide))
  h25 := .inr (HC1.PX1.all00 h07 14 (by decide))
  h26 := .inr (HC1.PX1.all20_1 h07 77 (by decide))
  h27 := (.inr (HC1.PT10_103.no h07))
  h28 := .inr (HC1.PX1.all00 h07 10 (by decide))
  h29 := .inr (HC1.PX1.all10 h07 90 (by decide))
  h30 := .inr (HC1.PX1.all11_2 h07 72 (by decide))
  h31 := .inr (HC1.PX1.all00 h07 9 (by decide))
  h32 := .inr (HC1.PX1.all11_2 h07 83 (by decide))
  h33 := .inr (HC1.PX1.all11_2 h07 75 (by decide))
  h34 := .inr (HC1.PX1.all00 h07 4 (by decide))
  h35 := .inr (HC1.PX1.all10 h07 100 (by decide))
  h36 := .inr (HC1.PX1.all31_26 h07 21 (by decide))
  h37 := .inr (HC1.PX1.all10 h07 70 (by decide))
  h38 := .inr (HC1.PX1.all21_12 h07 26 (by decide))
  h39 := .inr (HC1.PX1.all31_26 h07 28 (by decide))
  h40 := .inr (HC1.PX1.all20_1 h07 17 (by decide))
  h41 := .inr (HC1.PX1.all01 h07 31 (by decide))
  h42 := .inr (HC1.PX1.all01 h07 39 (by decide))
  h43 := .inr (HC1.PX1.all10 h07 88 (by decide))
  h44 := .inr (HC1.PX1.all11_1 h07 212 (by decide))
  h45 := .inr (HC1.PX1.all11_1 h07 213 (by decide))
  h46 := .inr (HC1.PX1.all10 h07 96 (by decide))
  h47 := .inr (HC1.PX1.all21_11 h07 242 (by decide))
  h48 := .inr (HC1.PX1.all21_11 h07 139 (by decide))
  h49 := .inr (HC1.PX1.all11_2 h07 4 (by decide))
  h50 := .inr (HC1.PX1.all31_26 h07 26 (by decide))
  h51 := .inr (HC1.PX1.all11_1 h07 243 (by decide))
  h52 := .inr (HC1.PX1.all21_11 h07 138 (by decide))
  h53 := .inr (HC1.PX1.all10 h07 69 (by decide))
  h54 := .inr (HC1.PX1.all01 h07 38 (by decide))
  h55 := .inr (HC1.PX1.all21_11 h07 101 (by decide))
  h56 := .inr (HC1.PX1.all11_1 h07 185 (by decide))
  h57 := .inr (HC1.PX1.all32_3 h07 34 (by decide))
  h58 := .inr (HC1.PX1.all21_11 h07 243 (by decide))
  h59 := .inr (HC1.PX2.all01 h07 32 (by decide))
  h60 := .inr (HC1.PX1.all01 h07 40 (by decide))
  h61 := .inr (HC1.PX1.all31_25 h07 239 (by decide))
  h62 := .inr (HC1.PX1.all21_11 h07 230 (by decide))
  h63 := .inr (HC1.PX1.all11_2 h07 74 (by decide))
  h64 := .inr (HC1.PX1.all11_2 h07 2 (by decide))
  h65 := .inr (HC1.PX1.all01 h07 17 (by decide))
  h66 := .inr (HC1.PX1.all11_1 h07 193 (by decide))
  h67 := .inr (HC1.PX1.all11_1 h07 194 (by decide))
  h68 := .inr (HC1.PX1.all10 h07 84 (by decide))
  h69 := .inr (HC1.PX1.all10 h07 78 (by decide))
  h70 := .inr (HC1.PX1.all10 h07 77 (by decide))
  h71 := .inr (HC1.PX1.all11_1 h07 242 (by decide))
  h72 := .inr (HC1.PX1.all20_1 h07 49 (by decide))
  h73 := .inr (HC1.PX1.all11_2 h07 48 (by decide))
  h74 := .inr (HC1.PX1.all11_2 h07 49 (by decide))
  h75 := .inr (HC1.PX1.all11_2 h07 45 (by decide))
  h76 := .inr (HC1.PX1.all10 h07 75 (by decide))
  h77 := .inr (HC1.PX1.all00 h07 11 (by decide))
  h78 := .inr (HC1.PX1.all20_1 h07 75 (by decide))
  h79 := .inr (HC1.PX1.all31_26 h07 24 (by decide))
  h80 := .inr (HC1.PX1.all11_2 h07 68 (by decide))
  h81 := .inr (HC1.PX1.all01 h07 29 (by decide))
  h82 := .inr (HC1.PX1.all21_11 h07 97 (by decide))
  h83 := .inr (HC1.PX1.all01 h07 35 (by decide))
  h84 := .inr (HC1.PX1.all20_1 h07 74 (by decide))
  h85 := .inr (HC1.PX1.all10 h07 76 (by decide))
  h86 := .inr (HC1.PX1.all10 h07 92 (by decide))
  h87 := .inr (HC1.PX1.all10 h07 48 (by decide))
  h88 := .inr (HC1.PX1.all20_1 h07 16 (by decide))
  h89 := .inr (HC1.PX1.all01 h07 41 (by decide))
  h90 := .inr (HC1.PX1.all10 h07 106 (by decide))
  h91 := .inr (HC1.PX1.all11_2 h07 88 (by decide))
  h92 := .inr (HC1.PX1.all20_1 h07 60 (by decide))
  h93 := .inr (HC1.PX1.all11_1 h07 211 (by decide))
  h94 := .inr (HC1.PX1.all11_1 h07 244 (by decide))
  h95 := .inr (HC1.PX1.all11_1 h07 233 (by decide))
  h96 := .inr (HC1.PX1.all10 h07 67 (by decide))
  h97 := .inr (HC1.PX1.all11_1 h07 255 (by decide))
  h98 := .inr (HC1.PX1.all20_1 h07 15 (by decide))
  h99 := .inr (HC1.PX1.all20_1 h07 58 (by decide))
  h100 := .inr (HC1.PX1.all21_11 h07 124 (by decide))
  h101 := .inr (HC1.PX1.all10 h07 98 (by decide))
  h102 := .inr (HC1.PX1.all01 h07 33 (by decide))
  h103 := .inr (HC1.PX1.all01 h07 36 (by decide))
  h104 := .inr (HC1.PX1.all11_1 h07 188 (by decide))
  h105 := .inr (HC1.PX1.all30_1 h07 169 (by decide))
  h106 := .inr (HC1.PX1.all11_2 h07 86 (by decide))
  h107 := .inr (HC1.PX1.all30_1 h07 175 (by decide))
  h108 := .inr (HC1.PX1.all21_11 h07 253 (by decide))
  h109 := .inr (HC1.PX1.all21_12 h07 4 (by decide))
  h110 := .inr (HC1.PX1.all21_11 h07 135 (by decide))
  h111 := .inr (HC1.PX1.all01 h07 16 (by decide))
  h112 := .inr (HC1.PX1.all11_1 h07 222 (by decide))
  h113 := .inr (HC1.PX1.all01 h07 15 (by decide))
  h114 := .inr (HC1.PX1.all11_1 h07 195 (by decide))
  h115 := .inr (HC1.PX1.all11_2 h07 22 (by decide))
  h116 := .inr (HC1.PX1.all11_2 h07 44 (by decide))
  h117 := .inr (HC1.PX1.all21_10 h07 174 (by decide))
  h118 := .inr (HC1.PX1.all20_1 h07 64 (by decide))
  h119 := .inr (HC1.PX1.all00 h07 5 (by decide))
  h120 := .inr (HC1.PX1.all20_1 h07 65 (by decide))
  h121 := .inr (HC1.PX1.all11_1 h07 196 (by decide))
  h122 := .inr (HC1.PX1.all01 h07 23 (by decide))
  h123 := .inr (HC1.PX1.all10 h07 102 (by decide))
  h124 := .inr (HC1.PX1.all01 h07 34 (by decide))
  h125 := .inr (HC1.PX1.all10 h07 54 (by decide))
  h126 := .inr (HC1.PX1.all00 h07 2 (by decide))
  h127 := .inr (HC1.PX1.all10 h07 105 (by decide))
  h128 := .inr (HC1.PX1.all30_1 h07 173 (by decide))
  h129 := .inr (HC1.PX1.all00 h07 6 (by decide))
end T21.Left
namespace T21
/-- **All hulls but the open ones** -/
theorem hulls_rest {FL : List ℕ} (h07 : Known) (r : Left.Rest FL) : Gen.AllRows FL := hulls h07 (Left.open_of h07 r)
end T21
#print axioms T21.hulls_rest
