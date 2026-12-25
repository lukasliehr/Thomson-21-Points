import T21.FaceProd
import T21.FaceConst
import T21.FaceGrids
import T21.FaceChkC
import T21.FaceChkQ1
import T21.FaceChkQ2

/-! # Lower bounds of the face functions for a list of face types -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-! ### Joined tables -/
theorem lane_join {a D M : ℕ} (h : D < 18446744073709551616 ^ a) (t : ℕ) :
    (t < a → lane (D + 18446744073709551616 ^ a * M) t = lane D t) ∧ lane (D + 18446744073709551616 ^ a * M) (a + t) = lane M t := by
  constructor
  · intro ht
    rw [lane_eq, lane_eq, show 18446744073709551616 ^ a = 18446744073709551616 ^ t * (18446744073709551616 * 18446744073709551616 ^ (a - t - 1)) by
      rw [← pow_succ', ← pow_add]; congr 1; omega, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left]
  · rw [lane_eq, lane_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem rlS : ∀ i < 40, (rl rawS).getD i s0 = ⟨Sa i, St1 i, St2 i, St3 i⟩ := by intro i hi; interval_cases i <;> rfl
theorem rlL : ∀ i < 21, (rl rawL).getD i s0 = ⟨Da i + W0 * Xa i, Dt1 i + W0 * Xt1 i, Dt2 i + W0 * Mt2 i, Dt3 i + W0 * Mt3 i⟩ := by
  intro i hi; interval_cases i <;> rfl
theorem Dlt : ∀ i < 21, Da i < 18446744073709551616 ^ 840 ∧ Dt1 i < 18446744073709551616 ^ 840 ∧ Dt2 i < 18446744073709551616 ^ 840 ∧
    Dt3 i < 18446744073709551616 ^ 840 := by
  have : (List.range 21).all fun i => Nat.blt (Da i) (Nat.pow 18446744073709551616 840) && (Nat.blt (Dt1 i) (Nat.pow 18446744073709551616 840) &&
      (Nat.blt (Dt2 i) (Nat.pow 18446744073709551616 840) && Nat.blt (Dt3 i) (Nat.pow 18446744073709551616 840))) := by decide +kernel
  intro i hi
  have := List.all_eq_true.mp this i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2.1, Nat.le_of_ble_eq_true this.2.2.1, Nat.le_of_ble_eq_true this.2.2.2⟩

theorem lenS : axS.length = 40 := rfl
theorem lenL : axL.length = 21 := rfl
theorem lowS : ∀ i < 40, 3552 ≤ (nd axS i).x := by decide +kernel
theorem lowL : ∀ i < 21, 3552 ≤ (nd axL i).x := by decide +kernel
theorem topS : ∀ i < 40, (nd axS i).x ≤ 13133 := by decide +kernel
theorem topL : ∀ i < 21, (nd axL i).x ≤ 13133 := by decide +kernel

/-! ### The data that all certificates share -/
/-- The tables of the functions of one variable. -/
structure Tabs (φ : ℕ → ℝ → ℝ) (N : ℕ) : Prop where
  S : TabS φ N axS rowS
  L : TabL φ N axL rowL
variable {φ : ℕ → ℝ → ℝ} {N : ℕ} (TT : Tabs φ N)

/-- The charge factor of the short sides. -/
def g0 : ℝ → ℝ := gf axS rowS
def fa (p : Pr) : ℝ → ℝ := pl axL rowL p.af
def fb (p : Pr) : ℝ → ℝ := pl axL rowL p.bf
def fK (p : Pr) : ℝ → ℝ := pl axL rowL p.kf
def fc (p : Pr) : ℝ → ℝ := pl axL rowL p.cf
def fm (p : Pr) : ℝ → ℝ := pl axL rowL p.mf
/-- The transfer that the vector `X` contains besides the side function `B`: short nodes, long nodes. -/
def trS (B : List ℕ) (X : ℕ) : ℝ → ℝ := plf axS fun a => ((lane X (21 + a) : ℝ) - (B.getD a 0 : ℕ)) / 2 ^ 50
def trL (B : List ℕ) (X : ℕ) : ℝ → ℝ := plf axL fun a => ((lane X a : ℝ) - (B.getD a 0 : ℕ)) / 2 ^ 50

/-- One side of an edge: series `H`, vector `X`, tables of the side functions. -/
structure Side (p : Pr) (H : List ℕ) (BS BL : List ℕ) : Prop where
  len : H.length ≤ N
  S : chkS p (K.sum H) H rowS BS = true
  L : chkL p (K.sum H) H rowL BL = true

include TT in
theorem rho_S {i : ℕ} (hi : i < 40) : ((rx (rowS.getD i r0).x : ℕ) : ℝ) = 8192 * rho (pt axS i) := by
  have e := TT.S.x i (by rw [lenS]; exact hi)
  show ((Nat.sub _ 3552 : ℕ) : ℝ) = _
  rw [e, sub_eq (lowS i hi)]; unfold rho pt; push_cast; ring
include TT in
theorem rho_L {i : ℕ} (hi : i < 21) : ((rx (rowL.getD i rl0).x : ℕ) : ℝ) = 8192 * rho (pt axL i) := by
  have e := TT.L.x i (by rw [lenL]; exact hi)
  show ((Nat.sub _ 3552 : ℕ) : ℝ) = _
  rw [e, sub_eq (lowL i hi)]; unfold rho pt; push_cast; ring

theorem lane_zero (t : ℕ) : lane 0 t = 0 := by rw [lane_eq, Nat.zero_div, Nat.zero_mod]

/-! ### Three short sides -/
include TT in
theorem nodeS (p : Pr) {i j k : ℕ} (hi : i < 40) (hj : j < 40) (hk : k < 40) (m : ℕ) (s : Sl) :
    ((combL p m s ((cl cfS).getD i c0) (40 * j + k) : ℕ) : ℝ) / 2 ^ 50 ≤ m / 2 ^ 20 * ((lane s.a (40 * j + k) : ℕ) / 2 ^ 30) +
      2 * (p.k / 2 ^ 20 : ℝ) * (((rowS.getD i r0).g : ℝ) / 2 ^ 16 * (rho (pt axS j) + rho (pt axS k)) +
        rho (pt axS i) * (((rowS.getD j r0).g : ℝ) / 2 ^ 16 + ((rowS.getD k r0).g : ℝ) / 2 ^ 16) +
        (((rowS.getD j r0).g : ℝ) / 2 ^ 16 * rho (pt axS k) + rho (pt axS j) * (((rowS.getD k r0).g : ℝ) / 2 ^ 16))) := by
  obtain ⟨h, e1, e2, e3, e4, e5⟩ := K.cSall i hi
  have h1 := allL_get h (j := j) hj r0
  have h2 := allL_get h1 (j := k) hk r0
  simp only [zero_add] at h2
  have h3 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h2)
  have a1 := rho_S TT hi
  have a2 := rho_S TT hj
  have a3 := rho_S TT hk
  simp only [combL, e1, e2, e3, e4, e5, lane_zero, mul_zero, add_zero]
  simp only [Nat.mul_eq, Nat.add_eq] at h3
  change ((lane ((cl cfS).getD i c0).x (40 * j + k) : ℕ) : ℝ) ≤ _ at h3
  push_cast at h3 ⊢
  change _ ≤ (4 : ℝ) * (((rowS.getD i r0).g : ℝ) * (((rx (rowS.getD j r0).x : ℕ) : ℝ) + ((rx (rowS.getD k r0).x : ℕ) : ℝ)) +
    (((rx (rowS.getD i r0).x : ℕ) : ℝ) * (((rowS.getD j r0).g : ℝ) + ((rowS.getD k r0).g : ℝ)) +
      (((rowS.getD j r0).g : ℝ) * ((rx (rowS.getD k r0).x : ℕ) : ℝ) + ((rx (rowS.getD j r0).x : ℕ) : ℝ) * ((rowS.getD k r0).g : ℝ)))) at h3
  rw [a1, a2, a3] at h3
  have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) p.k)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The box of the short and the long sides, as products of unit vectors. -/
def boxS : Set ℝ := Set.Icc (pt axS 0) (pt axS 39)
def boxL : Set ℝ := Set.Icc (pt axL 0) (pt axL 20)
theorem boxS_pos {x : ℝ} (h : x ∈ boxS) : 0 < x := lt_of_lt_of_le (by
  have := lowS 0 (by norm_num)
  exact div_pos (by exact_mod_cast (by omega : 0 < (nd axS 0).x)) (by norm_num)) h.1
theorem boxL_pos {x : ℝ} (h : x ∈ boxL) : 0 < x := lt_of_lt_of_le (by
  have := lowL 0 (by norm_num)
  exact div_pos (by exact_mod_cast (by omega : 0 < (nd axL 0).x)) (by norm_num)) h.1

/-- The bound of a face. -/
def bd (k : ℕ) : ℝ := (9223372036854775808 - k) / 2 ^ 50 - 384

theorem side_bd (S X : ℕ) (a : ℝ) : ((S : ℕ) : ℝ) / 2 ^ 50 - 128 + (a - (S : ℕ)) / 2 ^ 50 = a / 2 ^ 50 - 128 := by ring
variable (φ) in
/-- The property of the side functions of an edge on one interval of the short axis, of the long axis. -/
def SdS (p : Pr) (H BS : List ℕ) (i : ℕ) : Prop :=
  SideP axS i (sideS φ axS rowS H (p.k / 2 ^ 20)) (fun a => (BS.getD a 0 : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) 0
variable (φ) in
def SdL (p : Pr) (H BL : List ℕ) (i : ℕ) : Prop :=
  SideP axL i (sideL φ axL rowL H p) (fun a => (BL.getD a 0 : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) (quoC axL rowL p i)
include TT in
theorem Side.sdS {p : Pr} {H S L : List ℕ} (s : Side (N := N) p H S L) {i : ℕ} (hi : i + 1 < axS.length) : SdS φ p H S i := chkS_sound TT.S s.len s.S hi
include TT in
theorem Side.sdL {p : Pr} {H S L : List ℕ} (s : Side (N := N) p H S L) {i : ℕ} (hi : i + 1 < axL.length) : SdL φ p H L i := chkL_sound TT.L s.len s.L hi
include TT in
theorem SdS.tr {p : Pr} {H S : List ℕ} {i : ℕ} (s : SdS φ p H S i) (X : ℕ) (hi : i + 1 < axS.length) :
    SideP axS i (fun u => sideS φ axS rowS H (p.k / 2 ^ 20) u + trS S X u) (fun a => (lane X (21 + a) : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) 0 := by
  have := SideP.add_pl TT.S.ax hi s fun a => ((lane X (21 + a) : ℝ) - (S.getD a 0 : ℕ)) / 2 ^ 50
  simp only [side_bd _ X] at this
  exact this
include TT in
theorem SdL.tr {p : Pr} {H L : List ℕ} {i : ℕ} (s : SdL φ p H L i) (X : ℕ) (hi : i + 1 < axL.length) :
    SideP axL i (fun u => sideL φ axL rowL H p u + trL L X u) (fun a => (lane X a : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) (quoC axL rowL p i) := by
  have := SideP.add_pl TT.L.ax hi s fun a => ((lane X a : ℝ) - (L.getD a 0 : ℕ)) / 2 ^ 50
  simp only [side_bd _ X] at this
  exact this

/-- A lane inequality in real numbers. -/
theorem lane_real {p : Pr} {m : ℕ} {s : Sl} {c : Cl} {f : Fa} {t κ X1 X2 X3 : ℕ} {P : ℝ}
    (h : 9223372036854775808 ≤ f.d1 * lane s.t1 t + (f.d2 * lane s.t2 t + (f.d3 * lane s.t3 t + (combL p m s c t + (X2 + (X3 + κ) + X1)))))
    (hP : ((combL p m s c t : ℕ) : ℝ) / 2 ^ 50 ≤ m / 2 ^ 20 * ((lane s.a t : ℕ) / 2 ^ 30) + P) :
    bd κ ≤ (m / 2 ^ 20 : ℝ) * ((lane s.a t : ℕ) / 2 ^ 30) + (f.d1 / 2 ^ 20 : ℝ) * ((lane s.t1 t : ℕ) / 2 ^ 30) +
      (f.d2 / 2 ^ 20 : ℝ) * ((lane s.t2 t : ℕ) / 2 ^ 30) + (f.d3 / 2 ^ 20 : ℝ) * ((lane s.t3 t : ℕ) / 2 ^ 30) +
      ((X1 : ℝ) / 2 ^ 50 - 128) + ((X2 : ℝ) / 2 ^ 50 - 128) + ((X3 : ℝ) / 2 ^ 50 - 128) + P := by
  have g := (Nat.cast_le (α := ℝ)).mpr h
  unfold bd
  generalize combL p m s c t = Q at *
  push_cast at g
  rw [div_le_iff₀ (by positivity)] at hP
  rw [← sub_nonneg]
  have : 0 ≤ (((m / 2 ^ 20 : ℝ) * ((lane s.a t : ℕ) / 2 ^ 30) + P) * 2 ^ 50 - Q) / 2 ^ 50 +
      ((f.d1 * (lane s.t1 t : ℕ) + (f.d2 * (lane s.t2 t : ℕ) + (f.d3 * (lane s.t3 t : ℕ) + (Q + (X2 + (X3 + κ) + X1)))) : ℝ) - 9223372036854775808) / 2 ^ 50 :=
    add_nonneg (div_nonneg (sub_nonneg.mpr hP) (by positivity)) (div_nonneg (sub_nonneg.mpr g) (by positivity))
  refine this.trans (le_of_eq ?_)
  ring

/-- Values of the charge factor at the nodes. -/
def gv (i : ℕ) : ℝ := ((rowS.getD i r0).g : ℝ) / 2 ^ 16
include TT in
theorem lin_g {i : ℕ} (hi : i + 1 < axS.length) : Lin axS i g0 gv := Lin.pl TT.S.ax gv hi

include TT in
theorem listS {p : Pr} {m : ℕ} {l : List Fa} (h : allS p m rawS cfS c40 mX bX top40 l = true) (hm : m ≤ p.lam) {f : Fa} (hf : f ∈ l)
    {H1 H2 H3 S1 S2 S3 : List ℕ} {i j k : ℕ} (hi : i + 1 < axS.length) (hj : j + 1 < axS.length) (hk : k + 1 < axS.length)
    (s1 : SdS φ p H1 S1 i) (s2 : SdS φ p H2 S2 j) (s3 : SdS φ p H3 S3 k)
    {x y z : ℝ} (ix : x ∈ Set.Icc (pt axS i) (pt axS (i+1))) (jy : y ∈ Set.Icc (pt axS j) (pt axS (j+1))) (kz : z ∈ Set.Icc (pt axS k) (pt axS (k+1))) : 0 < Δ x y z ∧
    bd f.k ≤ (sideS φ axS rowS H1 (p.k / 2 ^ 20) x + trS S1 f.x1 x) + (sideS φ axS rowS H2 (p.k / 2 ^ 20) y + trS S2 f.x2 y) +
      (sideS φ axS rowS H3 (p.k / 2 ^ 20) z + trS S3 f.x3 z) + PS (p.k / 2 ^ 20) g0 x y z +
      ((m / 2 ^ 20 + f.d1 / 2 ^ 20 : ℝ) * angle x y z + (m / 2 ^ 20 + f.d2 / 2 ^ 20) * angle y x z + (m / 2 ^ 20 + f.d3 / 2 ^ 20) * angle z x y) := by
  have F := ((allS_sound constP tabS h).2 f hf).2
  have ax := TT.S.ax
  have hx : x ∈ boxS := cell_box ax (n := 38) lenS hi ix
  have hy : y ∈ boxS := cell_box ax (n := 38) lenS hj jy
  have hz : z ∈ boxS := cell_box ax (n := 38) lenS hk kz
  have hV : ∀ a < axS.length, ∀ b < axS.length, ∀ c < axS.length, True →
      bd f.k ≤ (m / 2 ^ 20 : ℝ) * ((lane (Sa a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d1 / 2 ^ 20 : ℝ) * ((lane (St1 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        (f.d2 / 2 ^ 20 : ℝ) * ((lane (St2 a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d3 / 2 ^ 20 : ℝ) * ((lane (St3 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        ((lane f.x1 (21 + a) : ℝ) / 2 ^ 50 - 128) + ((lane f.x2 (21 + b) : ℝ) / 2 ^ 50 - 128) + ((lane f.x3 (21 + c) : ℝ) / 2 ^ 50 - 128) +
        2 * (p.k / 2 ^ 20 : ℝ) * (gv a * (rho (pt axS b) + rho (pt axS c)) + rho (pt axS a) * (gv b + gv c) +
          (gv b * rho (pt axS c) + rho (pt axS b) * gv c)) := by
    intro a ha b hb c hc _
    have g := F a ha b hb c hc
    have P := nodeS TT p ha hb hc m ((rl rawS).getD a s0)
    unfold FaceLe at g
    rw [rlS a ha] at g P
    exact lane_real (s := ⟨Sa a, St1 a, St2 a, St3 a⟩) (c := (cl cfS).getD a c0) (t := 40 * b + c) g P
  have hP :=
    PS_tri (k := (p.k / 2 ^ 20 : ℝ)) (g := g0) (i := i) (j := j) (n := k) (lin_g TT hi) (lin_g TT hj) (lin_g TT hk) (Lin.rho ax hi) (Lin.rho ax hj) (Lin.rho ax hk)
  have hm' : (m : ℝ) / 2 ^ 20 ≤ p.lam / 2 ^ 20 := div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact face_at (e1 := 0) (e2 := 0) (e3 := 0) gridS (Λ := p.lam / 2 ^ 20) (by positivity) (by positivity) (by positivity) (by positivity) hm' hi hj hk
    (s1.tr TT f.x1 hi) (s2.tr TT f.x2 hj) (s3.tr TT f.x3 hk) hP hV ix jy kz
    fun _ _ _ _ _ _ => trivial

/-! ### A long first side -/
theorem s1024 : ∀ i < 21, (rowL.getD i rl0).s ≤ 1024 := by decide +kernel
/-- The products at the nodes, long-short-short. -/
def vM (p : Pr) (a b c : ℕ) : ℝ := 2 * (p.k / 2 ^ 20 : ℝ) * (rho (pt axL a) * (gv b + gv c) + (gv b * rho (pt axS c) + rho (pt axS b) * gv c)) +
  2 * p.kf (rowL.getD a rl0) * (rho (pt axS b) + rho (pt axS c)) +
  p.mf (rowL.getD a rl0) * (4 + ((lane (K.Mq a) (40 * b + c) : ℕ) - 4194304 : ℝ) / 2 ^ 20)
/-- The products at the nodes, long-long-short. -/
def vD (p : Pr) (a b c : ℕ) : ℝ := 2 * (p.k / 2 ^ 20 : ℝ) * (gv c * (rho (pt axL a) + rho (pt axL b))) +
  2 * p.kf (rowL.getD a rl0) * (rho (pt axL b) + rho (pt axS c)) + 2 * p.kf (rowL.getD b rl0) * (rho (pt axL a) + rho (pt axS c)) +
  (p.mf (rowL.getD a rl0) * (4 + ((lane (K.Dq a) (40 * b + c) : ℕ) - 4194304 : ℝ) / 2 ^ 20) +
   p.mf (rowL.getD b rl0) * (4 + ((lane (K.Dq b) (40 * a + c) : ℕ) - 4194304 : ℝ) / 2 ^ 20))

theorem rk0 : (⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩, 0⟩ : RQ) = ⟨rl0, 0⟩ := rfl
include TT in
theorem nodeM (p : Pr) {i j k : ℕ} (hi : i < 21) (hj : j < 40) (hk : k < 40) (m : ℕ) (s : Sl) :
    ((combL p m s ((cl cfL).getD i c0) (40 * (21 + j) + k) : ℕ) : ℝ) / 2 ^ 50 ≤
      m / 2 ^ 20 * ((lane s.a (40 * (21 + j) + k) : ℕ) / 2 ^ 30) + vM p i j k := by
  have h1 := allL_get (K.cLall i hi).1 (j := j) hj r0
  have h2 := allL_get h1 (j := k) hk r0
  simp only [zero_add] at h2
  have a1 := rho_L TT hi
  have a2 := rho_S TT hj
  have a3 := rho_S TT hk
  have h2 : cMn (rowL.getD i rl0) (rowS.getD j r0) (rowS.getD k r0) (lane ((cl cfL).getD i c0).x (40 * (21 + j) + k))
    (lane ((cl cfL).getD i c0).y0 (40 * (21 + j) + k)) (lane ((cl cfL).getD i c0).y1 (40 * (21 + j) + k)) (lane ((cl cfL).getD i c0).z0 (40 * (21 + j) + k))
    (lane ((cl cfL).getD i c0).z1 (40 * (21 + j) + k)) (lane ((cl cfL).getD i c0).z2 (40 * (21 + j) + k)) (lane (K.Mq i) (40 * j + k)) = true := h2
  unfold vM gv K.Pr.kf K.Pr.mf
  generalize (cl cfL).getD i c0 = c at *
  generalize lane (K.Mq i) (40 * j + k) = q at *
  generalize rowL.getD i rl0 = r at *
  generalize rowS.getD j r0 = a at *
  generalize rowS.getD k r0 = b at *
  generalize 40 * (21 + j) + k = t at *
  simp only [cMn, Bool.and_eq_true] at h2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  have g1 := Nat.mul_le_mul_left p.k (Nat.le_of_ble_eq_true g1)
  have g2 := Nat.mul_le_mul_left p.b0 (Nat.le_of_ble_eq_true g2)
  have g3 := Nat.mul_le_mul_left p.b1 (Nat.le_of_ble_eq_true g3)
  have g4 := Nat.mul_le_mul_left p.m0 (Nat.le_of_ble_eq_true g4)
  have g5 := Nat.mul_le_mul_left p.m1 (Nat.le_of_ble_eq_true g5)
  have g6 := Nat.mul_le_mul_left p.m2 (Nat.le_of_ble_eq_true g6)
  have T := (Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add g1 (Nat.add_le_add g2 (Nat.add_le_add g3 (Nat.add_le_add g4 (Nat.add_le_add g5 g6)))))
  simp only [combL, Pr.kk, Pr.bb, Pr.mm, Nat.mul_eq, Nat.add_eq] at T ⊢
  generalize Nat.sub 1024 r.s = s' at *
  push_cast at T ⊢
  rw [a1, a2, a3] at T
  rw [div_le_iff₀ (by positivity)]
  linarith
include TT in
theorem nodeD (p : Pr) {i j k : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 40) (m : ℕ) (s : Sl) :
    ((combL p m s ((cl cfL).getD i c0) (40 * j + k) : ℕ) : ℝ) / 2 ^ 50 ≤
      m / 2 ^ 20 * ((lane s.a (40 * j + k) : ℕ) / 2 ^ 30) + vD p i j k := by
  have h1 := allL_get (K.cLall i hi).2 (j := j) hj ⟨rl0, 0⟩
  have h2 := allL_get h1 (j := k) hk r0
  simp only [zero_add] at h2
  have a1 := rho_L TT hi
  have a2 := rho_L TT hj
  have a3 := rho_S TT hk
  have h2 : cDn (rowL.getD i rl0) (K.rowQ.getD j ⟨rl0, 0⟩).r (rowS.getD k r0) (lane ((cl cfL).getD i c0).x (40 * j + k))
    (lane ((cl cfL).getD i c0).y0 (40 * j + k)) (lane ((cl cfL).getD i c0).y1 (40 * j + k)) (lane ((cl cfL).getD i c0).z0 (40 * j + k))
    (lane ((cl cfL).getD i c0).z1 (40 * j + k)) (lane ((cl cfL).getD i c0).z2 (40 * j + k)) (lane (K.Dq i) (40 * j + k))
    (lane (K.rowQ.getD j ⟨rl0, 0⟩).q (40 * i + k)) = true := h2
  rw [show K.rowQ.getD j ⟨rl0, 0⟩ = ⟨rowL.getD j rl0, K.Dq j⟩ from K.rowQ_get j hj] at h2
  simp only at h2
  unfold vD gv K.Pr.kf K.Pr.mf
  generalize (cl cfL).getD i c0 = c at *
  generalize lane (K.Dq i) (40 * j + k) = q at *
  generalize lane (K.Dq j) (40 * i + k) = q' at *
  generalize rowL.getD i rl0 = r at *
  generalize rowL.getD j rl0 = a at *
  generalize rowS.getD k r0 = b at *
  generalize 40 * j + k = t at *
  simp only [cDn, Bool.and_eq_true] at h2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  have g1 := Nat.mul_le_mul_left p.k (Nat.le_of_ble_eq_true g1)
  have g2 := Nat.mul_le_mul_left p.b0 (Nat.le_of_ble_eq_true g2)
  have g3 := Nat.mul_le_mul_left p.b1 (Nat.le_of_ble_eq_true g3)
  have g4 := Nat.mul_le_mul_left p.m0 (Nat.le_of_ble_eq_true g4)
  have g5 := Nat.mul_le_mul_left p.m1 (Nat.le_of_ble_eq_true g5)
  have g6 := Nat.mul_le_mul_left p.m2 (Nat.le_of_ble_eq_true g6)
  have T := (Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add g1 (Nat.add_le_add g2 (Nat.add_le_add g3 (Nat.add_le_add g4 (Nat.add_le_add g5 g6)))))
  simp only [combL, Pr.kk, Pr.bb, Pr.mm, Nat.mul_eq, Nat.add_eq] at T ⊢
  generalize Nat.sub 1024 r.s = s' at *
  generalize Nat.sub 1024 a.s = s'' at *
  push_cast at T ⊢
  rw [a1, a2, a3] at T
  rw [div_le_iff₀ (by positivity)]
  linarith
end T21.Face
#print axioms T21.Face.listS
#print axioms T21.Face.nodeM
#print axioms T21.Face.nodeD
