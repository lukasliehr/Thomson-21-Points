import T21.FaceLive

/-! # Lower bounds of the face functions with one or two long sides -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

variable {φ : ℕ → ℝ → ℝ} {N : ℕ} (TT : Tabs φ N)

/-- Values of the factor of the quotient at the nodes. -/
def mv (p : Pr) (i : ℕ) : ℝ := p.mf (rowL.getD i rl0)
theorem mv_nonneg (p : Pr) (i : ℕ) : 0 ≤ mv p i := div_nonneg (Nat.cast_nonneg _) (by positivity)
theorem far_S {j : ℕ} (hj : j + 1 < axS.length) : (6502 / 16384 : ℝ) ≤ 2 - 2 * pt axS (j+1) := by
  have : ((nd axS (j+1)).x : ℝ) ≤ 13133 := by exact_mod_cast topS (j+1) hj
  unfold pt; linarith
theorem far_L {j : ℕ} (hj : j + 1 < axL.length) : (6502 / 16384 : ℝ) ≤ 2 - 2 * pt axL (j+1) := by
  have : ((nd axL (j+1)).x : ℝ) ≤ 13133 := by exact_mod_cast topL (j+1) hj
  unfold pt; linarith
theorem mv_drop (p : Pr) (i : ℕ) : mv p i - mv p (i+1) ≤ (Nat.sub (p.mm (rowL.getD i rl0).B0 (rowL.getD i rl0).B1 (rowL.getD i rl0).B2)
    (p.mm (rowL.getD (i+1) rl0).B0 (rowL.getD (i+1) rl0).B1 (rowL.getD (i+1) rl0).B2) : ℕ) / 2 ^ 30 := by
  have := sub_ge (p.mm (rowL.getD i rl0).B0 (rowL.getD i rl0).B1 (rowL.getD i rl0).B2)
    (p.mm (rowL.getD (i+1) rl0).B0 (rowL.getD (i+1) rl0).B1 (rowL.getD (i+1) rl0).B2)
  unfold mv K.Pr.mf
  rw [← sub_div]; exact div_le_div_of_nonneg_right this (by positivity)

/-- quotient values: one long side, two long sides -/
def qM (a b c : ℕ) : ℝ := ((lane (K.Mq a) (40 * b + c) : ℕ) - 4194304 : ℝ) / 2 ^ 20
def qD (a b c : ℕ) : ℝ := ((lane (K.Dq a) (40 * b + c) : ℕ) - 4194304 : ℝ) / 2 ^ 20

include TT in
theorem quot_M (p : Pr) {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) :
    Tri axL axS axS i j k (fun x y z => -(fm p x * quo x y z)) (fun a b c => mv p a * qM a b c) (quoC axL rowL p i) 0 0 := by
  refine Tri.quot TT.L.ax TT.S.ax TT.S.ax hi hj hk (mv_nonneg p) (fun a b c ha hb hc => ?_) (by norm_num) (far_S hj) (far_S hk) (by positivity) (mv_drop p i)
  rw [lenL] at hi; rw [lenS] at hj hk
  obtain ⟨h, q⟩ := K.quoM a (by omega)
  exact quo_low (lt_of_le_of_lt (topL a (by omega)) (by norm_num)) TT.S.ax TT.S.ax q (by rw [lenS]; omega) (by rw [lenS]; omega) _
include TT in
theorem quot_D (p : Pr) {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axL.length) (hk : k + 1 < axS.length) :
    Tri axL axL axS i j k (fun x y z => -(fm p x * quo x y z)) (fun a b c => mv p a * qD a b c) (quoC axL rowL p i) 0 0 := by
  refine Tri.quot TT.L.ax TT.L.ax TT.S.ax hi hj hk (mv_nonneg p) (fun a b c ha hb hc => ?_) (by norm_num) (far_L hj) (far_S hk) (by positivity) (mv_drop p i)
  rw [lenL] at hi hj; rw [lenS] at hk
  obtain ⟨h, q⟩ := K.quoD a (by omega)
  exact quo_low (lt_of_le_of_lt (topL a (by omega)) (by norm_num)) TT.L.ax TT.S.ax q (by rw [lenL]; omega) (by rw [lenS]; omega) _

def Kv (p : Pr) (i : ℕ) : ℝ := p.kf (rowL.getD i rl0)
include TT in
theorem lin_K (p : Pr) {i : ℕ} (hi : i + 1 < axL.length) : Lin axL i (fK p) (Kv p) := Lin.pl TT.L.ax (Kv p) hi
include TT in
theorem lin_m (p : Pr) {i : ℕ} (hi : i + 1 < axL.length) : Lin axL i (fm p) (mv p) := Lin.pl TT.L.ax (mv p) hi

theorem boxS_le {x : ℝ} (h : x ∈ boxS) : x ≤ 1 := h.2.trans (by
  have : ((nd axS 39).x : ℝ) ≤ 13133 := by exact_mod_cast topS 39 (by norm_num)
  unfold pt; linarith)
theorem idx (b c : ℕ) : 40 * (21 + b) + c = 840 + (40 * b + c) := by ring
theorem W0_eq : W0 = 18446744073709551616 ^ 840 := constP.W

include TT in
/-- One long side. -/
theorem listM {p : Pr} {m : ℕ} {l : List Fa} (h : allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l = true) (hm : m ≤ p.lam) {f : Fa} (hf : f ∈ l)
    {H1 H2 H3 L1 S2 S3 : List ℕ} {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axS.length) (hk : k + 1 < axS.length)
    (s1 : SdL φ p H1 L1 i) (s2 : SdS φ p H2 S2 j) (s3 : SdS φ p H3 S3 k)
    {x y z : ℝ} (ix : x ∈ Set.Icc (pt axL i) (pt axL (i+1))) (jy : y ∈ Set.Icc (pt axS j) (pt axS (j+1))) (kz : z ∈ Set.Icc (pt axS k) (pt axS (k+1))) (hc : Circ (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z))) : 0 < Δ x y z ∧
    bd f.k ≤ (sideL φ axL rowL H1 p x + trL L1 f.x1 x) + (sideS φ axS rowS H2 (p.k / 2 ^ 20) y + trS S2 f.x2 y) +
      (sideS φ axS rowS H3 (p.k / 2 ^ 20) z + trS S3 f.x3 z) + PM (p.k / 2 ^ 20) g0 (fK p) (fm p) x y z +
      ((m / 2 ^ 20 + f.d1 / 2 ^ 20 : ℝ) * angle x y z + (m / 2 ^ 20 + f.d2 / 2 ^ 20) * angle y x z + (m / 2 ^ 20 + f.d3 / 2 ^ 20) * angle z x y) := by
  have F := ((allL_sound constP tabL h).2 f hf).2
  have ax := TT.S.ax
  have al := TT.L.ax
  have hx : x ∈ boxL := cell_box al (n := 19) lenL hi ix
  have hy : y ∈ boxS := cell_box ax (n := 38) lenS hj jy
  have hz : z ∈ boxS := cell_box ax (n := 38) lenS hk kz
  have hV : ∀ a < axL.length, ∀ b < axS.length, ∀ c < axS.length, LvM a b c →
      bd f.k ≤ (m / 2 ^ 20 : ℝ) * ((lane (Ma a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d1 / 2 ^ 20 : ℝ) * ((lane (Mt1 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        (f.d2 / 2 ^ 20 : ℝ) * ((lane (Mt2 a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d3 / 2 ^ 20 : ℝ) * ((lane (Mt3 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        ((lane f.x1 a : ℝ) / 2 ^ 50 - 128) + ((lane f.x2 (21 + b) : ℝ) / 2 ^ 50 - 128) + ((lane f.x3 (21 + c) : ℝ) / 2 ^ 50 - 128) +
        (2 * (p.k / 2 ^ 20 : ℝ) * (rho (pt axL a) * (gv b + gv c) + (gv b * rho (pt axS c) + rho (pt axS b) * gv c)) +
          2 * Kv p a * (rho (pt axS b) + rho (pt axS c)) + mv p a * (4 + qM a b c)) := by
    intro a ha b hb c hc lv
    rw [lenL] at ha; rw [lenS] at hb hc
    have g := F a ha (21 + b) (by omega) c hc
    have P := nodeM TT p ha hb hc m ((rl rawL).getD a s0)
    unfold FaceLe at g
    rw [if_neg (by omega)] at g
    have r := lane_real g P
    obtain ⟨d0, d1, d2, d3⟩ := Dlt a ha
    rw [rlL a ha, W0_eq] at r
    simp only [idx, (lane_join d0 _).2, (lane_join d1 _).2, (lane_join d2 _).2, (lane_join d3 _).2] at r
    rw [(live_eq ha hb hc lv).1, (live_eq ha hb hc lv).2] at r
    exact r
  have hP :=
    PM_tri (k := (p.k / 2 ^ 20 : ℝ)) (i := i) (j := j) (n := k) (lin_g TT hj) (lin_g TT hk) (Lin.rho al hi) (Lin.rho ax hj) (Lin.rho ax hk)
      (lin_K TT p hi) (lin_m TT p hi) (quot_M TT p hi hj hk)
  have hm' : (m : ℝ) / 2 ^ 20 ≤ p.lam / 2 ^ 20 := div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact face_at (e1 := quoC axL rowL p i) (e2 := 0) (e3 := 0) gridM (Λ := p.lam / 2 ^ 20) (by positivity) (by positivity) (by positivity) (by positivity) hm' hi hj hk
    (s1.tr TT f.x1 hi) (s2.tr TT f.x2 hj) (s3.tr TT f.x3 hk) hP hV ix jy kz
    (live_cell hi hj hk ix jy kz (boxS_le hy) (boxS_le hz) hc)

include TT in
/-- Two long sides. -/
theorem listD {p : Pr} {m : ℕ} {l : List Fa} (h : allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l = true) (hm : m ≤ p.lam) {f : Fa} (hf : f ∈ l)
    {H1 H2 H3 L1 L2 S3 : List ℕ} {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axL.length) (hk : k + 1 < axS.length)
    (s1 : SdL φ p H1 L1 i) (s2 : SdL φ p H2 L2 j) (s3 : SdS φ p H3 S3 k)
    {x y z : ℝ} (ix : x ∈ Set.Icc (pt axL i) (pt axL (i+1))) (jy : y ∈ Set.Icc (pt axL j) (pt axL (j+1))) (kz : z ∈ Set.Icc (pt axS k) (pt axS (k+1))) : 0 < Δ x y z ∧
    bd f.k' ≤ (sideL φ axL rowL H1 p x + trL L1 f.x1 x) + (sideL φ axL rowL H2 p y + trL L2 f.x2 y) +
      (sideS φ axS rowS H3 (p.k / 2 ^ 20) z + trS S3 f.x3 z) + PD (p.k / 2 ^ 20) g0 (fK p) (fm p) x y z +
      ((m / 2 ^ 20 + f.d1 / 2 ^ 20 : ℝ) * angle x y z + (m / 2 ^ 20 + f.d2 / 2 ^ 20) * angle y x z + (m / 2 ^ 20 + f.d3 / 2 ^ 20) * angle z x y) := by
  have F := ((allL_sound constP tabL h).2 f hf).2
  have ax := TT.S.ax
  have al := TT.L.ax
  have hx : x ∈ boxL := cell_box al (n := 19) lenL hi ix
  have hy : y ∈ boxL := cell_box al (n := 19) lenL hj jy
  have hz : z ∈ boxS := cell_box ax (n := 38) lenS hk kz
  have hV : ∀ a < axL.length, ∀ b < axL.length, ∀ c < axS.length, True →
      bd f.k' ≤ (m / 2 ^ 20 : ℝ) * ((lane (Da a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d1 / 2 ^ 20 : ℝ) * ((lane (Dt1 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        (f.d2 / 2 ^ 20 : ℝ) * ((lane (Dt2 a) (40 * b + c) : ℕ) / 2 ^ 30) + (f.d3 / 2 ^ 20 : ℝ) * ((lane (Dt3 a) (40 * b + c) : ℕ) / 2 ^ 30) +
        ((lane f.x1 a : ℝ) / 2 ^ 50 - 128) + ((lane f.x2 b : ℝ) / 2 ^ 50 - 128) + ((lane f.x3 (21 + c) : ℝ) / 2 ^ 50 - 128) +
        (2 * (p.k / 2 ^ 20 : ℝ) * (gv c * (rho (pt axL a) + rho (pt axL b))) + 2 * Kv p a * (rho (pt axL b) + rho (pt axS c)) +
          2 * Kv p b * (rho (pt axL a) + rho (pt axS c)) + (mv p a * (4 + qD a b c) + mv p b * (4 + qD b a c))) := by
    intro a ha b hb c hc _
    rw [lenL] at ha hb; rw [lenS] at hc
    have g := F a ha b (by omega) c hc
    have P := nodeD TT p ha hb hc m ((rl rawL).getD a s0)
    unfold FaceLe at g
    rw [if_pos hb] at g
    have r := lane_real g P
    obtain ⟨d0, d1, d2, d3⟩ := Dlt a ha
    have lt : 40 * b + c < 840 := by omega
    rw [rlL a ha, W0_eq] at r
    simp only [(lane_join d0 _).1 lt, (lane_join d1 _).1 lt, (lane_join d2 _).1 lt, (lane_join d3 _).1 lt] at r
    exact r
  have hP :=
    PD_tri (k := (p.k / 2 ^ 20 : ℝ)) (i := i) (j := j) (n := k) (lin_g TT hk) (Lin.rho al hi) (Lin.rho al hj) (Lin.rho ax hk)
      (lin_K TT p hi) (lin_K TT p hj) (lin_m TT p hi) (lin_m TT p hj) (quot_D TT p hi hj hk) (quot_D TT p hj hi hk).swap
  have hm' : (m : ℝ) / 2 ^ 20 ≤ p.lam / 2 ^ 20 := div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact face_at (e1 := quoC axL rowL p i) (e2 := quoC axL rowL p j) (e3 := 0) gridD (Λ := p.lam / 2 ^ 20) (by positivity) (by positivity) (by positivity) (by positivity) hm' hi hj hk
    (s1.tr TT f.x1 hi) (s2.tr TT f.x2 hj) (s3.tr TT f.x3 hk) hP hV ix jy kz
    fun _ _ _ _ _ _ => trivial
end T21.Face
#print axioms T21.Face.quot_M
#print axioms T21.Face.listM
#print axioms T21.Face.listD
