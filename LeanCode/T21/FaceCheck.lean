import T21.FaceLoop

/-! # Soundness of the check of a list of faces, in integers -/
namespace T21.Face
open K

/-! ### The vectors of the sides -/
theorem p1344 : (2 : ℕ) ^ 1344 = 18446744073709551616 ^ 21 := by
  rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, ← pow_mul]
theorem lane_shift (x j : ℕ) : lane (Nat.shiftRight x 1344) j = lane x (21 + j) := by
  show lane (x >>> 1344) j = _
  rw [lane_eq, lane_eq, Nat.shiftRight_eq_div_pow, p1344, Nat.div_div_eq_div_mul, ← pow_add]
theorem shift_lt {x : ℕ} (h : x < 18446744073709551616 ^ 61) : Nat.shiftRight x 1344 < 18446744073709551616 ^ 40 := by
  show x >>> 1344 < _
  rw [Nat.shiftRight_eq_div_pow, p1344]
  exact Nat.div_lt_of_lt_mul (by rwa [← pow_add])
theorem lane_low (x : ℕ) {j : ℕ} (hj : j < 21) : lane (Nat.mod x (Nat.pow 2 1344)) j = lane x j := by
  show lane (x % 2 ^ 1344) j = _
  rw [lane_eq, lane_eq, show (2 : ℕ) ^ 1344 = 18446744073709551616 ^ j * 18446744073709551616 ^ (21 - j) by
    rw [← pow_add, Nat.add_sub_cancel' hj.le, p1344], Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
theorem low_lt (x : ℕ) : Nat.mod x (Nat.pow 2 1344) < 18446744073709551616 ^ 21 := by
  show x % 2 ^ 1344 < _
  rw [p1344]
  exact Nat.mod_lt _ (by positivity)

/-- The constants of the check. -/
structure CP (c c' : Cn) (mX bX W top rp' top' : ℕ) : Prop where
  c : CnP c 40
  c' : CnP c' 21
  mX : mX = (18446744073709551616 - 2 ^ 58) * geo 18446744073709551616 61
  bX : bX < 18446744073709551616 ^ 61
  W : W = 18446744073709551616 ^ (21 * 40)
  top : top = mat 40 40 fun _ _ => 9223372036854775808
  rp' : rp' = mat 61 40 fun _ _ => 1
  top' : top' = mat 61 40 fun _ _ => 9223372036854775808

/-- A vector of a side: 61 lanes below `2^58`. -/
def VecP (x : ℕ) : Prop := x < 18446744073709551616 ^ 61 ∧ ∀ i < 61, lane x i < 288230376151711744
theorem xOK_sound {mX bX x : ℕ} (h1 : mX = (18446744073709551616 - 2 ^ 58) * geo 18446744073709551616 61)
    (h2 : bX < 18446744073709551616 ^ 61) (h : xOK mX bX x = true) : VecP x := by
  simp only [xOK, Bool.and_eq_true] at h
  have l := lt_of_le_of_lt (Nat.le_of_ble_eq_true h.1) h2
  refine ⟨l, fun i hi => ?_⟩
  have := small_of_land (b := 58) (by norm_num) l (by rw [← h1]; exact Nat.eq_of_beq_eq_true h.2) i hi
  norm_num at this; exact this

structure FaP (f : Fa) : Prop where
  d1 : f.d1 < 4194304
  d2 : f.d2 < 4194304
  d3 : f.d3 < 4194304
  k : f.k ≤ 9223372036854775808
  k' : f.k' ≤ 9223372036854775808
  x1 : VecP f.x1
  x2 : VecP f.x2
  x3 : VecP f.x3
theorem lt4_sound {x : ℕ} (h : lt4 x = true) : x < 4194304 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h)
theorem faOK_sound {mX bX : ℕ} (h1 : mX = (18446744073709551616 - 2 ^ 58) * geo 18446744073709551616 61)
    (h2 : bX < 18446744073709551616 ^ 61) {f : Fa} (h : faOK mX bX f = true) : FaP f := by
  simp only [faOK, Bool.and_eq_true] at h
  obtain ⟨⟨a, b, c, d, e⟩, x, y, z⟩ := h
  exact ⟨lt4_sound a, lt4_sound b, lt4_sound c, Nat.le_of_ble_eq_true d, Nat.le_of_ble_eq_true e, xOK_sound h1 h2 x, xOK_sound h1 h2 y, xOK_sound h1 h2 z⟩
theorem prOK_sound {p : Pr} {m : ℕ} (h : prOK p m = true) : PrP p m := by
  simp only [prOK, Bool.and_eq_true] at h
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨lt4_sound a, lt4_sound b, lt4_sound c, lt4_sound d, lt4_sound e, lt4_sound f, lt4_sound g⟩

/-- The inequality of the face `f` in lane `t` of slab `i`; `v` is the part of the sides and the bound. -/
def FaceLe (p : Pr) (m : ℕ) (R : Raw) (C : Cf) (f : Fa) (i t v : ℕ) : Prop :=
  9223372036854775808 ≤ f.d1 * lane ((rl R).getD i s0).t1 t + (f.d2 * lane ((rl R).getD i s0).t2 t +
    (f.d3 * lane ((rl R).getD i s0).t3 t + (combL p m ((rl R).getD i s0) ((cl C).getD i c0) t + v)))

variable {c c' : Cn} {mX bX W top rp' top' : ℕ}

/-- Three short sides. -/
theorem allS_sound (H : CP c c' mX bX W top rp' top') {p : Pr} {m : ℕ} {R : Raw} {C : Cf} (hT : TabP R C 40 40) {l : List Fa}
    (h : allS p m R C c mX bX top l = true) : PrP p m ∧ ∀ f ∈ l, FaP f ∧ ∀ i < 40, ∀ j < 40, ∀ k < 40,
      FaceLe p m R C f i (40 * j + k) (lane f.x2 (21 + j) + (lane f.x3 (21 + k) + f.k) + lane f.x1 (21 + i)) := by
  simp only [allS, Bool.and_eq_true] at h
  have hp := prOK_sound h.1
  obtain ⟨T, h1, h2, h3⟩ := mk_sound h.2 (by rw [hT.lr, hT.lc])
  refine ⟨hp, fun f hf => ?_⟩
  have h := allF_sound h1 f hf
  simp only [Bool.and_eq_true] at h
  have F := faOK_sound H.mX H.bX h.1
  refine ⟨F, fun i hi j hj k hk => ?_⟩
  have g : go c.rp top f.d1 f.d2 f.d3 (EE c (Nat.shiftRight f.x2 1344) (Nat.shiftRight f.x3 1344) f.k) T (Nat.shiftRight f.x1 1344) = true := h.2
  have g := go_sound g i (by rw [h2, hT.lr]; exact hi)
  rw [h3 i (by rw [hT.lr]; exact hi)] at g
  have E := EE_eq (k := f.k) H.c le_rfl (shift_lt F.x2.1) (shift_lt F.x3.1) (fun j hj => by rw [lane_shift]; exact F.x2.2 _ (by omega))
  have := slab_lanes hp hT H.c.rp H.top F.d1 F.d2 F.d3 E (fun j hj k hk => by
    rw [lane_shift, lane_shift]
    have := F.x2.2 (21 + j) (by omega)
    have := F.x3.2 (21 + k) (by omega)
    have := F.k
    omega) hi (by rw [lane_shift]; exact F.x1.2 _ (by omega)) g hj hk
  simpa only [FaceLe, lane_shift] using this

/-- The first side is long, `j < 21`: the second side is long, too. -/
theorem allL_sound (H : CP c c' mX bX W top rp' top') {p : Pr} {m : ℕ} {R : Raw} {C : Cf} (hT : TabP R C 21 61) {l : List Fa}
    (h : allL' p m R C c c' mX bX W rp' top' l = true) : PrP p m ∧ ∀ f ∈ l, FaP f ∧ ∀ i < 21, ∀ j < 61, ∀ k < 40,
      FaceLe p m R C f i (40 * j + k) (lane f.x2 j + (lane f.x3 (21 + k) + if j < 21 then f.k' else f.k) + lane f.x1 i) := by
  simp only [allL', Bool.and_eq_true] at h
  have hp := prOK_sound h.1
  obtain ⟨T, h1, h2, h3⟩ := mk_sound h.2 (by rw [hT.lr, hT.lc])
  refine ⟨hp, fun f hf => ?_⟩
  have h := allF_sound h1 f hf
  simp only [Bool.and_eq_true] at h
  have F := faOK_sound H.mX H.bX h.1
  refine ⟨F, fun i hi j hj k hk => ?_⟩
  have g : go rp' top' f.d1 f.d2 f.d3 (EE c' (Nat.mod f.x2 (Nat.pow 2 1344)) (Nat.shiftRight f.x3 1344) f.k' +
    W * EE c (Nat.shiftRight f.x2 1344) (Nat.shiftRight f.x3 1344) f.k) T f.x1 = true := h.2
  have g := go_sound g i (by rw [h2, hT.lr]; exact hi)
  rw [h3 i (by rw [hT.lr]; exact hi)] at g
  have E1 := EE_eq (k := f.k) H.c le_rfl (shift_lt F.x2.1) (shift_lt F.x3.1) (fun j hj => by rw [lane_shift]; exact F.x2.2 _ (by omega))
  have E2 := EE_eq (k := f.k') H.c' (by norm_num) (low_lt f.x2) (shift_lt F.x3.1) (fun j hj => by rw [lane_low _ hj]; exact F.x2.2 _ (by omega))
  have E : EE c' (Nat.mod f.x2 (Nat.pow 2 1344)) (Nat.shiftRight f.x3 1344) f.k' +
      W * EE c (Nat.shiftRight f.x2 1344) (Nat.shiftRight f.x3 1344) f.k =
      mat 61 40 fun j k => lane f.x2 j + (lane f.x3 (21 + k) + if j < 21 then f.k' else f.k) := by
    have A2 : (mat 21 40 fun j i => lane (Nat.mod f.x2 (Nat.pow 2 1344)) j + (lane (Nat.shiftRight f.x3 1344) i + f.k')) =
        mat 21 40 fun j k => lane f.x2 j + (lane f.x3 (21 + k) + if j < 21 then f.k' else f.k) :=
      mat_congr fun j hj k _ => by rw [lane_low _ hj, lane_shift, if_pos hj]
    have A1 : (mat 40 40 fun j i => lane (Nat.shiftRight f.x2 1344) j + (lane (Nat.shiftRight f.x3 1344) i + f.k)) =
        mat 40 40 fun j k => lane f.x2 (21 + j) + (lane f.x3 (21 + k) + if 21 + j < 21 then f.k' else f.k) :=
      mat_congr fun j _ k _ => by rw [lane_shift, lane_shift, if_neg (by omega)]
    rw [E1, E2, A1, A2, H.W]
    exact (mat_append 21 40 40 fun j k => lane f.x2 j + (lane f.x3 (21 + k) + if j < 21 then f.k' else f.k)).symm
  have := slab_lanes hp hT H.rp' H.top' F.d1 F.d2 F.d3 E (fun j hj k hk => by
    have := F.x2.2 j hj
    have := F.x3.2 (21 + k) (by omega)
    have := F.k
    have := F.k'
    split <;> omega) hi (F.x1.2 _ (by omega)) g hj hk
  simpa only [FaceLe] using this

/-! ### Size of the tables -/
theorem tOK_sound {M mT bT x : ℕ} (h1 : mT = (18446744073709551616 - 2 ^ 36) * geo 18446744073709551616 (M * 40))
    (h2 : bT < 18446744073709551616 ^ (M * 40)) (h : tOK mT bT x = true) : Small M x := by
  simp only [tOK, Bool.and_eq_true] at h
  have l := lt_of_le_of_lt (Nat.le_of_ble_eq_true h.1) h2
  refine ⟨l, fun i hi => ?_⟩
  have := small_of_land (b := 36) (by norm_num) l (by rw [← h1]; exact Nat.eq_of_beq_eq_true h.2) i hi
  norm_num at this; exact this
theorem rawOK_sound {M mT bT : ℕ} (h1 : mT = (18446744073709551616 - 2 ^ 36) * geo 18446744073709551616 (M * 40))
    (h2 : bT < 18446744073709551616 ^ (M * 40)) {R : Raw} (h : rawOK mT bT R = true) : ∀ i < (rl R).length,
    Small M ((rl R).getD i s0).a ∧ Small M ((rl R).getD i s0).t1 ∧ Small M ((rl R).getD i s0).t2 ∧ Small M ((rl R).getD i s0).t3 := by
  induction R with
  | nil => simp [rl]
  | cons a t1 t2 t3 R ih =>
    simp only [rawOK, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact ⟨tOK_sound h1 h2 h.1.1, tOK_sound h1 h2 h.1.2.1, tOK_sound h1 h2 h.1.2.2.1, tOK_sound h1 h2 h.1.2.2.2⟩
    | succ i => simpa [rl] using ih h.2 i (by simpa [rl] using hi)
theorem cfOK_sound {M mT bT : ℕ} (h1 : mT = (18446744073709551616 - 2 ^ 36) * geo 18446744073709551616 (M * 40))
    (h2 : bT < 18446744073709551616 ^ (M * 40)) {C : Cf} (h : cfOK mT bT C = true) : ∀ i < (cl C).length,
    Small M ((cl C).getD i c0).x ∧ Small M ((cl C).getD i c0).y0 ∧ Small M ((cl C).getD i c0).y1 ∧
    Small M ((cl C).getD i c0).z0 ∧ Small M ((cl C).getD i c0).z1 ∧ Small M ((cl C).getD i c0).z2 := by
  induction C with
  | nil => simp [cl]
  | cons x y0 y1 z0 z1 z2 C ih =>
    simp only [cfOK, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact ⟨tOK_sound h1 h2 h.1.1, tOK_sound h1 h2 h.1.2.1, tOK_sound h1 h2 h.1.2.2.1, tOK_sound h1 h2 h.1.2.2.2.1,
        tOK_sound h1 h2 h.1.2.2.2.2.1, tOK_sound h1 h2 h.1.2.2.2.2.2⟩
    | succ i => simpa [cl] using ih h.2 i (by simpa [cl] using hi)
theorem tabP_of {M N mT bT : ℕ} (h1 : mT = (18446744073709551616 - 2 ^ 36) * geo 18446744073709551616 (M * 40))
    (h2 : bT < 18446744073709551616 ^ (M * 40)) {R : Raw} {C : Cf} (hR : rawOK mT bT R = true) (hC : cfOK mT bT C = true)
    (lr : (rl R).length = N) (lc : (cl C).length = N) : TabP R C N M :=
  ⟨lr, lc, fun i hi => rawOK_sound h1 h2 hR i (by rw [lr]; exact hi), fun i hi => cfOK_sound h1 h2 hC i (by rw [lc]; exact hi)⟩
end T21.Face
#print axioms T21.Face.allS_sound
#print axioms T21.Face.allL_sound
#print axioms T21.Face.tabP_of
