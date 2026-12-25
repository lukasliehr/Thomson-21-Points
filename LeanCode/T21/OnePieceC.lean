import T21.OnePieceA

/-! # The lists of edges, faces and pairs -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K

/-! ### Vectors in one number -/
theorem blk_eq (w X i : ℕ) : blk w X i = X / 2 ^ (3904 * i) % w := by
  show (X >>> (3904 * i)) % w = _
  rw [Nat.shiftRight_eq_div_pow]
theorem blk_zero {w x t : ℕ} (h : x < w) : blk w (x + w * t) 0 = x := by
  rw [blk_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem blk_succ {w x t i : ℕ} (hw : w = 2 ^ 3904) (h : x < w) : blk w (x + w * t) (i + 1) = blk w t i := by
  have p : 0 < w := by omega
  rw [blk_eq, blk_eq, show 3904 * (i + 1) = 3904 + 3904 * i by ring, pow_add, ← hw, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt h, Nat.zero_add]

section
variable {p : Pr} {o w st : ℕ} {h xd : List ℕ}
/-- The facts about edge `e` with the number `k`; `X` contains all vectors. -/
def EdX (p : Pr) (h : List ℕ) (w X st : ℕ) (e : Ed) (k k' : ℕ) : Prop :=
  EdF p (la (h.getD e.z 0) e.y) (lb (h.getD e.z 0) e.y) (sta st k) (blk w X (2 * k')) (blk w X (2 * k' + 1))
theorem edsK_sound (eo : o = pack 61 fun _ => 1) (hw : w = 2 ^ 3904) (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) :
    ∀ {E : List Ed} {i : ℕ} {f : ℕ → Bool}, (∀ k < E.length, Wf (sta st (i + k))) → edsK mX bX o w (svOf (fvS p) rowS) (svOf (fvL p) rowL) h st xd E i f = true →
      ∃ X, f X = true ∧ ∀ k < E.length, EdX p h w X st (E.getD k e00) (i + k) k
  | [], i, f, _, H => ⟨0, H, fun k hk => by simp at hk⟩
  | e :: E, i, f, hs, H => by
    have H : edK mX bX o (svOf (fvS p) rowS) (svOf (fvL p) rowL) (la (List.getD h e.z 0) e.y) (lb (List.getD h e.z 0) e.y) (sta st i) (xdt o xd i) (fun x x' =>
      edsK mX bX o w (svOf (fvS p) rowS) (svOf (fvL p) rowL) h st xd E (Nat.succ i) fun t => force (Nat.add x (Nat.mul w (Nat.add x' (Nat.mul w t)))) f) = true := H
    obtain ⟨x, x', H, v, v', F⟩ := edK_sound eo hS hL (la_len ..) (lb_len ..) (by simpa using hs 0 (by simp)) H
    obtain ⟨t, H, G⟩ := edsK_sound eo hw hS hL (fun k hk => by
      have := hs (k + 1) (by simpa using hk)
      rwa [show i + (k + 1) = Nat.succ i + k by rw [Nat.succ_eq_add_one]; ring] at this) H
    rw [T21.Face.force_eq] at H
    have lx : x < w := by rw [hw, fpow]; exact v.1
    have lx' : x' < w := by rw [hw, fpow]; exact v'.1
    refine ⟨x + w * (x' + w * t), H, fun k hk => ?_⟩
    cases k with
    | zero =>
      unfold EdX
      rw [Nat.mul_zero, blk_zero lx, Nat.zero_add, blk_succ (i := 0) hw lx, blk_zero lx']
      exact F
    | succ k =>
      have := G k (by simpa using hk)
      unfold EdX at this ⊢
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, blk_succ hw lx, blk_succ hw lx', show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 1 + 1 from rfl,
        blk_succ hw lx, blk_succ hw lx', show i + (k + 1) = Nat.succ i + k by rw [Nat.succ_eq_add_one]; ring]
      exact this
end

/-! ### Faces -/
def fa (w X d : ℕ) (F : Fr) (k k' : ℕ) : Fa := ⟨fld d F.x, fld d F.y, fld d F.z, blk w X F.ex, blk w X F.ey, blk w X F.ez, k, k'⟩
theorem fcs_sound {use : Fr → Bool} {w X d : ℕ} : ∀ {Fs : List Fr} {ks ks' : List ℕ} {f : List Fa → Bool}, fcs use w X d Fs ks ks' f = true →
    ∃ l, f l = true ∧ ∀ i < Fs.length, use (Fs.getD i f00) = true → fa w X d (Fs.getD i f00) (ks.getD i 0) (ks'.getD i 0) ∈ l
  | [], [], [], f, H => ⟨[], H, fun i hi => by simp at hi⟩
  | [], _ :: _, _, f, H => by simp [fcs] at H
  | [], [], _ :: _, f, H => by simp [fcs] at H
  | _ :: _, [], _, f, H => by simp [fcs] at H
  | _ :: _, _ :: _, [], f, H => by simp [fcs] at H
  | F :: Fs, k :: ks, k' :: ks', f, H => by
    rw [fcs] at H
    cases c : use F <;> simp only [c] at H
    · obtain ⟨l, H, G⟩ := fcs_sound H
      refine ⟨_, H, fun i hi n => ?_⟩
      cases i with
      | zero => exact absurd (show use F = true from n) (by rw [c]; decide)
      | succ i => exact G i (by simpa using hi) (by simpa using n)
    · simp only [T21.Face.force_eq] at H
      obtain ⟨l, H, G⟩ := fcs_sound H
      refine ⟨_, H, fun i hi n => ?_⟩
      cases i with
      | zero => exact List.mem_cons_self ..
      | succ i => exact List.mem_cons_of_mem _ (G i (by simpa using hi) (by simpa using n))

section
variable {st k m0 d0 m1 d1 m2 d2 : ℕ} {F : Fr}
theorem kmx_S (h : uS st F = true) : k ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_M0 (h : uM st F = true) : m0 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_D0 (h : uD st F = true) : d0 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_M1 (h : uM st (rt1 F) = true) : m1 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_D1 (h : uD st (rt1 F) = true) : d1 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_M2 (h : uM st (rt2 F) = true) : m2 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
theorem kmx_D2 (h : uD st (rt2 F) = true) : d2 ≤ kmx st F k m0 d0 m1 d1 m2 d2 := by unfold kmx or0; simp only [h, cond_true, T21.Face.mx_eq]; omega
end
theorem getD_rt {g : Fr → Fr} (g0 : g f00 = f00) (l : List Fr) (i : ℕ) : (l.map g).getD i f00 = g (l.getD i f00) := by
  conv_lhs => rw [← g0]
  exact List.getD_map ..

/-! ### Pairs -/
section
variable {p : Pr} {st : ℕ} {h : List ℕ}
def OpX (p : Pr) (h : List ℕ) (st : ℕ) (e : Ed) (k : ℕ) : Prop :=
  (noS (sta st k) = false → oppOK ot (prS p) (la (h.getD (max e.x e.x') 0) (min e.x e.x')) (lb (h.getD (max e.x e.x') 0) (min e.x e.x')) = true) ∧
  (noL (sta st k) = false → oppOK ot (prL p) (la (h.getD (max e.x e.x') 0) (min e.x e.x')) (lb (h.getD (max e.x e.x') 0) (min e.x e.x')) = true)
theorem opps_sound : ∀ {E : List Ed} {i : ℕ}, opps p h st E i = true → ∀ k < E.length, OpX p h st (E.getD k e00) (i + k)
  | [], _, _, k, hk => by simp at hk
  | e :: E, i, H, k, hk => by
    have H : (Bool.rec (oppOK ot (prS p) (la (h.getD (Nat.max e.x e.x') 0) (Nat.min e.x e.x')) (lb (h.getD (Nat.max e.x e.x') 0) (Nat.min e.x e.x'))) true (noS (sta st i)) &&
      Bool.rec (oppOK ot (prL p) (la (h.getD (Nat.max e.x e.x') 0) (Nat.min e.x e.x')) (lb (h.getD (Nat.max e.x e.x') 0) (Nat.min e.x e.x'))) true (noL (sta st i)) &&
      opps p h st E (Nat.succ i)) = true := H
    rw [Bool.and_eq_true, Bool.and_eq_true] at H
    obtain ⟨⟨h1, h2⟩, h3⟩ := H
    cases k with
    | zero =>
      refine ⟨fun c => ?_, fun c => ?_⟩
      · rw [Nat.add_zero] at c; rw [c] at h1; exact h1
      · rw [Nat.add_zero] at c; rw [c] at h2; exact h2
    | succ k =>
      have := opps_sound h3 k (by simpa using hk)
      rw [show i + (k + 1) = Nat.succ i + k by rw [Nat.succ_eq_add_one]; ring]
      exact this
theorem prs_sound {R : RW} (H : prs R h = true) {i j : ℕ} (hi : i < 21) (hj : j < i) (n : ad R i j = false) :
    farOK ot (la (h.getD i 0) j) (lb (h.getD i 0) j) = true := by
  have H := allN_sound H i hi
  rw [T21.Face.force_eq] at H
  have H := allN_sound H j hj
  rw [n] at H
  exact H
end
end T21.One
#print axioms T21.One.edsK_sound
#print axioms T21.One.fcs_sound
#print axioms T21.One.opps_sound
#print axioms T21.One.prs_sound
