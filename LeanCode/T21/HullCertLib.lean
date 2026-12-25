import T21.HullCertGeo
import T21.HullCertBits
import T21.HullCertTab

/-! # Meaning of the library of face types, and of the entries of the table with nine labels -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Cls
open T21.Face.K (Fa Pr allS allL' rawS rawL cfS cfL c40 c21 W0 rp61 top40 top61)
open T21.Face (mX bX GoodS GoodL HC bd)

/-! ### The checks at the nodes -/
/-- the type `r` with short sides, and the three choices of a first long side -/
def rS (T : Tab) (r : ℕ) : Fa := ⟨wt T.d (qa r 16), wt T.d (qa r 56), wt T.d (qa r 96), vx T.X (qa r 16), vx T.X (qa r 56), vx T.X (qa r 96), kv (va r 120), 0⟩
def rL0 (T : Tab) (r : ℕ) : Fa := ⟨wt T.d (qa r 16), wt T.d (qa r 56), wt T.d (qa r 96), vx T.X (qa r 16), vx T.X (qa r 56), vx T.X (qa r 96), kv (va r 152), kv (va r 184)⟩
def rL1 (T : Tab) (r : ℕ) : Fa := ⟨wt T.d (qa r 56), wt T.d (qa r 96), wt T.d (qa r 16), vx T.X (qa r 56), vx T.X (qa r 96), vx T.X (qa r 16), kv (va r 216), kv (va r 248)⟩
def rL2 (T : Tab) (r : ℕ) : Fa := ⟨wt T.d (qa r 96), wt T.d (qa r 16), wt T.d (qa r 56), vx T.X (qa r 96), vx T.X (qa r 16), vx T.X (qa r 56), kv (va r 280), kv (va r 312)⟩
def rL (T : Tab) (r : ℕ) : List Fa := [rL0 T r, rL1 T r, rL2 T r]
def lS (T : Tab) (B : ℕ) : ℕ → ℕ → List Fa
  | 0, _ => []
  | n + 1, j => rS T (typ B j) :: lS T B n (j + 1)
def lL (T : Tab) (B : ℕ) : ℕ → ℕ → List Fa
  | 0, _ => []
  | n + 1, j => rL T (typ B j) ++ lL T B n (j + 1)
theorem mkS_eq (T : Tab) (B : ℕ) : ∀ (n j : ℕ) (k : List Fa → Bool), HC1.mkS T B n j k = k (lS T B n j)
  | 0, _, _ => rfl
  | n + 1, j, k => (mkS_eq T B n (j + 1) fun L => k (rS T (typ B j) :: L) :)
theorem mkL_eq (T : Tab) (B : ℕ) : ∀ (n j : ℕ) (k : List Fa → Bool), HC1.mkL T B n j k = k (lL T B n j)
  | 0, _, _ => rfl
  | n + 1, j, k => (mkL_eq T B n (j + 1) fun L => k (rL T (typ B j) ++ L) :)
theorem mem_lS (T : Tab) (B : ℕ) : ∀ (n j i : ℕ), i < n → rS T (typ B (j + i)) ∈ lS T B n j
  | n + 1, j, 0, _ => List.mem_cons_self ..
  | n + 1, j, i + 1, h => by rw [show j + (i + 1) = j + 1 + i by omega]; exact List.mem_cons_of_mem _ (mem_lS T B n (j + 1) i (by omega))
theorem mem_lL (T : Tab) (B : ℕ) : ∀ (n j i : ℕ), i < n → ∀ g ∈ rL T (typ B (j + i)), g ∈ lL T B n j
  | n + 1, j, 0, _, g, h => List.mem_append_left _ h
  | n + 1, j, i + 1, hi, g, h => by
    rw [show j + (i + 1) = j + 1 + i by omega] at h; exact List.mem_append_right _ (mem_lL T B n (j + 1) i (by omega) g h)

/-- the type `r` has been checked at the nodes -/
def Base (C : Dat) (r : ℕ) : Prop := GoodS C.p C.m (rS C.T r) ∧ ∀ g ∈ rL C.T r, GoodL C.p C.m g
theorem base_of {C : Dat} {B n j : ℕ} (hS : HC1.mkS C.T B n j (fun l => allS C.p C.m rawS cfS c40 mX bX top40 l) = true)
    (hL : HC1.mkL C.T B n j (fun l => allL' C.p C.m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true) : ∀ i, j ≤ i → i < j + n → Base C (typ B i) := by
  intro i h1 h2
  rw [mkS_eq] at hS; rw [mkL_eq] at hL
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact ⟨⟨_, hS, mem_lS _ _ _ _ _ (by omega)⟩, fun g hg => ⟨_, hL, mem_lL _ _ _ _ _ (by omega) g hg⟩⟩

/-- a bound from seven places -/
def vg (r z a b c d f g : ℕ) : Bool → Bool → Bool → ℕ
  | false, false, false => va r z
  | true, false, false => va r a
  | true, true, false => va r b
  | false, true, false => va r c
  | false, true, true => va r d
  | false, false, true => va r f
  | true, false, true => va r g
  | true, true, true => 0

theorem and2_iff' {a b : Bool} : (Bool.rec (motive := fun _ => Bool) false b a) = true ↔ a = true ∧ b = true := by cases a <;> simp
theorem va_lt (r s : ℕ) : va r s < 2 ^ 26 := by
  show _ &&& 67108863 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem bd_kv {v : ℕ} (h : v < 2 ^ 26) : bd (kv v) = v / 2 ^ 20 - 12 := by
  have e : kv v = 8804537271509319680 - v * 2 ^ 30 := by show 8804537271509319680 - v <<< 30 = _; rw [Nat.shiftLeft_eq]
  have : v * 2 ^ 30 ≤ 8804537271509319680 := by norm_num at h ⊢; omega
  rw [bd, e, Nat.cast_sub this]; push_cast; ring

attribute [local irreducible] Cls.vx Cls.wt qa va kv bd in
theorem Base.good {C : Dat} {r : ℕ} (h : Base C r) : Good C (qa r 16) (qa r 56) (qa r 96) (vg r 120 152 184 216 248 280 312) := by
  obtain ⟨hS, hL⟩ := h
  have g0 : GoodL C.p C.m (rL0 C.T r) := hL _ (by simp [rL])
  have g1 : GoodL C.p C.m (rL1 C.T r) := hL _ (by simp [rL])
  have g2 : GoodL C.p C.m (rL2 C.T r) := hL _ (by simp [rL])
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  have cs (a b : Label) : chord Y a b = chord Y b a := norm_sub_rev _ _
  have FS : D.Fits (rS C.T r) x y z := ⟨d0.symm, d1.symm, d2.symm, x0.symm, x1.symm, x2.symm⟩
  have F0 : D.Fits (rL0 C.T r) x y z := ⟨d0.symm, d1.symm, d2.symm, x0.symm, x1.symm, x2.symm⟩
  have F1 : D.Fits (rL1 C.T r) y z x := ⟨d1.symm, d2.symm, d0.symm, x1.symm.trans (s ..), x2.symm.trans (s ..), x0.symm⟩
  have F2 : D.Fits (rL2 C.T r) z x y := ⟨d2.symm, d0.symm, d1.symm, x2.symm, x0.symm.trans (s ..), x1.symm.trans (s ..)⟩
  have KS : bd (rS C.T r).k = va r 120 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K0 : bd (rL0 C.T r).k = va r 152 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K0' : bd (rL0 C.T r).k' = va r 184 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K1 : bd (rL1 C.T r).k = va r 216 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K1' : bd (rL1 C.T r).k' = va r 248 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K2 : bd (rL2 C.T r).k = va r 280 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  have K2' : bd (rL2 C.T r).k' = va r 312 / 2 ^ 20 - 12 := bd_kv (va_lt ..)
  rw [← p, ← m] at hS g0 g1 g2
  cases l0 : long Y y z <;> cases l1 : long Y x z <;> cases l2 : long Y x y <;> rw [l0, l1, l2] at f <;> simp only [vg] at f
  · exact ⟨x, y, z, rfl, .S _ hS FS (by rw [KS]; exact f)
      (long_false l0) (long_false l1) (long_false l2)⟩
  · exact ⟨z, x, y, set_zxy .., .M _ g2 F2 (by rw [← set_zxy x y z, K2]; exact f)
      (long_true l2) (by rw [cs]; exact long_false l0) (by rw [cs]; exact long_false l1)⟩
  · exact ⟨y, z, x, set_yzx .., .M _ g1 F1 (by rw [← set_yzx x y z, K1]; exact f)
      (by rw [cs]; exact long_true l1) (by rw [cs]; exact long_false l2) (long_false l0)⟩
  · exact ⟨y, z, x, set_yzx .., .D _ g1 F1 (by rw [← set_yzx x y z, K1']; exact f)
      (by rw [cs]; exact long_true l1) (by rw [cs]; exact long_true l2) (long_false l0)⟩
  · exact ⟨x, y, z, rfl, .M _ g0 F0 (by rw [K0]; exact f) (long_true l0) (long_false l1) (long_false l2)⟩
  · exact ⟨z, x, y, set_zxy .., .D _ g2 F2 (by rw [← set_zxy x y z, K2']; exact f)
      (long_true l2) (by rw [cs]; exact long_true l0) (by rw [cs]; exact long_false l1)⟩
  · exact ⟨x, y, z, rfl, .D _ g0 F0 (by rw [K0']; exact f) (long_true l0) (long_true l1) (long_false l2)⟩
  · exact absurd ⟨l0, l1, l2⟩ nl

/-- the six orders of the corners -/
theorem Base.good6 {C : Dat} {r : ℕ} (h : Base C r) :
    Good C (qa r 16) (qa r 56) (qa r 96) (vg r 120 152 184 216 248 280 312) ∧ Good C (qa r 56) (qa r 96) (qa r 16) (vg r 120 216 248 280 312 152 184) ∧
    Good C (qa r 96) (qa r 16) (qa r 56) (vg r 120 280 312 152 184 216 248) ∧ Good C (qa r 16) (qa r 96) (qa r 56) (vg r 120 152 312 280 248 216 184) ∧
    Good C (qa r 56) (qa r 16) (qa r 96) (vg r 120 216 184 152 312 280 248) ∧ Good C (qa r 96) (qa r 56) (qa r 16) (vg r 120 280 248 216 184 152 312) := by
  have g := h.good
  have e {v w : Bool → Bool → Bool → ℕ} {a b c : ℕ} (k : Good C a b c v) (h : ∀ x y z, v x y z = w x y z) : Good C a b c w := by
    rwa [← show v = w from funext fun x => funext fun y => funext fun z => h x y z]
  refine ⟨g, e g.rot ?_, e g.rot.rot ?_, e g.rot.rot.swap ?_, e g.swap ?_, e g.rot.swap ?_⟩ <;>
    (intro x y z; cases x <;> cases y <;> cases z <;> rfl)
end T21.HC1
