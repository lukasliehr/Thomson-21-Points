import T21.FaceKernel
import Mathlib.Tactic

/-! # Packed vectors with lanes of 64 bits -/
namespace T21.Face
open K

/-- `f 0 + f 1 * B + … + f (n-1) * B^(n-1)`, `B = 2^64`. -/
def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 18446744073709551616 * pack n fun i => f (i + 1)

theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [h 0 (by omega), ih fun i hi => h (i+1) (by omega)]
theorem pack_add (n : ℕ) (f g : ℕ → ℕ) : pack n f + pack n g = pack n fun i => f i + g i := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [← ih]; ring
theorem pack_mul (n c : ℕ) (f : ℕ → ℕ) : c * pack n f = pack n fun i => c * f i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [← ih]; ring
theorem pack_append (n m : ℕ) (f : ℕ → ℕ) :
    pack (n + m) f = pack n f + 18446744073709551616 ^ n * pack m fun i => f (n + i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring]
    simp only [pack]
    rw [ih, pow_succ]
    have : (fun i => f (n + i + 1)) = fun i => f (n + 1 + i) := funext fun i => by congr 1; ring
    rw [this]; ring

theorem lane_eq (T i : ℕ) : lane T i = T / 18446744073709551616 ^ i % 18446744073709551616 := by
  show (T >>> (64 * i)) % 18446744073709551616 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
theorem lane_lt (T i : ℕ) : lane T i < 18446744073709551616 := by
  rw [lane_eq]; exact Nat.mod_lt _ (by norm_num)
theorem lane_succ (T i : ℕ) : lane T (i + 1) = lane (T / 18446744073709551616) i := by
  rw [lane_eq, lane_eq, pow_succ', Nat.div_div_eq_div_mul]
/-- Every number is packed from its lanes. -/
theorem pack_lane {n T : ℕ} (h : T < 18446744073709551616 ^ n) : pack n (lane T) = T := by
  induction n generalizing T with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at h; simp [pack, h]
  | succ n ih =>
    have e : (fun i => lane T (i + 1)) = lane (T / 18446744073709551616) := funext (lane_succ T)
    simp only [pack]
    rw [e, ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h)), lane_eq, pow_zero, Nat.div_one]
    exact Nat.mod_add_div ..
theorem lane_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 18446744073709551616) {i : ℕ} (hi : i < n) : lane (pack n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    cases i with
    | zero => rw [lane_eq]; simp only [pack, pow_zero, Nat.div_one]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [lane_succ]; simp only [pack]
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) (by omega)

/-- The highest bits of all lanes are set. -/
theorem top_sound {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 18446744073709551616)
    (t : Nat.land (pack n fun _ => 9223372036854775808) (pack n f) = pack n fun _ => 9223372036854775808) :
    ∀ i < n, 9223372036854775808 ≤ f i := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    have t : (pack (n+1) fun _ => 9223372036854775808) &&& pack (n+1) f = pack (n+1) fun _ => 9223372036854775808 := t
    simp only [pack] at t
    have m := congrArg (· % 2 ^ 64) t
    have d := congrArg (· / 2 ^ 64) t
    simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow] at m d
    norm_num [Nat.add_mul_mod_self_left, Nat.add_mul_div_left] at m d
    rw [Nat.mod_eq_of_lt h0] at m
    rw [Nat.div_eq_of_lt h0, zero_add] at d
    intro i hi
    cases i with
    | zero => rw [← m]; exact Nat.and_le_right
    | succ i => exact ih (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) d i (by omega)
end T21.Face
#print axioms T21.Face.top_sound
#print axioms T21.Face.lane_pack
#print axioms T21.Face.pack_lane
