import T21.ClassMain
import T21.EightKernel

/-! # Stars of a triangulation when all degrees from 7 on have the same letter -/
noncomputable section
namespace T21.C8
open Finset T21.Hull27 T21.Cls
open scoped Classical

variable {T : Atlas} {v u : Label}

/-- the letter of a vertex: 0, 1, 2 for the degrees 4, 5, 6, and 3 for all larger degrees -/
def dc (T : Atlas) (v : Label) : ℕ := min ((T.nbr v).card - 4) 3
theorem dc_lt (T : Atlas) (v : Label) : dc T v < 4 := by unfold dc; omega
/-- the word of `v`, read from `u` on -/
def wd (T : Atlas) (v u : Label) (i : ℕ) : ℕ := dc T (T.ringAt v u i)
/-- the four letters around the corner of `v` between `x` and the next neighbour -/
def win (T : Atlas) (v x : Label) : ℕ := dc T (T.turn v x) + 4 * dc T x + 16 * dc T (T.turn x v) + 64 * dc T (T.turn (T.turn x v) v)

theorem win_lt (T : Atlas) (v x : Label) : win T v x < 256 := by
  have a := dc_lt T (T.turn v x); have b := dc_lt T x; have c := dc_lt T (T.turn x v); have d := dc_lt T (T.turn (T.turn x v) v)
  unfold win; omega

theorem win_ring (r : T.Regular) (pure : T.Pure) (e : T.edge v u) (i : ℕ) :
    num (fun j => ext (wd T v u) (T.nbr v).card (i + j)) 4 = win T v (T.ringAt v u i) := by
  have h4 := nbr_pos r v
  have w (j : ℕ) : ext (wd T v u) (T.nbr v).card j = wd T v u (j + (T.nbr v).card - 1) := congrArg (dc T) (ring_mod r e _)
  have p (j : ℕ) : wd T v u (j + (T.nbr v).card) = wd T v u j := congrArg (dc T) (Atlas.ringAt_add_card r e _)
  simp only [num, sum_range_succ, sum_range_zero, w]
  rw [show i + 0 + (T.nbr v).card - 1 = i + (T.nbr v).card - 1 by omega, show i + 1 + (T.nbr v).card - 1 = i + (T.nbr v).card by omega,
    show i + 2 + (T.nbr v).card - 1 = i + 1 + (T.nbr v).card by omega, show i + 3 + (T.nbr v).card - 1 = i + 1 + 1 + (T.nbr v).card by omega, p, p, p]
  have b : wd T v u (i + (T.nbr v).card - 1) = dc T (T.turn v (T.ringAt v u i)) := by
    have := ring_back r pure e (i + (T.nbr v).card - 1)
    rw [show i + (T.nbr v).card - 1 + 1 = i + (T.nbr v).card by omega, Atlas.ringAt_add_card r e] at this
    rw [this]; rfl
  rw [b]; simp only [wd, win, Atlas.ringAt_succ]; ring

/-- All stars of the degrees 4 to 7 pass the check of their word. -/
def Stars (T : Atlas) (D : CT) (Lb B : ℕ → ℕ) : Prop :=
  ∀ v u, T.edge v u → (T.nbr v).card ≤ 7 → Leaf D (Lb (T.nbr v).card) (B (T.nbr v).card) 0 0 (T.nbr v).card (wd T v u)

/-- label of a vertex: from the table `Lb h` of its degree, `a8` for degree 8 and `a9` for all larger degrees -/
def lb (T : Atlas) (Lb : ℕ → ℕ) (a8 a9 : ℕ) (v : Label) : ℕ :=
  if (T.nbr v).card ≤ 7 then
    if h : ∃ u, T.edge v u then tb (Lb (T.nbr v).card) 8 255 (num (wd T v h.choose) (T.nbr v).card) else 0
  else if (T.nbr v).card = 8 then a8 else a9

variable {D : CT} {Lb B : ℕ → ℕ} {a8 a9 : ℕ}

theorem lb_lt (h8 : a8 < 256) (h9 : a9 < 256) (v : Label) : lb T Lb a8 a9 v < 256 := by
  unfold lb; split_ifs
  · show _ &&& 255 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  · norm_num
  · exact h8
  · exact h9

theorem lb_eq (r : T.Regular) (S : Stars T D Lb B) (e : T.edge v u) (h7 : (T.nbr v).card ≤ 7) :
    lb T Lb a8 a9 v = tb (Lb (T.nbr v).card) 8 255 (num (wd T v u) (T.nbr v).card) := by
  have ex : ∃ u, T.edge v u := ⟨u, e⟩
  have h4 := nbr_pos r v
  have step (x : Label) (ex : T.edge v x) (i : ℕ) : tb (Lb (T.nbr v).card) 8 255 (num (wd T v (T.ringAt v x i)) (T.nbr v).card) =
      tb (Lb (T.nbr v).card) 8 255 (num (wd T v x) (T.nbr v).card) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ei := Atlas.ringAt_edge r ex i
      have q := (S v _ ei h7).rot
      rw [rot_num (c := wd T v (T.ringAt v x i)) (by omega) (fun _ _ => dc_lt T _) (congrArg (dc T) (by simpa using Atlas.ringAt_add_card r ei 0))] at q
      rw [← ih, q]
      congr 2; funext j
      show dc T (T.ringAt v (T.ringAt v x (i + 1)) j) = dc T (T.ringAt v (T.ringAt v x i) (j + 1))
      rw [Atlas.ringAt_succ]; rfl
  rw [lb, if_pos h7, dif_pos ex]
  obtain ⟨i, hi⟩ := Atlas.ringAt_all r ex.choose_spec e
  rw [← step _ ex.choose_spec i, hi]

/-- the corner value of `v` between `x` and the next neighbour, `la`: labels, `y`: long edges -/
def cval (T : Atlas) (D : CT) (la : Label → ℕ) (y : Label → Label → Bool) (v x : Label) : ℕ :=
  cv D.M (win T v x + 256 * la v) (y v x) (y v (T.turn x v))

theorem star_le (r : T.Regular) (pure : T.Pure) (S : Stars T D Lb B) (y : Label → Label → Bool) (e : T.edge v u) (h7 : (T.nbr v).card ≤ 7) :
    tb (B (T.nbr v).card) 32 4294967295 (lb T Lb a8 a9 v) ≤ ∑ x ∈ T.nbr v, cval T D (lb T Lb a8 a9) y v x := by
  have h := (S v u e h7).sum (fun i => y v (T.ringAt v u i)) (congrArg (y v) (by simpa using Atlas.ringAt_add_card r e 0))
  rw [← lb_eq (a8 := a8) (a9 := a9) r S e h7, zero_mul, add_zero] at h
  refine h.trans_eq ?_
  rw [sum_ring_nat r e]
  exact sum_congr rfl fun i _ => by rw [win_ring r pure e, cval, Atlas.ringAt_succ]

theorem win_used (r : T.Regular) (pure : T.Pure) (S : Stars T D Lb B) {x : Label} (e : T.edge v x) (h7 : (T.nbr v).card ≤ 7) :
    bit D.A (win T v x + 256 * lb T Lb a8 a9 v) = true := by
  have h := (S v x e h7).bit 0 (by have := nbr_pos r v; omega)
  rwa [← lb_eq (a8 := a8) (a9 := a9) r S e h7, win_ring r pure e] at h

/-! ### Large degrees -/
theorem an_iff {a b : Bool} : an a b = true ↔ a = true ∧ b = true := by cases a <;> simp [an]

/-- meaning of `pot` -/
def Pot (D : CT) (P k a : ℕ) : Prop := ∀ n < 256, bit D.A (n + 256 * a) = true ∧
  ∀ x y : Bool, k + ph P (n % 64) x.toNat ≤ cv D.M (n + 256 * a) x y + ph P (n / 4) y.toNat

theorem pot_sound {P k a : ℕ} : ∀ {m : ℕ}, pot D.M D.A P k a m = true → ∀ n < m, bit D.A (n + 256 * a) = true ∧
    ∀ x y : Bool, k + ph P (n % 64) x.toNat ≤ cv D.M (n + 256 * a) x y + ph P (n / 4) y.toNat
  | 0, _, n, hn => absurd hn (by omega)
  | m + 1, h, n, hn => by
    have h : an (bit D.A (m + 256 * a)) (an (Nat.ble (k + ph P (Nat.land m 63) 0) (ent (ch D.M (m + 256 * a)) 0 + ph P (m >>> 2) 0))
      (an (Nat.ble (k + ph P (Nat.land m 63) 0) (ent (ch D.M (m + 256 * a)) 24 + ph P (m >>> 2) 1))
      (an (Nat.ble (k + ph P (Nat.land m 63) 1) (ent (ch D.M (m + 256 * a)) 48 + ph P (m >>> 2) 0))
      (an (Nat.ble (k + ph P (Nat.land m 63) 1) (ent (ch D.M (m + 256 * a)) 72 + ph P (m >>> 2) 1)) (pot D.M D.A P k a m))))) = true := h
    rw [show Nat.land m 63 = m % 64 from Nat.and_two_pow_sub_one_eq_mod m 6, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 by norm_num] at h
    simp only [an_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact pot_sound h5 n hn
    · refine ⟨h0, fun x y => ?_⟩
      cases x <;> cases y
      · exact Nat.le_of_ble_eq_true h1
      · exact Nat.le_of_ble_eq_true h2
      · exact Nat.le_of_ble_eq_true h3
      · exact Nat.le_of_ble_eq_true h4

theorem turn_back (r : T.Regular) (pure : T.Pure) {x : Label} (e : T.edge v x) : T.turn v (T.turn x v) = x := by
  obtain ⟨k, f⟩ := pure _ _ (r.rev e)
  rw [f.a.next]; exact f.b.next

/-- a sum over the neighbours does not change when every neighbour is replaced by the next one -/
theorem sum_turn (r : T.Regular) (v : Label) (f : Label → ℕ) : ∑ x ∈ T.nbr v, f (T.turn x v) = ∑ x ∈ T.nbr v, f x := by
  have maps : ∀ x ∈ T.nbr v, T.turn x v ∈ T.nbr v := fun x hx => Atlas.mem_nbr.mpr (r.post (r.rev (Atlas.mem_nbr.mp hx)))
  have inj : Set.InjOn (fun x => T.turn x v) (T.nbr v) := fun x hx y hy h =>
    r.inj (r.rev (Atlas.mem_nbr.mp hx)) (r.rev (Atlas.mem_nbr.mp hy)) h
  have im : (T.nbr v).image (fun x => T.turn x v) = T.nbr v :=
    eq_of_subset_of_card_le (image_subset_iff.mpr maps) (card_image_of_injOn inj).ge
  conv_rhs => rw [← im]
  exact (sum_image inj).symm

/-- A star with `h` corners has at least `h k`. -/
theorem star_pot (r : T.Regular) (pure : T.Pure) {P k a : ℕ} (H : Pot D P k a) {la : Label → ℕ} (ha : la v = a) (y : Label → Label → Bool) :
    (T.nbr v).card * k ≤ ∑ x ∈ T.nbr v, cval T D la y v x := by
  let f : Label → ℕ := fun x => ph P (win T v x % 64) (y v x).toNat
  have one : ∀ x ∈ T.nbr v, k + f x ≤ cval T D la y v x + f (T.turn x v) := by
    intro x hx
    have e := Atlas.mem_nbr.mp hx
    have h := (H _ (win_lt T v x)).2 (y v x) (y v (T.turn x v))
    have s : win T v x / 4 = win T v (T.turn x v) % 64 := by
      have a := dc_lt T (T.turn v x); have b := dc_lt T x; have c := dc_lt T (T.turn x v); have d := dc_lt T (T.turn (T.turn x v) v)
      unfold win
      rw [turn_back r pure e]; omega
    rw [s] at h
    rw [cval, ha]; exact h
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, sum_turn r v f, sum_const, smul_eq_mul] at s
  omega

end T21.C8
