import T21.QuadLane

/-! # Polynomials from trees, Kronecker substitution

`tev x c t`: the value of the tree `t` with the coefficients `c` at the point `x` of a commutative ring. `key`: an integer polynomial
whose value at `x_i = 2^(L g_i)` is `Z` satisfies `|p(x)| ≤ e` on `|x_i| ≤ 1` if `absK` accepts `Z, e`. -/
noncomputable section
namespace T21.Quad
open Finset K MvPolynomial

section Tree
variable {A R : Type*} [CommRing A] [CommRing R]

def tev (x : ℕ → A) (c : ℕ → ℤ) : Ht → A
  | .lf k => (c k : A)
  | .nd i _ a b => tev x c a + x i * tev x c b
  | .mu i _ b => x i * tev x c b

theorem map_tev (φ : A →+* R) (x : ℕ → A) (c : ℕ → ℤ) : ∀ t, φ (tev x c t) = tev (fun i => φ (x i)) c t
  | .lf k => by simp [tev]
  | .nd i _ a b => by simp [tev, map_tev φ x c a, map_tev φ x c b]
  | .mu i _ b => by simp [tev, map_tev φ x c b]
theorem tev_sub (x : ℕ → A) (c d : ℕ → ℤ) : ∀ t, tev x (fun k => c k - d k) t = tev x c t - tev x d t
  | .lf k => by simp [tev]
  | .nd i _ a b => by simp only [tev, tev_sub x c d a, tev_sub x c d b]; ring
  | .mu i _ b => by simp only [tev, tev_sub x c d b]; ring
theorem tev_const (x : ℕ → A) (h : ℤ) : ∀ t, tev x (fun _ => h) t = h * tev x (fun _ => 1) t
  | .lf k => by simp [tev]
  | .nd i _ a b => by simp only [tev, tev_const x h a, tev_const x h b]; ring
  | .mu i _ b => by simp only [tev, tev_const x h b]; ring

/-- the shifts stored in the tree are `s i` -/
def tok (s : ℕ → ℕ) : Ht → Bool
  | .lf _ => true
  | .nd i g a b => g == s i && tok s a && tok s b
  | .mu i g b => g == s i && tok s b
/-- number of leaves -/
def lvs : Ht → ℕ
  | .lf _ => 1
  | .nd _ _ a b => lvs a + lvs b
  | .mu _ _ b => lvs b
/-- degree -/
def dgr : Ht → ℕ
  | .lf _ => 0
  | .nd _ _ a b => max (dgr a) (dgr b + 1)
  | .mu _ _ b => dgr b + 1

/-- digit `k` of width `w`, with the offset `2^(w-1)` -/
def dig (w D k : ℕ) : ℤ := (D / 2 ^ (w * k) % 2 ^ w : ℕ) - 2 ^ (w - 1)

theorem dig_abs (w D k : ℕ) : |dig w D k| ≤ 2 ^ (w - 1) := by
  have h1 := Nat.mod_lt (D / 2 ^ (w * k)) (Nat.two_pow_pos w)
  have h2 : (2 : ℕ) ^ w ≤ 2 * 2 ^ (w - 1) := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have h3 : ((D / 2 ^ (w * k) % 2 ^ w : ℕ) : ℤ) < 2 * 2 ^ (w - 1) := by exact_mod_cast h1.trans_le h2
  rw [dig, abs_le]
  constructor <;> linarith [Int.natCast_nonneg (D / 2 ^ (w * k) % 2 ^ w)]

theorem exv_eq (s : ℕ → ℕ) (w D : ℕ) : ∀ t, (exv s w (Nat.pred (Nat.pow 2 w)) D t : ℤ)
    = tev (fun i => (2 : ℤ) ^ s i) (fun k => (D / 2 ^ (w * k) % 2 ^ w : ℕ)) t
  | .lf k => by
    change ((((D >>> (w * k)) &&& (2 ^ w - 1)) : ℕ) : ℤ) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; simp [tev]
  | .nd i g a b => by
    change ((exv s w (Nat.pred (Nat.pow 2 w)) D a + (exv s w (Nat.pred (Nat.pow 2 w)) D b) <<< s i : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, exv_eq s w D a, exv_eq s w D b, tev, Nat.cast_ofNat]; ring
  | .mu i g b => by
    change (((exv s w (Nat.pred (Nat.pow 2 w)) D b) <<< s i : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, exv_eq s w D b, tev, Nat.cast_ofNat]; ring
theorem onev_eq (s : ℕ → ℕ) : ∀ t, (onev s t : ℤ) = tev (fun i => (2 : ℤ) ^ s i) (fun _ => 1) t
  | .lf k => by simp [tev, onev]
  | .nd i g a b => by
    change ((onev s a + (onev s b) <<< s i : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq]; push_cast; rw [onev_eq s a, onev_eq s b, tev]; ring
  | .mu i g b => by
    change (((onev s b) <<< s i : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq]; push_cast; rw [onev_eq s b, tev]; ring
theorem ex_exv {s : ℕ → ℕ} (w m D : ℕ) : ∀ {t}, tok s t = true → ex w m D t = exv s w m D t
  | .lf k, _ => rfl
  | .nd i g a b, h => by
    simp only [tok, Bool.and_eq_true, beq_iff_eq] at h
    change ex w m D a + (ex w m D b) <<< g = exv s w m D a + (exv s w m D b) <<< s i
    rw [ex_exv w m D h.1.2, ex_exv w m D h.2, h.1.1]
  | .mu i g b, h => by
    simp only [tok, Bool.and_eq_true, beq_iff_eq] at h
    change (ex w m D b) <<< g = (exv s w m D b) <<< s i
    rw [ex_exv w m D h.2, h.1]
theorem one_onev {s : ℕ → ℕ} : ∀ {t}, tok s t = true → one t = onev s t
  | .lf k, _ => rfl
  | .nd i g a b, h => by
    simp only [tok, Bool.and_eq_true, beq_iff_eq] at h
    change one a + (one b) <<< g = onev s a + (onev s b) <<< s i
    rw [one_onev h.1.2, one_onev h.2, h.1.1]
  | .mu i g b, h => by
    simp only [tok, Bool.and_eq_true, beq_iff_eq] at h
    change (one b) <<< g = (onev s b) <<< s i
    rw [one_onev h.2, h.1]
/-- value of the row with the offset removed -/
theorem exv_dig (s : ℕ → ℕ) (w D : ℕ) (t : Ht) : (exv s w (Nat.pred (Nat.pow 2 w)) D t : ℤ) - 2 ^ (w - 1) * onev s t
    = tev (fun i => (2 : ℤ) ^ s i) (dig w D) t := by
  rw [exv_eq, onev_eq]
  have := tev_const (fun i => (2 : ℤ) ^ s i) (2 ^ (w - 1)) t
  rw [Int.cast_id] at this
  rw [← this, ← tev_sub]; rfl
end Tree

section Poly
variable {n : ℕ}

/-- the variable `i`, zero for `i ≥ n` -/
def xv (n i : ℕ) : MvPolynomial (Fin n) ℤ := if h : i < n then X ⟨i, h⟩ else 0
/-- sum of the absolute values of the coefficients -/
def l1 (p : MvPolynomial (Fin n) ℤ) : ℤ := ∑ m ∈ p.support, |p.coeff m|

theorem l1_eq {p : MvPolynomial (Fin n) ℤ} {S : Finset (Fin n →₀ ℕ)} (h : p.support ⊆ S) : l1 p = ∑ m ∈ S, |p.coeff m| :=
  sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, abs_zero]
theorem l1_nonneg (p : MvPolynomial (Fin n) ℤ) : 0 ≤ l1 p := sum_nonneg fun _ _ => abs_nonneg _
theorem l1_zero : l1 (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [l1]
theorem l1_add (p q : MvPolynomial (Fin n) ℤ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  rw [l1_eq (support_add (p := p) (q := q)), l1_eq (p := p) (subset_union_left (s₂ := q.support)), l1_eq (p := q) (subset_union_right (s₁ := p.support)),
    ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [coeff_add]; exact abs_add_le _ _
theorem l1_neg (p : MvPolynomial (Fin n) ℤ) : l1 (-p) = l1 p := by simp [l1, support_neg]
theorem l1_monomial (m : Fin n →₀ ℕ) (c : ℤ) : l1 (monomial m c) ≤ |c| := by
  classical
  rw [l1_eq (support_monomial_subset (s := m) (a := c))]; simp
theorem l1_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℤ) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (l1_add _ _).trans (by linarith)
theorem l1_mul (p q : MvPolynomial (Fin n) ℤ) : l1 (p * q) ≤ l1 p * l1 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul_sum]
  refine (l1_sum _ _).trans ?_
  rw [l1, l1, sum_mul_sum]
  refine sum_le_sum fun a _ => (l1_sum _ _).trans (sum_le_sum fun b _ => ?_)
  rw [monomial_mul, ← abs_mul]; exact l1_monomial _ _
theorem l1_C (c : ℤ) : l1 (C c : MvPolynomial (Fin n) ℤ) ≤ |c| := l1_monomial 0 c
theorem l1_intCast (c : ℤ) : l1 (c : MvPolynomial (Fin n) ℤ) ≤ |c| := by
  have := l1_C (n := n) c; rwa [show (C c : MvPolynomial (Fin n) ℤ) = (c : MvPolynomial (Fin n) ℤ) from map_intCast C c] at this
theorem l1_xv (i : ℕ) : l1 (xv n i) ≤ 1 := by
  rw [xv]; split_ifs
  · exact (l1_monomial _ _).trans (by simp)
  · rw [l1_zero]; exact zero_le_one
theorem deg_xv (i : ℕ) : (xv n i).totalDegree ≤ 1 := by
  rw [xv]; split_ifs
  · exact (totalDegree_X _).le
  · simp

/-- Degree and norm of a polynomial are bounded. -/
structure Bd (p : MvPolynomial (Fin n) ℤ) (d : ℕ) (b : ℤ) : Prop where
  deg : p.totalDegree ≤ d
  norm : l1 p ≤ b

theorem Bd.add {p q : MvPolynomial (Fin n) ℤ} {d : ℕ} {a b : ℤ} (hp : Bd p d a) (hq : Bd q d b) : Bd (p + q) d (a + b) :=
  ⟨(totalDegree_add _ _).trans (max_le hp.1 hq.1), (l1_add _ _).trans (add_le_add hp.2 hq.2)⟩
theorem Bd.neg {p : MvPolynomial (Fin n) ℤ} {d : ℕ} {a : ℤ} (hp : Bd p d a) : Bd (-p) d a :=
  ⟨(totalDegree_neg p).trans_le hp.1, (l1_neg p).trans_le hp.2⟩
theorem Bd.sub {p q : MvPolynomial (Fin n) ℤ} {d : ℕ} {a b : ℤ} (hp : Bd p d a) (hq : Bd q d b) : Bd (p - q) d (a + b) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
theorem Bd.nonneg {p : MvPolynomial (Fin n) ℤ} {d : ℕ} {a : ℤ} (hp : Bd p d a) : 0 ≤ a := (l1_nonneg p).trans hp.2
theorem Bd.mul {p q : MvPolynomial (Fin n) ℤ} {d d' : ℕ} {a b : ℤ} (hp : Bd p d a) (hq : Bd q d' b) : Bd (p * q) (d + d') (a * b) :=
  ⟨(totalDegree_mul _ _).trans (add_le_add hp.1 hq.1), (l1_mul _ _).trans (mul_le_mul hp.2 hq.2 (l1_nonneg q) hp.nonneg)⟩
theorem Bd.int (c : ℤ) : Bd (c : MvPolynomial (Fin n) ℤ) 0 |c| :=
  ⟨by rw [show (c : MvPolynomial (Fin n) ℤ) = C c from (eq_intCast (C : ℤ →+* MvPolynomial (Fin n) ℤ) c).symm, totalDegree_C], l1_intCast c⟩
theorem Bd.xv (i : ℕ) : Bd (xv n i) 1 1 := ⟨deg_xv i, l1_xv i⟩
theorem Bd.mono {p : MvPolynomial (Fin n) ℤ} {d d' : ℕ} {a b : ℤ} (hp : Bd p d a) (h : d ≤ d') (h' : a ≤ b) : Bd p d' b := ⟨hp.1.trans h, hp.2.trans h'⟩

theorem Bd.tev {x : ℕ → MvPolynomial (Fin n) ℤ} (hx : ∀ i, Bd (x i) 1 1) {c : ℕ → ℤ} {b : ℤ} (hc : ∀ k, |c k| ≤ b) : ∀ t, Bd (tev x c t) (dgr t) (lvs t * b)
  | .lf k => ((Bd.int (c k)).mono le_rfl (by simpa [lvs] using hc k))
  | .nd i g a e => by
    have hb : 0 ≤ b := (abs_nonneg _).trans (hc 0)
    have h1 := Bd.tev hx hc a; have h2 := (hx i).mul (Bd.tev hx hc e)
    exact ((h1.mono (le_max_left _ _) le_rfl).add (h2.mono (by rw [add_comm]; exact le_max_right _ _) le_rfl)).mono le_rfl (by simp only [lvs]; push_cast; linarith)
  | .mu i g e => ((hx i).mul (Bd.tev hx hc e)).mono (by simp [dgr, add_comm]) (by simp [lvs])

/-- weight of an exponent -/
def wt (g : ℕ → ℕ) (m : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, g i * m i
/-- the weights of the monomials of degree at most `d` are different and below `W` -/
def Inj (n : ℕ) (g : ℕ → ℕ) (d W : ℕ) : Prop := (∀ m : Fin n →₀ ℕ, m.degree ≤ d → wt g m < W) ∧
  ∀ m m' : Fin n →₀ ℕ, m.degree ≤ d → m'.degree ≤ d → wt g m = wt g m' → m = m'

theorem eval_wt (L : ℕ) (g : ℕ → ℕ) (p : MvPolynomial (Fin n) ℤ) :
    eval (fun i : Fin n => (2 : ℤ) ^ (L * g i)) p = ∑ m ∈ p.support, p.coeff m * 2 ^ (L * wt g m) := by
  rw [eval_eq']
  refine sum_congr rfl fun m _ => ?_
  congr 1
  rw [wt, mul_sum, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by rw [← pow_mul, mul_assoc]

theorem deg_support {p : MvPolynomial (Fin n) ℤ} {d : ℕ} (h : p.totalDegree ≤ d) {m : Fin n →₀ ℕ} (hm : m ∈ p.support) : m.degree ≤ d := by
  refine le_trans ?_ h
  rw [Finsupp.degree_eq_sum]
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

theorem l1_le_absK {g : ℕ → ℕ} {d W L : ℕ} (hL : 0 < L) (hi : Inj n g d W) {p : MvPolynomial (Fin n) ℤ} {b : ℤ} (hp : Bd p d b) (hb : b < 2 ^ (L - 1))
    {Z : ℤ} (hZ : eval (fun i : Fin n => (2 : ℤ) ^ (L * g i)) p = Z) {e : ℕ} (h : absK L (top L W) Z e = true) : l1 p ≤ e := by
  classical
  have hm : ∀ m ∈ p.support, wt g m ∈ range W := fun m hm => mem_range.2 (hi.1 m (deg_support hp.1 hm))
  let c : ℕ → ℤ := fun q => ∑ m ∈ p.support with wt g m = q, p.coeff m
  have e1 : Z = ∑ q ∈ range W, c q * 2 ^ (L * q) := by
    rw [← hZ, eval_wt, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
  have e2 : ∑ q ∈ range W, |c q| = l1 p := by
    rw [l1, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun q _ => ?_
    have hs : ∀ a ∈ p.support.filter (fun m => wt g m = q), ∀ b ∈ p.support.filter (fun m => wt g m = q), a = b := fun a ha b hb =>
      hi.2 a b (deg_support hp.1 (mem_filter.1 ha).1) (deg_support hp.1 (mem_filter.1 hb).1) ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    rcases (p.support.filter (fun m => wt g m = q)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · simp only [c, h0, sum_empty, abs_zero]
    · have : p.support.filter (fun m => wt g m = q) = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => hs b hb a ha⟩
      simp only [c, this, sum_singleton]
  rw [← e2]
  exact absK_sound hL e1 (e2.trans_le hp.2) hb h

/-- value at a real point -/
def rv (x : ℕ → ℝ) : MvPolynomial (Fin n) ℤ →+* ℝ := eval₂Hom (Int.castRingHom ℝ) fun i => x i
theorem rv_xv {x : ℕ → ℝ} {i : ℕ} (h : i < n) : rv x (xv n i) = x i := by simp [rv, xv, h]
theorem rv_le {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (p : MvPolynomial (Fin n) ℤ) : |rv x p| ≤ l1 p := by
  change |eval₂ (Int.castRingHom ℝ) (fun i : Fin n => x i) p| ≤ _
  rw [eval₂_eq', l1]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_)).trans_eq ?_
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
  · simp

/-- **Kronecker substitution with a bound for the rest.** -/
theorem key {g : ℕ → ℕ} {d W L : ℕ} (hL : 0 < L) (hi : Inj n g d W) {p : MvPolynomial (Fin n) ℤ} {b : ℤ} (hp : Bd p d b) (hb : b < 2 ^ (L - 1))
    {Z : ℤ} (hZ : eval (fun i : Fin n => (2 : ℤ) ^ (L * g i)) p = Z) {e : ℕ} (h : absK L (top L W) Z e = true) {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |rv x p| ≤ e := (rv_le hx p).trans (by exact_mod_cast l1_le_absK hL hi hp hb hZ h)
theorem key_zero {g : ℕ → ℕ} {d W L : ℕ} (hL : 0 < L) (hi : Inj n g d W) {p : MvPolynomial (Fin n) ℤ} {b : ℤ} (hp : Bd p d b) (hb : b < 2 ^ (L - 1))
    {Z : ℤ} (hZ : eval (fun i : Fin n => (2 : ℤ) ^ (L * g i)) p = Z) (h : absK L (top L W) Z 0 = true) : p = 0 := by
  have h0 : l1 p ≤ 0 := by exact_mod_cast l1_le_absK hL hi hp hb hZ h
  ext m
  rw [coeff_zero]
  by_contra hm
  have h1 : |p.coeff m| ≤ l1 p := single_le_sum (f := fun m => |p.coeff m|) (fun _ _ => abs_nonneg _) (mem_support_iff.2 hm)
  exact hm (abs_nonpos_iff.1 (h1.trans h0))
end Poly
end T21.Quad
