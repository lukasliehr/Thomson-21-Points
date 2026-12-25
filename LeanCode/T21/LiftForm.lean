import T21.Lib

/-! The lift lemma: for quadratic forms `z s = ∑ Φ s r c · d r · d c`, a bound `2 C ⟨a, d⟩ ≤ N a + K d` and a bound of the matrix of
the traces `Φ s N Φ t` give `C² ∑ (z s)² ≤ Γ |d|² K d`. -/

namespace T21.Ref.Lift
open Finset

section
variable {S I : Type*} [Fintype S] [Fintype I]

/-- The value of a feature. -/
def zf (Φ : S → I → I → ℝ) (d : I → ℝ) (s : S) : ℝ := ∑ r, ∑ c, Φ s r c * d r * d c

/-- The trace of `Φ s · N · Φ t`. -/
def tr (Φ : S → I → I → ℝ) (N : I → I → ℝ) (s t : S) : ℝ := ∑ r, ∑ c, ∑ c', Φ s r c * Φ t r c' * N c c'

theorem lift (Φ : S → I → I → ℝ) (N : I → I → ℝ) (K : (I → ℝ) → ℝ) (hK : ∀ (c : ℝ) d, K (fun r => c * d r) = c ^ 2 * K d) {C Γ : ℝ}
    (hC : 0 < C) (hΓ : 0 < Γ) (hN : ∀ a d : I → ℝ, 2 * C * ∑ r, a r * d r ≤ ∑ c, ∑ c', a c * N c c' * a c' + K d)
    (hG : ∀ v : S → ℝ, ∑ s, ∑ t, v s * v t * tr Φ N s t ≤ Γ * ∑ s, v s ^ 2) (d : I → ℝ) :
    C ^ 2 * ∑ s, zf Φ d s ^ 2 ≤ Γ * (∑ r, d r ^ 2) * K d := by
  set z := zf Φ d with hz
  have one := fun r : I => hN (fun c => ∑ s, z s * Φ s r c) fun c => Γ / C * d r * d c
  have sum := sum_le_sum fun r (_ : r ∈ univ) => one r
  rw [sum_add_distrib] at sum
  have l : ∑ r, 2 * C * ∑ c, (∑ s, z s * Φ s r c) * (Γ / C * d r * d c) = 2 * Γ * ∑ s, z s ^ 2 := by
    have : ∀ r, 2 * C * ∑ c, (∑ s, z s * Φ s r c) * (Γ / C * d r * d c) = ∑ s, 2 * Γ * z s * ∑ c, Φ s r c * d r * d c := by
      intro r
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
      field_simp
    rw [sum_congr rfl fun r _ => this r, sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum]
    change 2 * Γ * z s * zf Φ d s = _
    rw [← hz]; ring
  have m : ∑ r, ∑ c, ∑ c', (∑ s, z s * Φ s r c) * N c c' * (∑ s, z s * Φ s r c') = ∑ s, ∑ t, z s * z t * tr Φ N s t := by
    have a : ∀ r c c', (∑ s, z s * Φ s r c) * N c c' * (∑ s, z s * Φ s r c') = ∑ s, ∑ t, z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r c c'
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    simp only [a, tr, mul_sum]
    have b : ∀ r c, ∑ c', ∑ s, ∑ t, z s * z t * (Φ s r c * Φ t r c' * N c c') = ∑ s, ∑ t, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r c; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
    have b' : ∀ r, ∑ c, ∑ s, ∑ t, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') = ∑ s, ∑ t, ∑ c, ∑ c', z s * z t * (Φ s r c * Φ t r c' * N c c') := by
      intro r; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
    simp only [b, b']
    rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
  have k : ∑ r, K (fun c => Γ / C * d r * d c) = (Γ / C) ^ 2 * (∑ r, d r ^ 2) * K d := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun r _ => by rw [hK]; ring
  rw [l, m, k] at sum
  have g := hG z
  have f : Γ * ∑ s, z s ^ 2 ≤ (Γ / C) ^ 2 * (∑ r, d r ^ 2) * K d := by linarith
  have f := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C ^ 2 / Γ)
  calc C ^ 2 * ∑ s, z s ^ 2 = C ^ 2 / Γ * (Γ * ∑ s, z s ^ 2) := by field_simp
    _ ≤ _ := f
    _ = _ := by field_simp
end

section
variable {S : Type*} [Fintype S] {n : ℕ}

/-- A feature of the difference of two points: `Φ (p, e) (q, f) = X p · X q · A e f`. -/
def prodF (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (s : S) (r c : Fin n × Fin 3) : ℝ := X s r.1 * X s c.1 * A s r.2 c.2

omit [Fintype S] in
theorem zf_prod (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (d : Fin n × Fin 3 → ℝ) (s : S) :
    zf (prodF X A) d s = ∑ e, ∑ f, A s e f * (∑ p, X s p * d (p, e)) * ∑ q, X s q * d (q, f) := by
  have h : ∀ e f, A s e f * (∑ p, X s p * d (p, e)) * ∑ q, X s q * d (q, f) = ∑ p, ∑ q, X s p * X s q * A s e f * d (p, e) * d (q, f) := by
    intro e f
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  simp only [h, zf, prodF, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun p _ => sum_comm) ?_
  rw [sum_comm]

omit [Fintype S] in
theorem tr_prod (X : S → Fin n → ℝ) (A : S → Fin 3 → Fin 3 → ℝ) (N : Fin n × Fin 3 → Fin n × Fin 3 → ℝ) (s t : S) :
    tr (prodF X A) N s t = (∑ p, X s p * X t p) * ∑ g, ∑ e, ∑ f, A s g e * A t g f * ∑ p, ∑ q, X s p * X t q * N (p, e) (q, f) := by
  simp only [tr, prodF, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  have : ∀ q, ∑ q', ∑ f, X s p * X s q * A s g e * (X t p * X t q' * A t g f) * N (q, e) (q', f) =
      ∑ f, ∑ q', X s p * X s q * A s g e * (X t p * X t q' * A t g f) * N (q, e) (q', f) := fun q => sum_comm
  rw [sum_congr rfl fun q _ => this q, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun q' _ => by ring
end

end T21.Ref.Lift
