import T21.RefCertP4
import T21.RefSlot
import T21.RefTab

/-! **The comparison with a table**, from the kernel checks of one certificate (`TabOk`), for every stationary configuration near the
table: `TabOk.compare` for an aligned one, `TabOk.near` for any. -/

namespace T21.Ref.Cert
open Finset CAP.PSD
open scoped RealInnerProductSpace

/-- The scalar inequalities of the `n` classes, for chords in `[lo, hi] / 10 ^ 4`. -/
def ClassOk (D : Dat) (g n : ℕ) (R2 : ℝ) (lo hi : ℕ → ℕ) : Prop :=
  ∀ k < n, ∀ s : ℝ, (sN D k : ℝ) < 2 ^ 20 * s → 2 ^ 20 * s < sN D k + 2 →
    SlotOK (g / 100) R2 (fun j => wt (CAP.slot 484 D.b k) j) s ((lo k : ℕ) / 10000) ((hi k : ℕ) / 10000)

/-- The constants of the upper bounds of the chords: `C / 2 ^ 34 ≥ hi² - (S / 2 ^ 20)² + 2 ^ (-30)`. -/
def winOk (C S hi : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul hi hi) 1099511627776) 102400000000) (Nat.add (Nat.mul C 6400000000) (Nat.mul (Nat.mul S S) 100000000))

theorem winOk_sound {C S hi : ℕ} (h : winOk C S hi = true) {s : ℝ} (hs : (S : ℝ) < 2 ^ 20 * s) : WinC C (hi / 10000) s := by
  have h := Nat.le_of_ble_eq_true h
  have h : hi * hi * 1099511627776 + 102400000000 ≤ C * 6400000000 + S * S * 100000000 := h
  have h : (hi : ℝ) * hi * 1099511627776 + 102400000000 ≤ C * 6400000000 + S * S * 100000000 := by exact_mod_cast h
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have t : (S : ℝ) * S ≤ (2 ^ 20 * s) * (2 ^ 20 * s) := mul_le_mul hs.le hs.le s0 (s0.trans hs.le)
  unfold WinC
  rw [div_pow]
  norm_num at t ⊢
  linarith

/-- The constants of all classes. -/
def WinsOk (D : Dat) (n : ℕ) (hi : ℕ → ℕ) : Prop := ∀ k < n, winOk (CAP.slot 40 D.c k) (sN D k) (hi k) = true

/-- **All checks of a certificate**: `D` the data, `P` and `cols` the factorization of the global matrix, `g = 100 γ`, `n` the number of
classes of pairs, `m / 1000` a lower bound of the second moments, `R2` the bound of the mass, `lo` and `hi` the windows of the chords. -/
structure TabOk (D : Dat) (P : Params) (cols g n m : ℕ) (R2 : ℝ) (lo hi : ℕ → ℕ) : Prop where
  ok : D.Ok
  pn : P.n = 189
  pw : D.W.w = P.w ∧ D.W.a = P.a
  mix : ∀ i j : Fin 21, i < j → mixOk D i j = true
  one : ∀ i : Fin 21, oneOk D i = true
  psd : check P D.rows cols = true
  unit : ∀ i : Fin 21, unitOk D i = true
  cho : ∀ i j : Fin 21, i < j → chordOk D i j = true
  lt : ∀ i j : Fin 21, i < j → cls D i j < n
  cl : ClassOk D g n R2 lo hi
  win : WinsOk D n hi
  r2 : R2 ≤ 1 / 2
  R2 : R2 * 2 ^ 16 ≤ D.R2
  mom : momOk D m = true

namespace TabOk
variable {D : Dat} {P : Params} {cols g n m : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ}

theorem norm (K : TabOk D P cols g n m R2 lo hi) (i : Fin 21) : ‖tabC D i‖ = 1 := tab_unit (K.unit i)
theorem frame (K : TabOk D P cols g n m R2 lo hi) : Frame (m / 1000) (tabC D) := tab_frame K.unit K.mom

/-- The gain of the comparison. -/
noncomputable def lam (D : Dat) : ℝ := (D.la - 1100) / 2 ^ 20
/-- The penalty of the soft directions. -/
noncomputable def pen (D : Dat) : ℝ := D.W.kap / 2 ^ 20

/-- **The comparison** of an aligned stationary configuration with the table. -/
theorem compare (K : TabOk D P cols g n m R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (G : Gauge (tabC D) (Y - tabC D)) (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 21, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    lam D * mass (Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) + pen D * soft (softV D) (Y - tabC D) -
      (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Y - tabC D) i⟫ := by
  have c := fun (i j : Fin 21) (h : i < j) => chord_in (K.unit i) (K.unit j) (K.cho i j h)
  refine table_compare K.norm hY sy G hR (wf D) (lo := fun i j => (lo (cls D i j) : ℝ) / 10000) (hi := fun i j => (hi (cls D i j) : ℝ) / 10000)
    (fun i j h => ⟨(hw i j h).1, (hw i j h).2, K.cl _ (K.lt i j h) _ (c i j h).1 (c i j h).2⟩) ?_
  exact pos_ok K.ok K.pn K.pw K.mix K.one K.psd K.norm (fun i => tab_close (K.unit i))
    (fun i j h => winOk_sound (K.win _ (K.lt i j h)) (c i j h).1) K.r2 K.R2

/-- **The comparison** of any stationary configuration near the table: after a rotation, which does not increase the distance. -/
theorem near (K : TabOk D P cols g n m R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 21, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge (tabC D) (Q ∘ Y - tabC D) ∧ mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧
      lam D * mass (Q ∘ Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
        pen D * soft (softV D) (Q ∘ Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Q ∘ Y - tabC D) i⟫ := by
  obtain ⟨Q, G, l⟩ := align_near K.norm hY
  refine ⟨Q, G, l, ?_⟩
  have h := K.compare (Y := Q ∘ Y) (fun i => by rw [Function.comp_apply, Q.norm_map, hY]) (stationary_map sy Q) G (l.trans hR)
    fun i j h => by rw [chord_map]; exact hw i j h
  rwa [energy_map] at h

/-- The distance from the Gram distance. -/
theorem of_gram (K : TabOk D P cols g n m R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) {G R : ℝ} (hG : gram (tabC D) Y ≤ G)
    (hm : R ≤ m / 1000) (h6 : 12 * G ≤ (2 * (m / 1000) - R) ^ 2) (h1 : G < m / 1000 * R - R ^ 2 / 2) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - tabC D) ≤ R := by
  obtain ⟨Q, -, m1, m2⟩ := align (Y := Y) K.norm K.frame hY
  refine ⟨Q, ?_⟩
  have m0 : 0 ≤ mass (Q ∘ Y - tabC D) := sum_nonneg fun _ _ => sq_nonneg _
  have f0 : (0 : ℝ) ≤ (m : ℝ) / 1000 := by positivity
  generalize mass (Q ∘ Y - tabC D) = M at *
  generalize (m : ℝ) / 1000 = f at *
  by_contra hc
  have hc := not_le.mp hc
  have a : M ≤ 2 * f - R := le_of_sq_le_sq (by linarith) (by nlinarith)
  nlinarith

end TabOk
end T21.Ref.Cert
