import T21.BallLeavesK
import T21.BallStarts
import T21.CellLeaf
import T21.CellCov
import T21.CellGoals

/-! **The ball of a table from its leaves**: the aligned start, the cover of the root box, the leaves and their targets. The regions enter as the
hypothesis `RegSound`. The result is the hypothesis `ball` of the assembly for this table. -/

namespace T21.Start
open Finset CAP T21.Ref T21.Ref.Cell T21.Ref.Cell.K

/-- **A checked leaf** of the table `t`. -/
def Acc (t : Fin 10) (L : Lf) : Prop :=
  ∃ (R : ℕ → Rg) (G : ℕ → ℕ → Bool), (∀ r, RegSound (R r)) ∧ (∀ C Q, G C Q = true → ∃ q, Q ≤ q ∧ Target.Data.goal t C q = true) ∧
    leaf (envOf (rows (sds t))) (tbl (sds t)) R G L = true

/-- The test of the last ball by the list of the targets. -/
theorem goal_any {t : Fin 10} {tg : List (ℕ × ℕ)} (h : (tg.all fun x => Target.Data.goal t x.1 x.2) = true) (C Q : ℕ)
    (g : (tg.any fun p => Nat.beq C p.1 && Nat.ble Q p.2) = true) : ∃ q, Q ≤ q ∧ Target.Data.goal t C q = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp g
  have e := bt e
  have c := Nat.eq_of_beq_eq_true e.1
  exact ⟨p.2, nb e.2, by rw [c]; exact List.all_eq_true.mp h p hp⟩

/-- The list of the leaves of a module. -/
theorem acc_group {t : Fin 10} {T : Tbl} {ss : List ℕ} {R : ℕ → Rg} {G : ℕ → ℕ → Bool} {Ls : List Lf} (h : envK ss (fun E => Ls.all (leaf E T R G)) = true)
    (eT : T = tbl (sds t)) (es : ss = rows (sds t)) (hR : ∀ r, RegSound (R r)) (hG : ∀ C Q, G C Q = true → ∃ q, Q ≤ q ∧ Target.Data.goal t C q = true) :
    ∀ L ∈ Ls, Acc t L := fun L hL => by
  rw [envK_eq, eT, es] at h
  exact ⟨R, G, hR, hG, List.all_eq_true.mp h L hL⟩

theorem inB_mono {C q q' : ℕ} {Y : Config} (h : InB C q Y) (l : q ≤ q') : InB C q' Y :=
  le_trans h (div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity))

/-- **The ball of a table.** -/
theorem ball_of_leaves (t : Fin 10) {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK (sds t).lo (sds t).hi lo hi = true) (hk : linkK (sds t).lo (sds t).hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, Acc t L)
    {p : PN} (cr : Critical p) {Y : Config} (hY : minimizes Y) (hm : mass (Y - (Glue.T t).X) ≤ Glue.startR t) :
    Congruent Y (conf p) ∨ ∃ s, s < t ∧ Glue.Phys (Glue.T s).X (Glue.startR s) Y := by
  unfold Acc at hl
  obtain ⟨Q, I⟩ := start_all t hY hm
  generalize sds t = S at *
  let s3 : Fin 3 → ℕ := ![S.r0.s, S.r1.s, S.r2.s]
  have b0 := I.slab 0 S.r0.s rfl
  have b1 := I.slab 1 S.r1.s rfl
  have b2 := I.slab 2 S.r2.s rfl
  have g0 := I.slab 3 S.g0 rfl
  have g1 := I.slab 4 S.g1 rfl
  have g2 := I.slab 5 S.g2 rfl
  have r1 := bt (bt hr).1
  have r2 := bt (bt hr).2
  have up : ∀ {s a b a' b' : ℕ}, InS s a b (Q ∘ Y) → a' ≤ a → b ≤ b' → InS s a' b' (Q ∘ Y) := fun h l1 l2 => by
    have l1 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l1
    have l2 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have b0 := up b0 (nb r1.1) (nb r2.1)
  have b1 := up b1 (nb (bt r1.2).1) (nb (bt r2.2).1)
  have b2 := up b2 (nb (bt r1.2).2) (nb (bt r2.2).2)
  have box : Cell.K.InBox (lanes lo) (lanes hi) fun i => 2 ^ 20 * ∑ r ∈ range 63, (kz (s3 i) r : ℝ) * yc (Q ∘ Y) r := fun i => by
    fin_cases i
    · exact ⟨by have := b0.1; change ((slot 48 lo 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b0.2; change 2 ^ 20 * ∑ r ∈ range 63, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 0 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b1.1; change ((slot 48 lo 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b1.2; change 2 ^ 20 * ∑ r ∈ range 63, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 1 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b2.1; change ((slot 48 lo 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b2.2; change 2 ^ 20 * ∑ r ∈ range 63, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 2 : ℕ) : ℝ); linarith⟩
  obtain ⟨q, hq, hb⟩ := covData_sound cov hc box
  have k := bt (List.all_eq_true.mp hk q hq)
  obtain ⟨L, hL, e⟩ := List.any_eq_true.mp k.2
  have e1 := Nat.eq_of_beq_eq_true (bt e).1
  have e2 := Nat.eq_of_beq_eq_true (bt e).2
  have k1 := bt (bt k.1).1
  have k2 := bt (bt k.1).2
  obtain ⟨R, G, hR, hG, h⟩ := hl L hL
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have H : ∀ k s, (rows S)[k]? = some s → InS s (slot 48 L.lo k) (slot 48 L.hi k) (Q ∘ Y) := by
    intro k s hk
    rw [e1, e2]
    rcases k with _ | _ | _ | _ | _ | _ | k
    · cases hk
      exact ⟨by have : ((slot 48 q.1 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb0.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 63, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 0 : ℕ) : ℝ) := hb0.2
           linarith⟩
    · cases hk
      exact ⟨by have : ((slot 48 q.1 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb1.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 63, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 1 : ℕ) : ℝ) := hb1.2
           linarith⟩
    · cases hk
      exact ⟨by have : ((slot 48 q.1 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb2.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 63, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 2 : ℕ) : ℝ) := hb2.2
           linarith⟩
    · cases hk; exact up g0 (nb k1.1) (nb k2.1)
    · cases hk; exact up g1 (nb (bt k1.2).1) (nb (bt k2.2).1)
    · cases hk; exact up g2 (nb (bt k1.2).2) (nb (bt k2.2).2)
    · simp [rows] at hk
  obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hR I.tab I.ball H h
  obtain ⟨q', l', g'⟩ := hG C Qr c1
  rcases Target.goal_sound t cr I.min (inB_mono c2 l') g' with h | ⟨s, hs, τ, Q', m'⟩
  · exact Or.inl (Glue.congruent_iso Q h)
  · exact Or.inr ⟨s, hs, τ, Q.trans Q', by simpa [Function.comp_def] using m'⟩
end T21.Start
#print axioms T21.Start.ball_of_leaves
