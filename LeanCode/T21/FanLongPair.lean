import T21.FanLongCell
import T21.TwoFourBase

/-! Soundness of the checks of `FanLong.lean` for one cell: the pair of marks and the constants. -/
noncomputable section
namespace T21.Long
open Finset Two

theorem posRow_sound {X H : ℤ} (hX : X = 2 * H) {n : ℕ} {d c : ℤ} (hd : 0 < d) {cuts : List ℤ} {q : List PK}
    (h : posRow X H n d c cuts q = true) {F : ℝ × ℝ → ℝ} (hF : RL (Rel X) q F) {r y : ℝ}
    (h0 : (c : ℝ) ≤ d * r) (h1 : d * r ≤ last c cuts) (y0 : 0 ≤ y) (y1 : y < 1) : 0 < F (r, y) := by
  unfold posRow at h
  split at h
  · exact absurd h (by simp)
  · rename_i e
    refine pos_bern (sem_pk X) (I := fun s => (c : ℝ) ≤ d * s ∧ d * s ≤ last c cuts) hF (by rw [e]; simp) (fun a ha F' hF' i hi => ?_) r ⟨h0, h1⟩ y y0 y1
    rw [e] at ha
    exact hF'.posOn hX hd (List.all_eq_true.mp h a ha) hi.1 hi.2

variable {D : Da}

/-- `∑ ρ f g P^(k)`, not divided by the units. -/
def Da.Z (D : Da) (f g : List ℤ) (k : ℕ) (t : ℝ) : ℝ := ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (f.getD l 0 * g.getD l 0) : ℝ) * Zonal.D l k t

theorem serD_fc (o : D.Ok) (f g : List ℤ) (k : ℕ) (t : ℝ) : serD k (fcI D f g) t = D.Z f g k t := by
  rw [fcI, serD_tab0 k _ (by rw [o.r0, zero_mul])]
  exact sum_congr rfl fun l _ => by push_cast; rfl

theorem fc_length (f g : List ℤ) : (fcI D f g).length ≤ 22 := by rw [fcI, tab_length]; norm_num

theorem pair_split (o : D.Ok) (t u : ℝ) : D.pair t u =
    (D.Z D.J.b0 D.I.b0 0 t + u * D.Z D.J.b0 D.I.b1 1 t + (2*u^2 - (1-t^2)) * D.Z D.J.b0 D.I.b2 2 t +
      (1-t^2) * (D.Z D.J.b1 D.I.b0 1 t + u * D.Z D.J.b1 D.I.b1 2 t + 2*t * D.Z D.J.b1 D.I.b2 2 t + (2*u^2 - (1-t^2)) * D.Z D.J.b1 D.I.b2 3 t) -
      t*u * (D.Z D.J.b1 D.I.b1 1 t + 4*u * D.Z D.J.b1 D.I.b2 2 t)) / D.D₀ := by
  have R0 := o.R; have S0 := o.S
  simp only [Da.pair, Da.Z, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun l _ => ?_
  simp only [Da.r, Da.bI, Da.bJ, Da.c, Da.D₀, mF, mFt, mFu]; push_cast; field_simp; ring

theorem jj_eq (o : D.Ok) : D.jj = jjI D / (4398046511104 * D.D₀) := by
  have R0 := o.R; have S0 := o.S; have D0 := o.D0
  rw [eq_div_iff (by positivity), jjI, sumI_tab, o.r0, Da.jj, sum_mul]
  simp only [zero_mul, Int.cast_zero, zero_add]
  refine sum_congr rfl fun l hl => ?_
  have l16 : l < 16 := by have := (mem_Icc.mp hl).2; omega
  have h1 := rad_one 1 (by norm_num) l (by omega)
  rw [show rad1 = rads 1 from rfl]
  push_cast
  rw [← h1]
  simp only [Da.r, Da.bJ, Da.c, Da.D₀]; push_cast; field_simp

theorem pair_sound (o : D.Ok) {r0 r1 : ℤ} {b : Bx} {c : Ce}
    (h : posRow D.X D.H 36 1000 r0 c.cu (pairO (up (pk D.X)) D ((tbO (pk D.X) D).map fun x => [x]) c.α c.β c.γ
      [(pk D.X).of [b.u0], (pk D.X).of [b.u1 - b.u0]]) = true) (e : last r0 c.cu = r1)
    {r t u : ℝ} (rp : 0 < r) (h0 : (r0 : ℝ) ≤ 1000 * r) (h1 : 1000 * r ≤ r1) (ht : t = 1 - r^2/2)
    (u0 : (b.u0 : ℝ) ≤ 100000 * u) (u1 : 100000 * u < b.u1) :
    (c.α + c.β * u + c.γ * t) / 1000000000 < r⁻¹ + (D.I.c / D.S * u + D.J.c / D.S * (1-t^2)) * r⁻¹^3 - D.pair t u - D.jj * (1-t^2) / 2 := by
  have R0 := o.R; have S0 := o.S; have D0 := o.D0
  have p : (0 : ℝ) < b.u1 - b.u0 := by linarith
  obtain ⟨y, y0, y1, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ b.u0 + y * (b.u1 - b.u0) = 100000 * u :=
    ⟨(100000 * u - b.u0) / (b.u1 - b.u0), div_nonneg (by linarith) p.le, by rw [div_lt_one p]; linarith, by field_simp; ring⟩
  have s1 := sem_pk D.X
  have s := sem_up s1
  have U : RL (Rel D.X) [(pk D.X).of [b.u0], (pk D.X).of [b.u1 - b.u0]] fun i : ℝ × ℝ => (b.u0 : ℝ) + i.2 * (b.u1 - b.u0) :=
    ⟨_, _, s1.of [b.u0], RL.const (s1.of [b.u1 - b.u0]), fun i x => by simp⟩
  have L := fun f g k => RL.const (Rel.lin D.X (fcI D f g) k)
  have τ := s.of [2, 0, -1]
  have T := s.of [0, 0, 4, 0, -1]
  have uu := s.mul U U
  have w := s.add (s.smul 8 uu) (s.smul (-10000000000) T)
  have m := s.add (s.smul 160000000000 (L D.J.b0 D.I.b0 rad0)) (s.add (s.smul 1600000 (s.mul U (L D.J.b0 D.I.b1 rad1)))
    (s.add (s.smul 4 (s.mul w (L D.J.b0 D.I.b2 rad2)))
    (s.add (s.smul 40000000000 (s.mul T (L D.J.b1 D.I.b0 rad1))) (s.add (s.smul 400000 (s.mul T (s.mul U (L D.J.b1 D.I.b1 rad2))))
    (s.add (s.smul 40000000000 (s.mul T (s.mul τ (L D.J.b1 D.I.b2 rad2))))
    (s.add (s.mul T (s.mul w (L D.J.b1 D.I.b2 rad3)))
    (s.add (s.smul (-800000) (s.mul τ (s.mul U (L D.J.b1 D.I.b1 rad1)))) (s.smul (-32) (s.mul τ (s.mul uu (L D.J.b1 D.I.b2 rad2))))))))))) 
  have g := s.add (s.smul 1000000000 (s.add (s.of [0, 0, 703687441776640000000000 * D.D₀])
      (s.smul (4398046511104 * (D.R * D.S)) (s.add (s.smul (1600000 * D.I.c) U) (s.of [0, 0, 160000000000 * D.J.c, 0, -(40000000000 * D.J.c)])))))
    (s.mul (s.of [0, 0, 0, -1]) (s.add (s.smul 1000000000 (s.add m (s.smul (20000000000 * jjI D) T)))
      (s.smul (4398046511104 * D.D₀) (s.add (s.of [160000000000 * c.α + 160000000000 * c.γ, 0, -(80000000000 * c.γ)]) (s.smul (1600000 * c.β) U)))))
  have G := posRow_sound o.X (by norm_num) h g (r := r) (y := y) (by push_cast; exact h0) (by rw [e]; push_cast; exact h1) y0 y1
  clear g m w uu T τ L U s s1
  rw [show rad0 = rads 0 from rfl, show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl, show rad3 = rads 3 from rfl] at G
  simp only [lin_rad 0 (by norm_num) _ (fc_length _ _), lin_rad 1 (by norm_num) _ (fc_length _ _), lin_rad 2 (by norm_num) _ (fc_length _ _),
    lin_rad 3 (by norm_num) _ (fc_length _ _), ← ht, serD_fc o, hy, ev_cons, ev_nil, id] at G
  rw [pair_split o, jj_eq o]
  generalize D.Z D.J.b0 D.I.b0 0 t = a0 at G ⊢
  generalize D.Z D.J.b0 D.I.b1 1 t = a1 at G ⊢
  generalize D.Z D.J.b0 D.I.b2 2 t = a2 at G ⊢
  generalize D.Z D.J.b1 D.I.b0 1 t = b1 at G ⊢
  generalize D.Z D.J.b1 D.I.b1 2 t = b2 at G ⊢
  generalize D.Z D.J.b1 D.I.b1 1 t = c1 at G ⊢
  generalize D.Z D.J.b1 D.I.b2 2 t = d2 at G ⊢
  generalize D.Z D.J.b1 D.I.b2 3 t = d3 at G ⊢
  rw [← sub_pos]
  have key : 0 < 703687441776640000000000000000000 * (D.D₀ : ℝ) * r^3 * (r⁻¹ + (D.I.c / D.S * u + D.J.c / D.S * (1-t^2)) * r⁻¹^3 -
      (a0 + u * a1 + (2*u^2 - (1-t^2)) * a2 + (1-t^2) * (b1 + u * b2 + 2*t * d2 + (2*u^2 - (1-t^2)) * d3) - t*u * (c1 + 4*u * d2)) / D.D₀ -
      jjI D / (4398046511104 * D.D₀) * (1-t^2) / 2 - (c.α + c.β * u + c.γ * t) / 1000000000) := by
    refine G.trans_eq ?_
    have hr : (r : ℝ)^4 = 4 * r^2 - 4 * (1 - t^2) := by rw [ht]; ring
    have hr2 : r^2 = 2 - 2 * t := by rw [ht]; ring
    have T4 : r * (0 + r * (0 + r * (4 + r * (0 + r * (-1 + r * 0))))) = 0 ∨ True := .inr trivial
    simp only [Da.D₀]
    push_cast
    field_simp
    rw [ht]
    ring
  exact pos_of_mul_pos_right key (by positivity)

/-! ### Constants -/

theorem oneI_le (o : D.Ok) {p : Pl} (M0 : (0 : ℝ) < p.M) : (oneI D p : ℝ) ≤ 1000000000 * (-(19 * D.g p 0) + D.hI p) := by
  have R0 := o.R; have S0 := o.S; have D0 := o.D0
  have a : (((-(19 * gI D p 0 * 1000000000)) / (p.M * D.S) : ℤ) : ℝ) ≤ 1000000000 * -(19 * D.g p 0) := by
    have q : (0 : ℝ) < (p.M * D.S : ℤ) := by push_cast; positivity
    have h : (((-(19 * gI D p 0 * 1000000000)) / (p.M * D.S) : ℤ) : ℝ) * (p.M * D.S : ℤ) ≤ (-(19 * gI D p 0 * 1000000000) : ℤ) := by
      exact_mod_cast Int.ediv_mul_le (-(19 * gI D p 0 * 1000000000)) (by exact_mod_cast q.ne')
    rw [← le_div_iff₀ q] at h
    refine h.trans_eq ?_
    rw [Da.g]; push_cast; field_simp
  have b := flr_le (-1) (lin (cfI D p D.I.b0) leg) p.S M0 (d := 2097152 * (D.D₀ * p.M)) (by push_cast; positivity)
  have c := flr_le (-p.A) (der (lin (cfI D p D.I.b1) leg)) p.S M0 (d := 2097152 * (D.D₀ * (p.M * p.M))) (by push_cast; positivity)
  have d := flr_le (p.M * p.M - p.S * p.S - 2 * (p.A * p.A)) (der (der (lin (cfI D p D.I.b2) leg))) p.S M0
    (d := 2097152 * (D.D₀ * (p.M * (p.M * p.M)))) (by push_cast; positivity)
  rw [ev_lin _ (cf_length _ _), ser_eq, serD_cf o] at b
  rw [ev_lin1 _ (cf_length _ _), serD_cf o] at c
  rw [ev_lin2 _ (cf_length _ _), serD_cf o] at d
  have e : D.hI p = -(∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.I.b0.getD l 0) : ℝ) * Zonal.D l 0 (p.S / p.M)) / (D.D₀ * p.M) +
      (-p.A * (∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.I.b1.getD l 0) : ℝ) * Zonal.D l 1 (p.S / p.M)) / (D.D₀ * (p.M * p.M)) +
      (p.M * p.M - p.S * p.S - 2 * (p.A * p.A)) * (∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.I.b2.getD l 0) : ℝ) * Zonal.D l 2 (p.S / p.M)) /
        (D.D₀ * (p.M * (p.M * p.M)))) := by
    simp only [Da.hI, mul_sum, ← sum_neg_distrib, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Da.r, Da.g, Da.bI, Da.c, Da.D₀, mF]; push_cast; field_simp; ring
  rw [e]
  simp only [oneI]
  push_cast at a b c d ⊢
  refine (add_le_add a (add_le_add b (add_le_add c d))).trans_eq ?_
  field_simp

theorem twoI_le (o : D.Ok) {p p' : Pl} (M0 : (0 : ℝ) < p.M) (M1 : (0 : ℝ) < p'.M) : (twoI D p p' : ℝ) ≤ 1000000000 * (D.hP p p' / 2) := by
  have R0 := o.R; have S0 := o.S; have D0 := o.D0
  have b := flr_le (-1) (lin (tab 16 fun l => D.rho.getD l 0 * (gI D p l * gI D p' l)) leg) (p.S * p'.S + p.A * p'.A + p.B * p'.B)
    (m := p.M * p'.M) (d := 4194304 * (D.D₀ * (p.M * p'.M))) (by push_cast; positivity) (by push_cast; positivity)
  rw [ev_lin _ (by rw [tab_length]; norm_num), ser_eq, serD_tab0 0 _ (by rw [o.r0, zero_mul])] at b
  rw [twoI]
  refine b.trans_eq ?_
  rw [Da.hP]
  push_cast
  generalize ((p.S : ℝ) * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M) = x
  have e : ∑ l ∈ Icc 1 15, D.r l * (D.g p l * D.g p' l * Zonal.P l x) =
      (∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * gI D p' l) : ℝ) * Zonal.D l 0 x) / (D.D₀ * (p.M * p'.M)) := by
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    simp only [Da.r, Da.g, Da.D₀, Zonal.P]; push_cast; field_simp
  rw [e]
  field_simp; ring

theorem sumI_map (L : List Pl) (f : Pl → ℤ) : (sumI (L.map f) : ℝ) = (L.map fun p => (f p : ℝ)).sum := by
  induction L with
  | nil => simp [sumI]
  | cons a L ih => simp only [List.map_cons, sumI, List.sum_cons]; push_cast; rw [ih]

theorem sum_map_le {L : List Pl} {f g : Pl → ℝ} (h : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum :=
  List.sum_le_sum h

theorem constI_le (o : D.Ok) {L : List Pl} (M0 : ∀ p ∈ L, (0 : ℝ) < p.M) :
    (constI D L : ℝ) ≤ 1000000000 * ((L.map fun p => -(19 * D.g p 0) + D.hI p).sum + (L.map fun p => (L.map fun p' => D.hP p p').sum).sum / 2) := by
  rw [constI]
  push_cast
  rw [sumI_map, sumI_map]
  have a := sum_map_le (f := fun p => (oneI D p : ℝ)) (g := fun p => 1000000000 * (-(19 * D.g p 0) + D.hI p)) fun p hp => oneI_le o (M0 p hp)
  have b := sum_map_le (f := fun p => ((sumI (L.map (twoI D p)) : ℤ) : ℝ)) (g := fun p => 500000000 * (L.map fun p' => D.hP p p').sum) fun p hp => by
    rw [sumI_map, ← List.sum_map_mul_left]
    exact sum_map_le fun p' hp' => (twoI_le o (M0 p hp) (M0 p' hp')).trans_eq (by ring)
  rw [List.sum_map_mul_left] at a b
  linarith

end T21.Long
