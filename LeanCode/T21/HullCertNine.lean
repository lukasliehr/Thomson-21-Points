import T21.HullCertTest
import T21.HullCertEnt
import T21.HullCertFit

/-! # A hull that passes the compact test is not the hull of a minimizer -/
noncomputable section
namespace T21.HC9
open Finset T21.Hull27 CaseGeometry
open T21.Gen hiding nx
open T21.Cls hiding byt lab1
open T21.HC1 (Dat Good bt bt_lt bt_split nx nx_lt nx3 nx_inj Darts darts_of Lay lay_of partner tri_facts lg qn fit_bound long long_symm)
open scoped Classical

theorem nx_a (x : ℕ) : 3 * (x / 3) + (x % 3 + 1) % 3 = nx x := rfl
theorem nx_b (x : ℕ) : 3 * (x / 3) + (x % 3 + 2) % 3 = nx (nx x) := by unfold nx; omega
theorem pq_nx (y : ℕ → ℕ) (x : ℕ) : pq y x = pl (y (nx x)) (y (nx (nx x))) := by unfold pq; rw [nx_a, nx_b]
theorem bt_byt (F k : ℕ) : bt F (8 * k) 8 = byt F k := by unfold bt byt; rw [pow_mul]; norm_num

/-! ### Codes -/
theorem and27 : ∀ c < 64, c &&& 27 = 0 → c % 4 = 0 ∧ c / 8 % 4 = 0 := by decide +kernel
theorem cod_lt32 : ∀ k < 16, cod k < 32 := by decide +kernel
theorem code_sum {n c : ℕ} (hn : n < 2 ^ 19) (h : (n + 2 ^ 19 * c) &&& 14155776 = 0) : c &&& 27 = 0 := by
  have := and_split hn (by positivity : 0 < 2 ^ 19) c 27
  rw [Nat.and_zero, zero_add, zero_add, show 2 ^ 19 * 27 = 14155776 by norm_num, h] at this
  omega

/-! ### The corners of a side -/
section sides
variable {Y : Config} {T : Atlas} {F : ℕ}
/-- the other corner opposite to the same side -/
theorem other (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas) (D : Darts F) (fit : Fit T F) {x : ℕ} (hx : x < 114) :
    ∃ x' < 114, x' ≠ x ∧ fv F (nx x') = fv F (nx (nx x)) ∧ fv F (nx (nx x')) = fv F (nx x) ∧ (range 114).filter (fun z => pq (fv F) z = pq (fv F) x) = {x, x'} := by
  obtain ⟨φ, inj, tri⟩ := fit
  have L := lay_of inj tri
  obtain ⟨r, pure, cnt⟩ := tri_facts h07 hY A hT
  obtain ⟨y, hy, e1, e2, -⟩ := partner L D r cnt (nx_lt hx)
  have ne : fv F (nx x) ≠ fv F (nx (nx x)) := fun e => r.ne (L.tri _ (nx_lt hx)).a.edge (by rw [e])
  have a1 : fv F (nx (nx (nx y))) = fv F (nx (nx x)) := by rw [nx3, e1]
  have a2 : fv F (nx (nx (nx (nx y)))) = fv F (nx x) := by rw [show nx (nx (nx (nx y))) = nx y from nx3 _, e2]
  have hy' : nx (nx y) < 114 := nx_lt (nx_lt hy)
  refine ⟨nx (nx y), hy', fun e => ne (by rw [← a1, e]), a1, a2, ?_⟩
  have le (z : ℕ) (hz : z < 114) : fv F z ≤ 21 := (D.1 z hz).2.1
  ext z
  rw [mem_filter, mem_range, mem_insert, mem_singleton, pq_nx, pq_nx]
  constructor
  · rintro ⟨hz, e⟩
    rcases pl_inj (le _ (nx_lt hz)) (le _ (nx_lt (nx_lt hz))) (le _ (nx_lt hx)) (le _ (nx_lt (nx_lt hx))) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (nx_inj (D.2 _ (nx_lt hz) _ (nx_lt hx) h1 h2))
    · exact .inr (nx_inj (D.2 _ (nx_lt hz) _ (nx_lt hy') (h1.trans a1.symm) (h2.trans a2.symm)))
  · rintro (rfl | rfl)
    · exact ⟨hx, rfl⟩
    · refine ⟨hy', ?_⟩
      rw [a1, a2]; unfold pl; rw [min_comm, max_comm]
end sides

theorem mod_qk {c o r : ℕ} (hc : c < 4) (ho : o < 4) : (c + 4 * o + 16 * r) % 16 = c + 4 * o := by omega
theorem colour_lt (DT r : ℕ) : colour DT r < 4 := by
  have : colour DT r = bt DT (2 * r) 2 := HC1.fld_eq DT (2 * r) 2 (by norm_num)
  rw [this]; exact bt_lt _ _ 2
theorem qk_eq (DT : ℕ) {r o : ℕ} (hr : r < 16) : qk DT (r + 16 * o) = colour DT r + 4 * o + 16 * r := by
  have h1 : Nat.land (r + 16 * o) 15 = r := by rw [mod16]; omega
  have h2 : Nat.shiftRight (r + 16 * o) 4 = o := by rw [show Nat.shiftRight (r + 16 * o) 4 = (r + 16 * o) / 2 ^ 4 from Nat.shiftRight_eq_div_pow _ _]; omega
  show colour DT (Nat.land (r + 16 * o) 15) + (4 * Nat.shiftRight (r + 16 * o) 4 + 16 * Nat.land (r + 16 * o) 15) = _
  rw [h1, h2]; ring

set_option maxHeartbeats 1000000 in
/-- **A hull that passes the test is not the hull of a minimizer, nor its mirror image.** `ent` comes from the checks of the table (`cells_sound`), `wts` and
`thr` compare the constants of the program with the data of the certificate. -/

theorem nine_none (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {C : Dat} (ok : C.OK) {P dl th n DT h0 : ℕ} (hn : n ≤ 16384)
    (hd : ∀ r ≤ 8, ww dl r < 798915) (ent : ∀ i < n, Ent C DT h0 (entry P i)) (wts : ∀ r ≤ 8, wt C.T.d (16 * r) = ww dl r)
    (thr : (1000000 * 2 ^ 20 * (2 * U + 456 - Face.e0 C.H) + 6283186 * (21 * C.m) : ℝ) ≤ th + 38 * 1000000 * h0)
    {F D : ℕ} (h : hull9n P dl th n F D = true) (g : darts 38 F 0 = true) {T : Atlas} (hT : T = A.atlas ∨ T = flip A.atlas) : ¬ Fit T F := by
  intro fit
  have Da := darts_of g
  have R : Res P dl th n D (fv F) := hull9_sound hn hd h (fun j hj => ⟨(Da.1 j hj).1, (Da.1 j hj).2.1⟩) fun j hj => by rw [bt_byt]; exact (Da.1 j hj).2.2
  let la : ℕ → ℕ := fun v => lb D (v - 1)
  let cl : ℕ → ℕ := fun v => colour DT (la v)
  have small (v : ℕ) : cl v < 4 := colour_lt _ _
  have la8 (x : ℕ) (hx : x < 114) : la (fv F x) ≤ 8 := R.lab _ (by have := Da.1 x hx; omega)
  have E (i : ℕ) (hi : i < 38) : Ent C DT h0 (en P D i) := ent _ (R.pos i hi)
  -- the numbers of the corners
  have key (x : ℕ) (hx : x < 114) : qk DT (bt (en P D (x / 3)) (72 + 8 * (x % 3)) 8) = qn F cl la (oo D x) x := by
    rw [R.key x hx, qk_eq DT (by have := la8 x hx; exact lt_of_le_of_lt this (by norm_num))]; rfl
  have md (x : ℕ) : qn F cl la (oo D x) x % 16 = cl (fv F x) + 4 * oo D x := mod_qk (small _) (oo_lt D x)
  have pks (x : ℕ) (hx : x < 114) : pk (en P D) x = bt (en P D (x / 3)) (24 * (x % 3)) 18 + 2 ^ 19 * cod (cl (fv F x) + 4 * oo D x) := by
    have e := E (x / 3) (by omega)
    have k := key x hx
    have s := bt_split (en P D (x / 3)) (24 * (x % 3)) 18 6
    have m := md x
    unfold pk
    have c : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases c with c | c | c <;> rw [c] at k s ⊢ <;> norm_num at k s ⊢ <;> rw [s]
    · rw [e.c0, k, m]; ring
    · rw [e.c1, k, m]; ring
    · rw [e.c2, k, m]; ring
  let nn : ℕ → ℕ := fun x => bt (en P D (x / 3)) (24 * (x % 3)) 18
  have nn_lt (x : ℕ) : nn x < 2 ^ 18 := bt_lt _ _ _
  -- two corners of the same side
  have two (x : ℕ) (hx : x < 114) := other h07 hY A hT Da fit hx
  have sum2 {x x' : ℕ} (hx : x < 114) (hx' : x' < 114) : pk (en P D) x + pk (en P D) x' = (nn x + nn x') + 2 ^ 19 * (cod (cl (fv F x) + 4 * oo D x) + cod (cl (fv F x') + 4 * oo D x')) := by
    rw [pks x hx, pks x' hx']; ring
  have pz (x : ℕ) (hx : x < 114) : 1 ≤ pq (fv F) x ∧ pq (fv F) x < 1024 := by
    have a := Da.1 _ (nx_lt hx); have b := Da.1 _ (nx_lt (nx_lt hx))
    rw [pq_nx]; exact ⟨pl_pos a.1 b.1, pl_lt a.2.1 b.2.1⟩
  have op : ∀ x < 114, ∀ x' < 114, fv F (nx x) = fv F (nx (nx x')) → fv F (nx (nx x)) = fv F (nx x') → oo D x = cl (fv F x') := by
    intro x hx z hz e1 e2
    obtain ⟨x', hx', ne, a1, a2, fib⟩ := two x hx
    obtain rfl : z = x' := nx_inj (Da.2 _ (nx_lt hz) _ (nx_lt hx') (e2.symm.trans a1.symm) (e1.symm.trans a2.symm))
    have c := R.code _ (pz x hx).1 (pz x hx).2
    rw [fib, sum_pair ne.symm, sum2 hx hz] at c
    have k1 : cl (fv F x) + 4 * oo D x < 16 := by have := small (fv F x); have := oo_lt D x; omega
    have k2 : cl (fv F z) + 4 * oo D z < 16 := by have := small (fv F z); have := oo_lt D z; omega
    have c := code_sum (by have := nn_lt x; have := nn_lt z; omega) c
    obtain ⟨c1, c2⟩ := and27 _ (by have := cod_lt32 _ k1; have := cod_lt32 _ k2; omega) c
    have s := cod_swap _ k1 _ k2 c1 c2
    have s1 := small (fv F x); have s2 := small (fv F z); have s3 := oo_lt D x; have s4 := oo_lt D z
    generalize cl (fv F x) = a at *; generalize cl (fv F z) = b at *; generalize oo D x = p at *; generalize oo D z = q at *
    rw [show (a + 4 * p) / 4 = p by omega, show (a + 4 * p) % 4 = a by omega] at s
    omega
  obtain ⟨φ, bound⟩ := fit_bound h07 hY A ok hT Da fit cl la (oo D) small op
  let l : ℕ → Bool := lg Y F φ
  let f : ℕ → ℝ := fun x => ((l x).toNat : ℝ) * (131072 - nn x)
  have key := bound (fun i => ((h0 : ℝ) + (en P D i / 2 ^ 96 : ℕ) + (f (3 * i) + f (3 * i + 1) + f (3 * i + 2))) / 2 ^ 20 - 12) (fun i hi => by
    obtain ⟨v, G, b⟩ := (E i hi).ex
    have d0 : 3 * i / 3 = i ∧ 3 * i % 3 = 0 := by omega
    have d1 : (3 * i + 1) / 3 = i ∧ (3 * i + 1) % 3 = 1 := by omega
    have d2 : (3 * i + 2) / 3 = i ∧ (3 * i + 2) % 3 = 2 := by omega
    have k0 := key (3 * i) (by omega); have k1 := key (3 * i + 1) (by omega); have k2 := key (3 * i + 2) (by omega)
    rw [d0.1, d0.2] at k0; rw [d1.1, d1.2] at k1; rw [d2.1, d2.2] at k2
    refine ⟨v, by rw [← k0, ← k1, ← k2]; exact G, ?_⟩
    have b := b (l (3 * i)) (l (3 * i + 1)) (l (3 * i + 2))
    have n0 : nn (3 * i) = bt (en P D i) 0 18 := by show bt (en P D (3 * i / 3)) (24 * (3 * i % 3)) 18 = _; rw [d0.1, d0.2]
    have n1 : nn (3 * i + 1) = bt (en P D i) 24 18 := by show bt (en P D ((3 * i + 1) / 3)) (24 * ((3 * i + 1) % 3)) 18 = _; rw [d1.1, d1.2]
    have n2 : nn (3 * i + 2) = bt (en P D i) 48 18 := by show bt (en P D ((3 * i + 2) / 3)) (24 * ((3 * i + 2) % 3)) 18 = _; rw [d2.1, d2.2]
    rw [← n0, ← n1, ← n2] at b
    have b : ((h0 + en P D i / 2 ^ 96 + 131072 * ((l (3 * i)).toNat + (l (3 * i + 1)).toNat + (l (3 * i + 2)).toNat) : ℕ) : ℝ) ≤
        ((v (l (3 * i)) (l (3 * i + 1)) (l (3 * i + 2)) + ((l (3 * i)).toNat * nn (3 * i) + (l (3 * i + 1)).toNat * nn (3 * i + 1) + (l (3 * i + 2)).toNat * nn (3 * i + 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr b
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add (v _ _ _), Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at b
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ (by positivity)) 12
    show (h0 : ℝ) + (en P D i / 2 ^ 96 : ℕ) + (((l (3 * i)).toNat : ℝ) * (131072 - nn (3 * i)) + ((l (3 * i + 1)).toNat : ℝ) * (131072 - nn (3 * i + 1)) +
      ((l (3 * i + 2)).toNat : ℝ) * (131072 - nn (3 * i + 2))) ≤ (v (l (3 * i)) (l (3 * i + 1)) (l (3 * i + 2)) : ℕ)
    push_cast at b ⊢
    linarith)
  -- the long sides, edge by edge
  have edge (z : ℕ) : -(ls (∑ x ∈ range 114 with pq (fv F) x = z, pk (en P D) x) : ℝ) ≤ ∑ x ∈ range 114 with pq (fv F) x = z, f x := by
    rcases (filter (fun x => pq (fv F) x = z) (range 114)).eq_empty_or_nonempty with e | ⟨x, mx⟩
    · rw [e, sum_empty, sum_empty]; exact neg_nonpos.mpr (Nat.cast_nonneg _)
    · have hx := mem_range.mp (mem_filter.mp mx).1
      have ez := (mem_filter.mp mx).2
      clear mx; subst ez
      obtain ⟨x', hx', ne, a1, a2, fib⟩ := two x hx
      rw [fib, sum_pair ne.symm, sum_pair ne.symm, sum2 hx hx']
      have ll : l x' = l x := by show long Y (φ (fv F (nx x'))) (φ (fv F (nx (nx x')))) = long Y (φ (fv F (nx x))) (φ (fv F (nx (nx x)))); rw [a1, a2, long_symm]
      have s := ls_ge (n := nn x + nn x') (c := cod (cl (fv F x) + 4 * oo D x) + cod (cl (fv F x') + 4 * oo D x')) (by have := nn_lt x; have := nn_lt x'; omega)
      generalize ls _ = q at s ⊢
      have s : ((nn x + nn x' : ℕ) : ℝ) ≤ ((q + 2 ^ 18 : ℕ) : ℝ) := Nat.cast_le.mpr s
      push_cast at s
      show -(q : ℝ) ≤ ((l x).toNat : ℝ) * (131072 - nn x) + ((l x').toNat : ℝ) * (131072 - nn x')
      rw [ll]
      have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      cases l x
      · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]; linarith
      · simp only [Bool.toNat_true, Nat.cast_one, one_mul]; linarith
  have total : -((∑ z ∈ range 1023, ls (∑ x ∈ range 114 with pq (fv F) x = z + 1, pk (en P D) x) : ℕ) : ℝ) ≤ ∑ x ∈ range 114, f x := by
    have s : ∑ x ∈ range 114, f x = ∑ z ∈ range 1023, ∑ x ∈ range 114 with pq (fv F) x = z + 1, f x := by
      rw [← sum_fiberwise_of_maps_to (g := pq (fv F)) (t := range 1024) fun x hx => mem_range.mpr (pz x (mem_range.mp hx)).2, sum_range_succ',
        filter_eq_empty_iff.mpr fun x hx => by have := (pz x (mem_range.mp hx)).1; omega, sum_empty, add_zero]
    rw [s, Nat.cast_sum, ← sum_neg_distrib]
    exact sum_le_sum fun z _ => edge (z + 1)
  -- the sums
  have s1 : ∑ i ∈ range 38, (((h0 : ℝ) + (en P D i / 2 ^ 96 : ℕ) + (f (3 * i) + f (3 * i + 1) + f (3 * i + 2))) / 2 ^ 20 - 12) =
      (38 * h0 + ((∑ i ∈ range 38, en P D i / 2 ^ 96 : ℕ) : ℝ) + ∑ x ∈ range 114, f x) / 2 ^ 20 - 456 := by
    have t : ∑ x ∈ range 114, f x = ∑ i ∈ range 38, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
      have (n : ℕ) : ∑ x ∈ range (3 * n), f x = ∑ i ∈ range n, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
      exact this 38
    rw [t, Nat.cast_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    norm_num
  have s2 : ∑ v ∈ range 21, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (v + 1)) / 2 ^ 20) = (21 * C.m + ((∑ v ∈ range 21, ww dl (lb D v) : ℕ) : ℝ)) / 2 ^ 20 := by
    have a : ∀ v ∈ range 21, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (v + 1)) / 2 ^ 20) = (C.m : ℝ) / 2 ^ 20 + (ww dl (lb D v) : ℕ) / 2 ^ 20 := fun v hv => by
      show _ + ((wt C.T.d (16 * lb D v) : ℕ) : ℝ) / _ = _
      rw [wts _ (R.lab v (mem_range.mp hv))]
    rw [sum_congr rfl a, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, Nat.cast_sum]
    push_cast; ring
  rw [s1, s2] at key
  have emin := (h07.s07 Y hY).1
  have RS : ((th + (6283186 * ∑ v ∈ range 21, ww dl (lb D v) + 1000000 * ∑ z ∈ range 1023, ls (∑ x ∈ range 114 with pq (fv F) x = z + 1, pk (en P D) x)) : ℕ) : ℝ) ≤
    ((1000000 * ∑ i ∈ range 38, HC9.en P D i / 2 ^ 96 : ℕ) : ℝ) := Nat.cast_le.mpr R.sum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at RS
  have pi := Real.pi_lt_d6
  have w0 : (0 : ℝ) ≤ 21 * C.m + ((∑ v ∈ range 21, ww dl (lb D v) : ℕ) : ℝ) :=
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have pw := mul_le_mul_of_nonneg_right pi.le w0
  generalize ((∑ v ∈ range 21, ww dl (lb D v) : ℕ) : ℝ) = W at *
  generalize ((∑ z ∈ range 1023, ls (∑ x ∈ range 114 with pq (fv F) x = z + 1, pk (HC9.en P D) x) : ℕ) : ℝ) = Q at *
  generalize ((∑ i ∈ range 38, HC9.en P D i / 2 ^ 96 : ℕ) : ℝ) = H at *
  generalize ∑ x ∈ range 114, f x = G at *
  generalize Face.e0 C.H = e at *
  generalize energy Y = q at *
  generalize U = u at *
  push_cast at RS
  have k : e + ((38 * h0 + H + G) / 2 ^ 20 - 456) - 2 * (Real.pi * (21 * C.m + W)) / 2 ^ 20 ≤ 2 * q := by
    refine le_trans (le_of_eq ?_) key; ring
  generalize Real.pi * (21 * C.m + W) = pp at *
  linarith
/-- the comparison of the constants, from natural numbers -/
theorem thr_of {H : List ℕ} {m th h0 : ℕ} (h : 2 ^ 26 * 791283245 + 64 * 6283186 * (21 * m) + 21000000 * Face.K.sum H ≤ 64 * (th + 38000000 * h0) + 441000000 * H.getD 0 0) :
    (1000000 * 2 ^ 20 * (2 * U + 456 - Face.e0 H) + 6283186 * (21 * m) : ℝ) ≤ th + 38 * 1000000 * h0 := by
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  unfold U Face.e0
  linarith
end T21.HC9
#print axioms T21.HC9.nine_none
