import T21.RefPoly
import T21.RefCertK

/-! The kernel polynomials of `T21/RefCertK.lean` in a commutative ring: compatibility with ring homomorphisms,
degrees and sizes, and the reading of the digits of a packed value. -/

namespace T21.Ref.Cert
open MvPolynomial Finset

/-- The arithmetic of a commutative ring. -/
def ringAr (R : Type) [CommRing R] : Ar R := ⟨fun z => (z : R), (· + ·), (· - ·), (· * ·), fun v F => F v⟩

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : CAP.frcN v F = F v := by cases v <;> rfl

theorem frcZ_eq (v : ℤ) (F : ℤ → ℤ) : frcZ v F = F v := by
  cases v <;> exact frcN_eq _ _

theorem intAr_eq : intAr = ringAr ℤ := by
  have : frcZ = fun v F => F v := by funext v F; exact frcZ_eq v F
  unfold intAr ringAr
  rw [this]
  rfl

section ring
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

@[simp] theorem ar_int (z : ℤ) : (ringAr R).int z = (z : R) := rfl
@[simp] theorem ar_add (a b : R) : (ringAr R).add a b = a + b := rfl
@[simp] theorem ar_sub (a b : R) : (ringAr R).sub a b = a - b := rfl
@[simp] theorem ar_mul (a b : R) : (ringAr R).mul a b = a * b := rfl
@[simp] theorem ar_bind (a : R) (F : R → R) : (ringAr R).bind a F = F a := rfl

def V3.map (u : V3 R) : V3 S := ⟨f u.x, f u.y, f u.z⟩
@[simp] theorem map_x (u : V3 R) : (u.map f).x = f u.x := rfl
@[simp] theorem map_y (u : V3 R) : (u.map f).y = f u.y := rfl
@[simp] theorem map_z (u : V3 R) : (u.map f).z = f u.z := rfl

/-- The nine functions of a point. -/
def m9 (u : V3 R) : List R := [u.x, u.y, u.z, u.x * u.x, u.x * u.y, u.x * u.z, u.y * u.y, u.y * u.z, u.z * u.z]
def p9 (u v : V3 R) : List R :=
  [u.x * v.x, u.x * v.y, u.x * v.z, u.y * v.x, u.y * v.y, u.y * v.z, u.z * v.x, u.z * v.y, u.z * v.z]
theorem mon9_eq (u : V3 R) (k : List R → R) : mon9 (ringAr R) u k = k (m9 u) := rfl
theorem prod9_eq (u v : V3 R) (k : List R → R) : prod9 (ringAr R) u v k = k (p9 u v) := rfl
theorem map_m9 (u : V3 R) : (m9 u).map f = m9 (u.map f) := by simp [m9]
theorem map_p9 (u v : V3 R) : (p9 u v).map f = p9 (u.map f) (v.map f) := by simp [p9]

theorem dots_cons (A : Ar R) (w a z : ℕ) (x : R) (m : List R) (i : ℕ) :
    dots A w a z (x :: m) i = A.add (A.mul (A.int (dec w a z i)) x) (dots A w a z m (i + 1)) := rfl
theorem map_dots (w a z : ℕ) (m : List R) : ∀ i, f (dots (ringAr R) w a z m i) = dots (ringAr S) w a z (m.map f) i := by
  induction m with
  | nil => intro i; exact map_intCast f 0
  | cons x m ih => intro i; rw [List.map_cons, dots_cons, dots_cons]; simp [ih]

theorem sumN_succ (A : Ar R) (g : ℕ → R) (n : ℕ) : sumN A g (n + 1) = A.add (sumN A g n) (g n) := rfl
theorem sumN_eq (g : ℕ → R) (n : ℕ) : sumN (ringAr R) g n = ∑ k ∈ range n, g k := by
  induction n with
  | zero => exact Int.cast_zero
  | succ n ih => rw [sumN_succ, ih, sum_range_succ]; rfl

theorem sqs_eq (w z n r : ℕ) (m : List R) : sqs (ringAr R) w z n r m = ∑ t ∈ range r, dots (ringAr R) w w z m (n * t) ^ 2 := by
  rw [sqs, sumN_eq]
  exact sum_congr rfl fun t _ => (sq _).symm
theorem map_sqs (w z n r : ℕ) (m : List R) : f (sqs (ringAr R) w z n r m) = sqs (ringAr S) w z n r (m.map f) := by
  rw [sqs_eq, sqs_eq, map_sum]
  exact sum_congr rfl fun t _ => by rw [map_pow, map_dots]

theorem quad_cons (A : Ar R) (W : Wd) (r : ℕ → ℕ) (g : List R) (h : R) (m : List R) (i : ℕ) :
    quad A W r g (h :: m) i = A.add (A.mul h (dots A W.w W.a (r i) g 0)) (quad A W r g m (i + 1)) := by
  change A.add (A.mul h (CAP.frcN (r i) _)) _ = _
  rw [frcN_eq]
  rfl
theorem map_quad (W : Wd) (r : ℕ → ℕ) (g m : List R) :
    ∀ i, f (quad (ringAr R) W r g m i) = quad (ringAr S) W r (g.map f) (m.map f) i := by
  induction m with
  | nil => intro i; exact map_intCast f 0
  | cons x m ih => intro i; rw [List.map_cons, quad_cons, quad_cons]; simp [ih, map_dots]

theorem tri_cons (A : Ar R) (W : Wd) (r : ℕ → ℕ) (h : R) (m : List R) (i : ℕ) :
    tri A W r (h :: m) i = A.add (A.mul h (dots A W.w W.a (r i) (h :: m) 0)) (tri A W r m (i + 1)) := by
  change A.add (A.mul h (CAP.frcN (r i) _)) _ = _
  rw [frcN_eq]
  rfl
theorem map_tri (W : Wd) (r : ℕ → ℕ) (m : List R) :
    ∀ i, f (tri (ringAr R) W r m i) = tri (ringAr S) W r (m.map f) i := by
  induction m with
  | nil => intro i; exact map_intCast f 0
  | cons x m ih => intro i; rw [List.map_cons, tri_cons, tri_cons]; simp [ih, map_dots]

theorem map_polP (b : ℕ) (xi xj : V3 ℤ) (u v : V3 R) :
    f (polP (ringAr R) b xi xj u v) = polP (ringAr S) b xi xj (u.map f) (v.map f) := by
  simp [polP, dot3, sq3, cst3, sub3, add3]
theorem map_relP (x : V3 ℤ) (u : V3 R) : f (relP (ringAr R) x u) = relP (ringAr S) x (u.map f) := by
  simp [relP, dot3, sq3, cst3]
theorem map_nuP (U : ℕ) (u : V3 R) : f (nuP (ringAr R) U u) = nuP (ringAr S) U (u.map f) := by
  rw [nuP, map_sqs]; rfl
theorem map_sq3 (u : V3 R) : f (sq3 (ringAr R) u) = sq3 (ringAr S) (u.map f) := by simp [sq3]

theorem map_winP (c : ℕ) (xi xj : V3 ℤ) (u v : V3 R) :
    f (winP (ringAr R) c xi xj u v) = winP (ringAr S) c xi xj (u.map f) (v.map f) := by
  simp [winP, dot3, sq3, cst3, sub3]
theorem sigP_eq (y : ℕ) (u v : V3 R) :
    sigP (ringAr R) y u v = ∑ t ∈ range 6, dots (ringAr R) 44 44 y [u.x, u.y, u.z, v.x, v.y, v.z] (261 + 6 * t) ^ 2 := by
  rw [sigP, sumN_eq]
  exact sum_congr rfl fun t _ => (sq _).symm
theorem map_sigP (y : ℕ) (u v : V3 R) : f (sigP (ringAr R) y u v) = sigP (ringAr S) y (u.map f) (v.map f) := by
  rw [sigP_eq, sigP_eq, map_sum]
  exact sum_congr rfl fun t _ => by rw [map_pow, map_dots]; rfl

theorem zP_eq (W : Wd) (p q : PtD) (e : PrD) (u v : V3 R) : zP (ringAr R) W p q e u v =
    polP (ringAr R) e.b p.x q.x u v
      + (pw 123 : R) * (nuP (ringAr R) p.u u * sq3 (ringAr R) v + nuP (ringAr R) q.u v * sq3 (ringAr R) u)
      + (pw 123 : R) * dot3 (ringAr R) (cross3 (ringAr R) (cst3 (ringAr R) p.x) u) (cross3 (ringAr R) (cst3 (ringAr R) q.x) v)
      + ((W.kap * pw 84 : ℤ) : R) * dot3 (ringAr R) (so3 (ringAr R) p u) (so3 (ringAr R) q v)
      - ((pw 99 : R) * sqs (ringAr R) 44 e.y 27 9 (m9 u ++ (m9 v ++ p9 u v))
        + (pw 103 : R) * (relP (ringAr R) p.x u * dots (ringAr R) 44 44 e.y (p9 u v) 243
          + relP (ringAr R) q.x v * dots (ringAr R) 44 44 e.y (p9 u v) 252)
        + ((pw 137 : R) * quad (ringAr R) W e.k (m9 v) (m9 u) 0 + winP (ringAr R) e.c p.x q.x u v * sigP (ringAr R) e.y u v)) := rfl

theorem map_zP (W : Wd) (p q : PtD) (e : PrD) (u v : V3 R) :
    f (zP (ringAr R) W p q e u v) = zP (ringAr S) W p q e (u.map f) (v.map f) := by
  rw [zP_eq, zP_eq]
  simp only [map_sub, map_add, map_mul, map_polP, map_nuP, map_sq3, map_sqs, map_relP, map_dots, map_quad, map_winP, map_sigP, List.map_append,
    map_m9, map_p9, map_intCast]
  simp [dot3, cross3, cst3, so3]

theorem map_zero3 : (zero3 (ringAr R)).map f = zero3 (ringAr S) := by simp [V3.map, zero3]

theorem hP_eq (W : Wd) (p q : PtD) (e : PrD) (u v : V3 R) : hP (ringAr R) W p q e u v =
    zP (ringAr R) W p q e u v - zP (ringAr R) W p q e u (zero3 (ringAr R)) - zP (ringAr R) W p q e (zero3 (ringAr R)) v := rfl
theorem map_hP (W : Wd) (p q : PtD) (e : PrD) (u v : V3 R) :
    f (hP (ringAr R) W p q e u v) = hP (ringAr S) W p q e (u.map f) (v.map f) := by
  rw [hP_eq, hP_eq, map_sub, map_sub, map_zP, map_zP, map_zP, map_zero3]

theorem ptP_eq (W : Wd) (R2 la : ℤ) (p : PtD) (k : ℕ → ℕ) (u : V3 R) : ptP (ringAr R) W R2 la p k u =
    (pw 122 : R) * (relP (ringAr R) p.x u * relP (ringAr R) p.x u + sq3 (ringAr R) (cross3 (ringAr R) (cst3 (ringAr R) p.x) u))
      + nuP (ringAr R) p.u u * ((pw 123 : R) * sq3 (ringAr R) u - ((R2 * pw 107 : ℤ) : R))
      + ((W.kap * pw 83 : ℤ) : R) * sq3 (ringAr R) (so3 (ringAr R) p u)
      - (((la * pw 151 : ℤ) : R) * sq3 (ringAr R) u + (pw 137 : R) * tri (ringAr R) W k (m9 u) 0) := rfl
theorem map_ptP (W : Wd) (R2 la : ℤ) (p : PtD) (k : ℕ → ℕ) (u : V3 R) :
    f (ptP (ringAr R) W R2 la p k u) = ptP (ringAr S) W R2 la p k (u.map f) := by
  rw [ptP_eq, ptP_eq]
  simp only [map_sub, map_add, map_mul, map_nuP, map_relP, map_tri, map_m9, map_intCast, map_sq3]
  simp [sq3, cross3, cst3, so3, dot3]

theorem onP_eq (W : Wd) (R2 la : ℤ) (P : ℕ → PtD) (E : ℕ → ℕ → PrD) (K : ℕ → ℕ → ℕ) (i : ℕ) (u : V3 R) :
    onP (ringAr R) W R2 la P E K i u = ptP (ringAr R) W R2 la (P i) (K i) u +
      ∑ j ∈ range 21, if i < j then zP (ringAr R) W (P i) (P j) (E i j) u (zero3 (ringAr R))
        else if j < i then zP (ringAr R) W (P j) (P i) (E j i) (zero3 (ringAr R)) u else 0 := by
  rw [onP, sumN_eq]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  by_cases h : i < j
  · rw [if_pos h, show Nat.blt i j = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.blt i j = false from Bool.eq_false_iff.mpr fun c => h (Nat.blt_eq.mp c)]
    by_cases h' : j < i
    · rw [if_pos h', show Nat.blt j i = true from Nat.blt_eq.mpr h']; rfl
    · rw [if_neg h', show Nat.blt j i = false from Bool.eq_false_iff.mpr fun c => h' (Nat.blt_eq.mp c)]; exact Int.cast_zero
theorem map_onP (W : Wd) (R2 la : ℤ) (P : ℕ → PtD) (E : ℕ → ℕ → PrD) (K : ℕ → ℕ → ℕ) (i : ℕ) (u : V3 R) :
    f (onP (ringAr R) W R2 la P E K i u) = onP (ringAr S) W R2 la P E K i (u.map f) := by
  rw [onP_eq, onP_eq, map_add, map_ptP, map_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  split_ifs
  · rw [map_zP, map_zero3]
  · rw [map_zP, map_zero3]
  · exact map_zero f
end ring

end T21.Ref.Cert
