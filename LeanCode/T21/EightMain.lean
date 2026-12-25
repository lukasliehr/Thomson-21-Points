import T21.EightRing

/-! # The inequality of a class certificate when the degrees from 7 on have the same letter

The statements follow `T21/ClassCorner.lean` and `T21/ClassMain.lean`; the labels `la` are given by any function that satisfies `Loc`. -/
noncomputable section
namespace T21.C8
open Finset T21.Hull27 T21.Cls CaseGeometry
open T21.Face.K (Fa Pr lane)
open T21.Face (Side Outer GoodS GoodL HC VecP edgeOK bd e0 vS vL leg2)
open scoped Classical

/-- number of the corner at `x`; `y`, `z` follow in the orientation -/
def qc (T : Atlas) (la : Label → ℕ) (x y z : Label) : ℕ := dc T x + 4 * dc T (T.turn z y) + 16 * la x
theorem adr_win {T : Atlas} {la : Label → ℕ} {x y z : Label} (e : T.turn x y = z) :
    adr (qc T la y z x) (qc T la x y z) (qc T la z x y) = win T y x + 256 * la y := by
  have a := dc_lt T x; have b := dc_lt T z; have c := dc_lt T (T.turn z y); have d := dc_lt T (T.turn y x); have g := dc_lt T y
  have g' := dc_lt T (T.turn x z)
  rw [adr_eq, win, e]; unfold qc; omega

/-- What the kernel checks about the faces of a certificate. -/
structure OK (C : CD) : Prop where
  len : C.H.length ≤ 35
  side : Side (N := 70) C.p C.H (vS C.b) (vL C.b)
  out : Outer leg2 C.p C.H
  lam : C.m ≤ C.p.lam
  vb : VecP C.b
  vx : ∀ c < 4, ∀ o < 4, VecP (C.x c o)
  edge : ∀ c < 4, ∀ o < 4, edgeOK C.b (C.x c o) (C.x o c) = true
  symm : symm C.D.M C.D.A (256 * C.n) = true
  n : C.n ≤ 256
  Q : ∀ q ∈ C.Q, q < 16 * C.n
  full : Full C.D C.Q C.F
  goodS : ∀ g ∈ C.F.map (fS C.D), GoodS C.p C.m g
  goodL : ∀ g ∈ C.F.flatMap (fL C.D), GoodL C.p C.m g
  K : 3 * 2 ^ 54 ≤ C.D.K

/-- What the certificate gives for every vertex of the triangulation `T` with the labels `la`. -/
structure Loc (C : CD) (T : Atlas) (la : Label → ℕ) : Prop where
  q : ∀ v, ∀ o < 4, dc T v + 4 * o + 16 * la v ∈ C.Q
  bit : ∀ v x, T.edge v x → bit C.D.A (win T v x + 256 * la v) = true
  sum : ∀ (y : Label → Label → Bool) v, 2 * (C.m + wt C.D.d (16 * la v)) * 3141593 + ((T.nbr v).card * C.z + C.g (T.nbr v).card) * 1000000 ≤
    (∑ x ∈ T.nbr v, cval T C.D la y v x) * 1000000

section main
variable {T : Atlas} {C : CD} {la : Label → ℕ}

/-- the numbers of the certificate for a triangulation -/
def hc (C : CD) (T : Atlas) (la : Label → ℕ) (m : Finset Label → ℝ) : HC :=
  ⟨C.p, C.m, fun v => wt C.D.d (16 * la v), fun x y z => C.x (dc T x) (dc T (opp T x y z)), m, fun _ _ => C.H, fun _ _ => vS C.b, fun _ _ => vL C.b⟩

theorem mk_checked {Y : Config} (ok : OK C) {m : Finset Label → ℝ} {L : Label → Label → Bool} (hL : ∀ x y, L x y = decide (con% < chord Y x y))
    {a b c : Label} {q0 q1 q2 : ℕ} (w0 : wt C.D.d q0 = wt C.D.d (16 * la a)) (w1 : wt C.D.d q1 = wt C.D.d (16 * la b))
    (w2 : wt C.D.d q2 = wt C.D.d (16 * la c)) (v0 : vx C.D.X q0 = C.x (dc T a) (dc T (opp T a b c)))
    (v1 : vx C.D.X q1 = C.x (dc T b) (dc T (opp T b a c))) (v2 : vx C.D.X q2 = C.x (dc T c) (dc T (opp T c a b)))
    (val : m {a, b, c} = C.c + (gs C.D.M q0 q1 q2 (L b c) (L a c) (L a b) : ℕ) / 2 ^ 20)
    (k : (L b c = false ∧ L a c = false ∧ L a b = false ∧ faS C.D q0 q1 q2 ∈ C.F.map (fS C.D)) ∨
      (L b c = true ∧ L a b = false ∧ faL C.D q0 q1 q2 ∈ C.F.flatMap (fL C.D))) : (hc C T la m).Checked Y a b c := by
  have fs : (hc C T la m).Fits (faS C.D q0 q1 q2) a b c := ⟨w0, w1, w2, v0, v1, v2⟩
  have fl : (hc C T la m).Fits (faL C.D q0 q1 q2) a b c := ⟨w0, w1, w2, v0, v1, v2⟩
  have T1 {x y} (h : L x y = true) : con% < chord Y x y := by rw [hL] at h; exact of_decide_eq_true h
  have F1 {x y} (h : L x y = false) : chord Y x y ≤ con% := by rw [hL] at h; exact not_lt.mp (of_decide_eq_false h)
  have B (l0 l1 l2 : Bool) (h : (L b c, L a c, L a b) = (l0, l1, l2)) : m {a, b, c} ≤ bd (C.D.K - gs C.D.M q0 q1 q2 l0 l1 l2 * 2 ^ 30) := by
    simp only [Prod.mk.injEq] at h
    rw [bd_val ok.K (gs_lt ..), val, h.1, h.2.1, h.2.2]; exact le_rfl
  rcases k with ⟨h0, h1, h2, h⟩ | ⟨h0, h2, h⟩
  · exact .S _ (ok.goodS _ h) fs (by rw [faS_k]; exact B _ _ _ (by rw [h0, h1, h2])) (F1 h0) (F1 h1) (F1 h2)
  · cases h1 : L a c
    · exact .M _ (ok.goodL _ h) fl (by rw [faL_k]; exact B _ _ _ (by rw [h0, h1, h2])) (T1 h0) (F1 h1) (F1 h2)
    · exact .D _ (ok.goodL _ h) fl (by rw [faL_k']; exact B _ _ _ (by rw [h0, h1, h2])) (T1 h0) (T1 h1) (F1 h2)

theorem qc_fit (C : CD) {x y z : Label} (e : T.turn y z = x) :
    wt C.D.d (qc T la x y z) = wt C.D.d (16 * la x) ∧ vx C.D.X (qc T la x y z) = C.x (dc T x) (dc T (opp T x y z)) ∧
      vx C.D.X (qc T la x y z) = C.x (dc T x) (dc T (opp T x z y)) := by
  have a := dc_lt T x; have b := dc_lt T (T.turn z y)
  have o : opp T x y z = T.turn z y := by unfold opp; rw [if_pos e]
  have v : vx C.D.X (qc T la x y z) = C.x (dc T x) (dc T (opp T x y z)) := by
    rw [vx_lab, o, CD.x]; congr 1; unfold qc; omega
  refine ⟨?_, v, by rw [opp_symm]; exact v⟩
  rw [wt_lab]; congr 2; unfold qc; omega

/-- One face of the hull. -/
theorem face_ok {Y : Config} (ok : OK C) (r : T.Regular) (pure : T.Pure) (S : Loc C T la)
    {m : Finset Label → ℝ} {L : Label → Label → Bool} (hL : ∀ x y, L x y = decide (con% < chord Y x y)) (Ls : ∀ x y, L x y = L y x)
    {x y z : Label} (q : T.Tri x y z) (nl : ¬ (L y z = true ∧ L z x = true ∧ L x y = true))
    (hm : m {x, y, z} = (cval T C.D la L y x / 2 ^ 20 + C.c / 3) + (cval T C.D la L z y / 2 ^ 20 + C.c / 3) + (cval T C.D la L x z / 2 ^ 20 + C.c / 3)) :
    ∃ a b c, ({x, y, z} : Finset Label) = {a, b, c} ∧
      (hc C T la m).Checked Y a b c := by
  have small x := dc_lt T x
  have e1 := q.a.next; have e2 := q.b.next; have e3 := q.c.next
  let P : Fin 3 → Label := ![x, y, z]
  let cq : Fin 3 → ℕ := ![qc T la x y z, qc T la y z x, qc T la z x y]
  let l : Fin 3 → Bool := ![L y z, L z x, L x y]
  have inQ (x y z) : qc T la x y z ∈ C.Q := S.q x _ (dc_lt T _)
  have a1 := adr_win (la := la) e1
  have a2 := adr_win (la := la) e2
  have a3 := adr_win (la := la) e3
  have hu : use C.D.A (cq 0) (cq 1) (cq 2) = true := use_iff.mpr ⟨by
      show bit _ (adr (qc T la x y z) (qc T la z x y) (qc T la y z x)) = true
      rw [a3]; exact S.bit _ _ (r.rev q.c.edge), by
      show bit _ (adr (qc T la y z x) (qc T la x y z) (qc T la z x y)) = true
      rw [a1]; exact S.bit _ _ (r.rev q.a.edge), by
      show bit _ (adr (qc T la z x y) (qc T la y z x) (qc T la x y z)) = true
      rw [a2]; exact S.bit _ _ (r.rev q.b.edge)⟩
  obtain ⟨a, b, c, e, g, k⟩ := face_case ok.symm ok.n ok.full ok.Q cq l 0 1 2 (inQ ..) (inQ ..) (inQ ..) hu nl
  have val : gs C.D.M (cq 0) (cq 1) (cq 2) (l 0) (l 1) (l 2) = cval T C.D la L x z + (cval T C.D la L y x + cval T C.D la L z y) := by
    show cv _ (adr (qc T la x y z) (qc T la z x y) (qc T la y z x)) (L z x) (L x y) + (cv _ (adr (qc T la y z x) (qc T la x y z) (qc T la z x y)) (L x y) (L y z)
      + cv _ (adr (qc T la z x y) (qc T la y z x) (qc T la x y z)) (L y z) (L z x)) = _
    rw [a1, a2, a3]; unfold cval
    rw [e1, e2, e3, Ls z x, Ls x y, Ls y z]
  have mv : m {x, y, z} = C.c + (gs C.D.M (cq 0) (cq 1) (cq 2) (l 0) (l 1) (l 2) : ℕ) / 2 ^ 20 := by rw [hm, val]; push_cast; ring
  rw [← g] at mv
  have fx := qc_fit (la := la) C (x := x) (y := y) (z := z) e2
  have fy := qc_fit (la := la) C (x := y) (y := z) (z := x) e3
  have fz := qc_fit (la := la) C (x := z) (y := x) (z := y) e1
  have e' : ({a, b, c} : Finset (Fin 3)) = {0, 1, 2} := by
    apply Finset.coe_injective; push_cast; exact e
  rcases three_perm a b c e' with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ⟨x, y, z, rfl, mk_checked ok hL fx.1 fy.1 fz.1 fx.2.1 fy.2.2 fz.2.1 (by rw [mv, Ls x z]; rfl) (by rw [Ls x z]; exact k)⟩
  · have p : ({x, y, z} : Finset Label) = {x, z, y} := set_xzy x y z
    exact ⟨x, z, y, p, mk_checked ok hL fx.1 fz.1 fy.1 fx.2.2 fz.2.1 fy.2.2 (by rw [← p, mv, Ls z y, Ls x z]; rfl) (by rw [Ls z y, Ls x z]; exact k)⟩
  · have p : ({x, y, z} : Finset Label) = {y, x, z} := set_yxz x y z
    exact ⟨y, x, z, p, mk_checked ok hL fy.1 fx.1 fz.1 fy.2.2 fx.2.1 fz.2.2 (by rw [← p, mv, Ls x z, Ls y x]; rfl) (by rw [Ls x z, Ls y x]; exact k)⟩
  · have p : ({x, y, z} : Finset Label) = {y, z, x} := set_yzx x y z
    exact ⟨y, z, x, p, mk_checked ok hL fy.1 fz.1 fx.1 fy.2.1 fz.2.2 fx.2.1 (by rw [← p, mv, Ls y x]; rfl) (by rw [Ls y x]; exact k)⟩
  · have p : ({x, y, z} : Finset Label) = {z, x, y} := set_zxy x y z
    exact ⟨z, x, y, p, mk_checked ok hL fz.1 fx.1 fy.1 fz.2.1 fx.2.2 fy.2.1 (by rw [← p, mv, Ls z y]; rfl) (by rw [Ls z y]; exact k)⟩
  · have p : ({x, y, z} : Finset Label) = {z, y, x} := set_zyx x y z
    have mv' : m {z, y, x} = C.c + (gs C.D.M (qc T la z x y) (qc T la y z x) (qc T la x y z) (L y x) (L z x) (L z y) : ℕ) / 2 ^ 20 := by
      rw [← p, Ls y x, Ls z y]; exact mv
    have k' : (L y x = false ∧ L z x = false ∧ L z y = false ∧ faS C.D (qc T la z x y) (qc T la y z x) (qc T la x y z) ∈ C.F.map (fS C.D)) ∨
        (L y x = true ∧ L z y = false ∧ faL C.D (qc T la z x y) (qc T la y z x) (qc T la x y z) ∈ C.F.flatMap (fL C.D)) := by
      rw [Ls y x, Ls z y]; exact k
    exact ⟨z, y, x, p, mk_checked ok hL fz.1 fy.1 fx.1 fz.2.2 fy.2.1 fx.2.2 mv' k'⟩

theorem edge_ok (ok : OK C) (pure : T.Pure) {y z x x' : Label} (ne : x ≠ x')
    (h : ({y, z, x} : Finset Label) ∈ T.surface) (h' : ({y, z, x'} : Finset Label) ∈ T.surface)
    (yz : y ≠ z) (yx : y ≠ x) (zx : z ≠ x) (yx' : y ≠ x') (zx' : z ≠ x') :
    ∀ i < 61, lane (C.x (dc T x) (dc T (opp T x y z))) i + lane (C.x (dc T x') (dc T (opp T x' y z))) i ≤ 2 * lane C.b i := by
  have a := third pure h yz yx zx
  have b := third pure h' yz yx' zx'
  have o : opp T x y z = x' ∧ opp T x' y z = x := by unfold opp; grind
  rw [o.1, o.2]
  exact Face.edge_sound ok.vb (ok.vx _ (dc_lt T _) _ (dc_lt T _)) (ok.vx _ (dc_lt T _) _ (dc_lt T _)) (ok.edge _ (dc_lt T _) _ (dc_lt T _))

/-- **The inequality of a class certificate.** -/
theorem class_bound (h07 : S07) (h11 : S11) (h15 : S15) (h16 : S16) (h19 : S19) (h23 : S23) (h24a : S24a) (h24c : S24c) {Y : Config} (hY : minimizes Y)
    (A : Faceted Y) (ok : OK C) (S : Loc C A.atlas la) :
    ∑ v, (C.g (A.atlas.nbr v).card : ℝ) < 2 ^ 20 * (2 * U - Face.e0 C.H - 38 * C.c) - 114 * C.z := by
  have cap := h19 Y hY
  have fac := h15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have cnt := (A.sphere_counts hY.1 hh cap fac deg).2
  have eq := tiles_eq A hY.1 hh cap fac
  let L : Label → Label → Bool := fun x y => decide (con% < chord Y x y)
  have Ls : ∀ x y, L x y = L y x := fun x y => by show decide _ = decide _; rw [show chord Y x y = chord Y y x from norm_sub_rev _ _]
  obtain ⟨m, hm, sm⟩ := Atlas.regroup r pure fun v x => (cval A.atlas C.D la L v x : ℝ) / 2 ^ 20 + C.c / 3
  have key := Face.hull_one h07 h11 h15 h19 h23 h24a h24c hY A (p := C.p) (m := C.m) (d := fun v => wt C.D.d (16 * la v))
    (X := fun x y z => C.x (dc A.atlas x) (dc A.atlas (opp A.atlas x y z))) (f := m) (H := C.H) (b := C.b) ok.len ok.side ok.out ok.lam
    (fun x y z => by rw [opp_symm]) (fun y z x x' ne t t' => by
      obtain ⟨a1, a2, a3⟩ := distinct (A.tile_card t)
      obtain ⟨-, b2, b3⟩ := distinct (A.tile_card t')
      rw [eq] at t t'
      have := edge_ok ok pure ne t t' a1 a2 a3 b2 b3
      exact ⟨fun _ a ha => this _ (by omega), fun _ a ha => this _ (by omega)⟩) (fun t ht => by
      have ht' := ht
      rw [eq] at ht'
      obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp ht'
      obtain ⟨z, q⟩ := pure x y e
      have ts : A.atlas.tile ⟨(x, y), e⟩ = {x, y, z} := by show ({x, y, A.atlas.turn x y} : Finset Label) = _; rw [q.a.next]
      rw [ts] at ht ⊢
      have nl := not_all_long h16 h19 hY A ht (r.ne q.a.edge) (r.ne q.b.edge) (r.ne q.c.edge)
      refine face_ok ok r pure S (fun _ _ => rfl) Ls q (fun h => nl ⟨of_decide_eq_true h.1, of_decide_eq_true h.2.1, of_decide_eq_true h.2.2⟩) ?_
      have := hm x y e
      rwa [q.a.next] at this)
  rw [eq, sm] at key
  have e2 : 2 * energy Y < 2 * U := by have := (h07 Y hY).1; linarith
  have all := sum_le_sum fun v (_ : v ∈ univ) => star_real (u := 0) (s := 0) (by rw [zero_mul, add_zero]) (S.sum L v)
  have cR : (∑ v, ((A.atlas.nbr v).card : ℝ)) = 114 := by exact_mod_cast cnt
  have t := total (u := 0) (s := fun _ => 0) (g := fun v => C.g (A.atlas.nbr v).card) cR key e2 (by simpa using all)
  simpa using t

end main
end T21.C8
#print axioms T21.C8.class_bound
