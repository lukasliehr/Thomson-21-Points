import T21.ClassCorner
import T21.FaceOne

/-! # The inequality of a class certificate -/
noncomputable section
namespace T21.Cls
open Finset T21.Hull27 CaseGeometry
open T21.Face.K (Fa Pr lane)
open T21.Face (Side Outer GoodS GoodL HC VecP edgeOK bd e0 vS vL leg2)
open scoped Classical

/-! ### Faces of the hull and of its orientation -/
section tiles
variable {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (Y i))
  (facial : faces A.mask ⊆ A.tiles)
include hy hh cap facial

theorem tiles_eq : A.tiles = A.atlas.surface := by
  ext t
  constructor
  · intro ht
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp (A.tile_card ht)
    have tri := A.tile_triangle xy xz yz ht
    rcases A.face_or_reverse hy hh cap facial tri with f | f
    · have q := A.face_turn hy hh cap facial f
      refine mem_image.mpr ⟨⟨(x, y), q.a.edge⟩, mem_univ _, ?_⟩
      simp only [Atlas.tile, q.a.next]
    · have q := A.face_turn hy hh cap facial f
      refine mem_image.mpr ⟨⟨(z, y), q.a.edge⟩, mem_univ _, ?_⟩
      simp only [Atlas.tile, q.a.next]; ext a; simp only [mem_insert, mem_singleton]; tauto
  · intro ht
    obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp ht
    obtain ⟨z, q⟩ := A.pure_atlas hy hh cap facial x y e
    have ne {a b} (z : A.atlas.edge a b) := ((A.edge ..).mp z).1
    show {x, y, A.atlas.turn x y} ∈ A.tiles
    rw [q.a.next]
    exact facial (triangle_in_faces A.mask_sym ⟨ne q.a.edge, ne q.b.edge, ne q.c.edge, q.a.edge, q.b.edge, q.c.edge⟩)
end tiles

/-! ### Certificates -/
/-- The data of a certificate: `p, m, H, b` as in `Face.hull_one`, `D` the tables of the corners, `Lb, B, V` the labels, the bounds of the
stars and the slacks for every degree, `u` the unit of the slacks, `z` the shift of the corner values, `g` a gain for every vertex of a degree
(used for regions of classes). -/
structure CD where
  (p : Pr) (m : ℕ) (H : List ℕ) (b : ℕ) (D : CT) (Lb B V : ℕ → ℕ) (u z n : ℕ) (Q F : List ℕ) (g : ℕ → ℕ := fun _ => 0)

/-- the vector of the side functions of a corner of degree `c + 4` with the vertex of degree `o + 4` behind the opposite side -/
def CD.x (C : CD) (c o : ℕ) : ℕ := vx C.D.X (c + 4 * o)

/-- What the kernel checks about a certificate, for vertices with the degrees `d + 4`, `d ∈ O`. -/
structure CD.OK (C : CD) (O : List ℕ) : Prop where
  small : ∀ d ∈ O, d < 4
  len : C.H.length ≤ 35
  side : Side (N := 70) C.p C.H (vS C.b) (vL C.b)
  out : Outer leg2 C.p C.H
  lam : C.m ≤ C.p.lam
  vb : VecP C.b
  vx : ∀ c ∈ O, ∀ o ∈ O, VecP (C.x c o)
  edge : ∀ c ∈ O, ∀ o ∈ O, edgeOK C.b (C.x c o) (C.x o c) = true
  symm : symm C.D.M C.D.A (256 * C.n) = true
  n : C.n ≤ 256
  Q : ∀ q ∈ C.Q, q < 16 * C.n
  full : Full C.D C.Q C.F
  goodS : ∀ g ∈ C.F.map (fS C.D), GoodS C.p C.m g
  goodL : ∀ g ∈ C.F.flatMap (fL C.D), GoodL C.p C.m g
  K : 3 * 2 ^ 54 ≤ C.D.K
  lab : ∀ d ∈ O, ∀ a < 256, tb (C.B (d + 4)) 32 4294967295 a < 7 * 2 ^ 24 → (∀ o ∈ O, d + 4 * o + 16 * a ∈ C.Q) ∧
    2 * (C.m + wt C.D.d (16 * a)) * 3141593 + ((d + 4) * C.z + C.g (d + 4)) * 1000000 ≤ tb (C.B (d + 4)) 32 4294967295 a * 1000000

/-- slack of the star of `v` -/
def CD.s (C : CD) (T : Atlas) (v : Label) : ℕ := (T.nbr v).sup fun u => tb (C.V (T.nbr v).card) 16 65535 (num (wd T v u) (T.nbr v).card)

/-- the constant of a face -/
def CD.c (C : CD) : ℝ := (2 ^ 63 - C.D.K) / 2 ^ 50 - 384

/-- the vertex behind the side `y z`, seen from `x` -/
def opp (T : Atlas) (x y z : Label) : Label := if T.turn y z = x then T.turn z y else if T.turn z y = x then T.turn y z else x
theorem opp_symm (T : Atlas) (x y z : Label) : opp T x y z = opp T x z y := by unfold opp; split_ifs <;> simp_all

theorem ent_lt (r k : ℕ) : ent r k < 2 ^ 24 := by
  show _ &&& 16777215 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem gs_lt (M q0 q1 q2 : ℕ) (l0 l1 l2 : Bool) : gs M q0 q1 q2 l0 l1 l2 < 3 * 2 ^ 24 := by
  rw [gs_num]; have := ent_lt; have a := ent_lt (ch M (adr q0 q2 q1)) (ps l1 l2); have b := ent_lt (ch M (adr q1 q0 q2)) (ps l2 l0)
  have c := ent_lt (ch M (adr q2 q1 q0)) (ps l0 l1); omega
theorem bd_val {K g : ℕ} (h : 3 * 2 ^ 54 ≤ K) (hg : g < 3 * 2 ^ 24) : bd (K - g * 2 ^ 30) = (2 ^ 63 - (K : ℝ)) / 2 ^ 50 - 384 + g / 2 ^ 20 := by
  have : g * 2 ^ 30 ≤ K := (Nat.mul_le_mul_right (2 ^ 30) hg.le).trans ((by norm_num : 3 * 2 ^ 24 * 2 ^ 30 = 3 * 2 ^ 54).trans_le h)
  rw [bd, Nat.cast_sub this]; push_cast; ring

theorem wt_lab (d q : ℕ) : wt d q = wt d (16 * (q / 16)) := by
  have (x : ℕ) : wt d x = Nat.land (Nat.shiftRight d (Nat.mul 32 (x >>> 4))) 4294967295 := rfl
  rw [this, this]; congr 3; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
theorem vx_lab (X q : ℕ) : vx X q = vx X (q % 16) := by
  have e (x : ℕ) : Nat.land x 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  have k : Nat.land q 15 = Nat.land (q % 16) 15 := by rw [e, e, Nat.mod_mod]
  exact congrArg (fun k => Nat.mod (Nat.shiftRight X (Nat.mul 3904 k)) (Nat.pow 2 3904)) k

theorem lb_lt (T : Atlas) (Lb : ℕ → ℕ) (v : Label) : lb T Lb v < 256 := by
  unfold lb; split_ifs
  · show _ &&& 255 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  · norm_num

section main
variable {T : Atlas} {C : CD} {O : List ℕ}

theorem CD.s_le (C : CD) {T : Atlas} {v u : Label} (e : T.edge v u) :
    tb (C.V (T.nbr v).card) 16 65535 (num (wd T v u) (T.nbr v).card) ≤ C.s T v :=
  le_sup (f := fun u => tb (C.V (T.nbr v).card) 16 65535 (num (wd T v u) (T.nbr v).card)) (Atlas.mem_nbr.mpr e)

/-- the bound of a star with its slack -/
theorem star_s (r : T.Regular) (pure : T.Pure) (small : ∀ x, dc T x < 4) (S : Stars T C.D C.Lb C.B C.V C.u) (y : Label → Label → Bool) (v : Label) :
    tb (C.B (T.nbr v).card) 32 4294967295 (lb T C.Lb v) + C.u * C.s T v ≤ ∑ x ∈ T.nbr v, cval T C.D C.Lb y v x := by
  have ne : (T.nbr v).Nonempty := card_pos.mp (by have := r.degree v; omega)
  obtain ⟨u, hu, e⟩ := exists_mem_eq_sup _ ne fun u => tb (C.V (T.nbr v).card) 16 65535 (num (wd T v u) (T.nbr v).card)
  rw [CD.s, e]; exact star_le r pure small S y (Atlas.mem_nbr.mp hu)

theorem deg_eq (r : T.Regular) (v : Label) : (T.nbr v).card = dc T v + 4 := by have := r.degree v; unfold dc; omega

/-- the number of the label of `v` is among those allowed for its degree -/
theorem lab_ok (ok : C.OK O) (r : T.Regular) (pure : T.Pure) (mem : ∀ v, dc T v ∈ O) (S : Stars T C.D C.Lb C.B C.V C.u) (v : Label) :
    (∀ o ∈ O, dc T v + 4 * o + 16 * lb T C.Lb v ∈ C.Q) ∧
    2 * (C.m + wt C.D.d (16 * lb T C.Lb v)) * 3141593 + ((T.nbr v).card * C.z + C.g (T.nbr v).card) * 1000000 ≤ tb (C.B (T.nbr v).card) 32 4294967295 (lb T C.Lb v) * 1000000 := by
  have small x := ok.small _ (mem x)
  have a := star_s r pure small S (fun _ _ => false) v
  have b : ∑ x ∈ T.nbr v, cval T C.D C.Lb (fun _ _ => false) v x ≤ ∑ _x ∈ T.nbr v, (2 ^ 24 - 1) :=
    sum_le_sum fun x _ => Nat.le_sub_one_of_lt (ent_lt _ _)
  rw [sum_const, smul_eq_mul] at b
  have h := deg_eq r v
  have := small v
  have c : tb (C.B (T.nbr v).card) 32 4294967295 (lb T C.Lb v) < 7 * 2 ^ 24 := by
    have : (T.nbr v).card * (2 ^ 24 - 1) ≤ 7 * (2 ^ 24 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [h] at c ⊢
  exact ok.lab _ (mem v) _ (lb_lt ..) c

theorem three_perm : ∀ a b c : Fin 3, ({a, b, c} : Finset (Fin 3)) = {0, 1, 2} →
    (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) ∨ (a, b, c) = (2, 1, 0) := by decide

/-- the numbers of the certificate for a triangulation -/
def CD.hc (C : CD) (T : Atlas) (m : Finset Label → ℝ) : HC :=
  ⟨C.p, C.m, fun v => wt C.D.d (16 * lb T C.Lb v), fun x y z => C.x (dc T x) (dc T (opp T x y z)), m, fun _ _ => C.H, fun _ _ => vS C.b, fun _ _ => vL C.b⟩

theorem mk_checked {Y : Config} (ok : C.OK O) {m : Finset Label → ℝ} {L : Label → Label → Bool} (hL : ∀ x y, L x y = decide (con% < chord Y x y))
    {a b c : Label} {q0 q1 q2 : ℕ} (w0 : wt C.D.d q0 = wt C.D.d (16 * lb T C.Lb a)) (w1 : wt C.D.d q1 = wt C.D.d (16 * lb T C.Lb b))
    (w2 : wt C.D.d q2 = wt C.D.d (16 * lb T C.Lb c)) (v0 : vx C.D.X q0 = C.x (dc T a) (dc T (opp T a b c)))
    (v1 : vx C.D.X q1 = C.x (dc T b) (dc T (opp T b a c))) (v2 : vx C.D.X q2 = C.x (dc T c) (dc T (opp T c a b)))
    (val : m {a, b, c} = C.c + (gs C.D.M q0 q1 q2 (L b c) (L a c) (L a b) : ℕ) / 2 ^ 20)
    (k : (L b c = false ∧ L a c = false ∧ L a b = false ∧ faS C.D q0 q1 q2 ∈ C.F.map (fS C.D)) ∨
      (L b c = true ∧ L a b = false ∧ faL C.D q0 q1 q2 ∈ C.F.flatMap (fL C.D))) : (C.hc T m).Checked Y a b c := by
  have fs : (C.hc T m).Fits (faS C.D q0 q1 q2) a b c := ⟨w0, w1, w2, v0, v1, v2⟩
  have fl : (C.hc T m).Fits (faL C.D q0 q1 q2) a b c := ⟨w0, w1, w2, v0, v1, v2⟩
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

theorem qc_fit (C : CD) (small : ∀ x, dc T x < 4) {x y z : Label} (e : T.turn y z = x) :
    wt C.D.d (qc T C.Lb x y z) = wt C.D.d (16 * lb T C.Lb x) ∧ vx C.D.X (qc T C.Lb x y z) = C.x (dc T x) (dc T (opp T x y z)) ∧
      vx C.D.X (qc T C.Lb x y z) = C.x (dc T x) (dc T (opp T x z y)) := by
  have a := small x; have b := small (T.turn z y)
  have o : opp T x y z = T.turn z y := by unfold opp; rw [if_pos e]
  have v : vx C.D.X (qc T C.Lb x y z) = C.x (dc T x) (dc T (opp T x y z)) := by
    rw [vx_lab, o, CD.x]; congr 1; unfold qc; omega
  refine ⟨?_, v, by rw [opp_symm]; exact v⟩
  rw [wt_lab]; congr 2; unfold qc; omega

theorem set_xzy (x y z : Label) : ({x, y, z} : Finset Label) = {x, z, y} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem set_yxz (x y z : Label) : ({x, y, z} : Finset Label) = {y, x, z} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem set_yzx (x y z : Label) : ({x, y, z} : Finset Label) = {y, z, x} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem set_zxy (x y z : Label) : ({x, y, z} : Finset Label) = {z, x, y} := by ext; simp only [mem_insert, mem_singleton]; tauto
theorem set_zyx (x y z : Label) : ({x, y, z} : Finset Label) = {z, y, x} := by ext; simp only [mem_insert, mem_singleton]; tauto

/-- One face of the hull. -/
theorem face_ok {Y : Config} (ok : C.OK O) (r : T.Regular) (pure : T.Pure) (mem : ∀ v, dc T v ∈ O) (S : Stars T C.D C.Lb C.B C.V C.u)
    {m : Finset Label → ℝ} {L : Label → Label → Bool} (hL : ∀ x y, L x y = decide (con% < chord Y x y)) (Ls : ∀ x y, L x y = L y x)
    {x y z : Label} (q : T.Tri x y z) (nl : ¬ (L y z = true ∧ L z x = true ∧ L x y = true))
    (hm : m {x, y, z} = (cval T C.D C.Lb L y x / 2 ^ 20 + C.c / 3) + (cval T C.D C.Lb L z y / 2 ^ 20 + C.c / 3) + (cval T C.D C.Lb L x z / 2 ^ 20 + C.c / 3)) :
    ∃ a b c, ({x, y, z} : Finset Label) = {a, b, c} ∧
      (C.hc T m).Checked Y a b c := by
  have small x := ok.small _ (mem x)
  have e1 := q.a.next; have e2 := q.b.next; have e3 := q.c.next
  let P : Fin 3 → Label := ![x, y, z]
  let cq : Fin 3 → ℕ := ![qc T C.Lb x y z, qc T C.Lb y z x, qc T C.Lb z x y]
  let l : Fin 3 → Bool := ![L y z, L z x, L x y]
  have inQ (x y z) : qc T C.Lb x y z ∈ C.Q := (lab_ok ok r pure mem S x).1 _ (mem _)
  have a1 := adr_win (Lb := C.Lb) small e1
  have a2 := adr_win (Lb := C.Lb) small e2
  have a3 := adr_win (Lb := C.Lb) small e3
  have hu : use C.D.A (cq 0) (cq 1) (cq 2) = true := use_iff.mpr ⟨by
      show bit _ (adr (qc T C.Lb x y z) (qc T C.Lb z x y) (qc T C.Lb y z x)) = true
      rw [a3]; exact win_used r pure small S (r.rev q.c.edge), by
      show bit _ (adr (qc T C.Lb y z x) (qc T C.Lb x y z) (qc T C.Lb z x y)) = true
      rw [a1]; exact win_used r pure small S (r.rev q.a.edge), by
      show bit _ (adr (qc T C.Lb z x y) (qc T C.Lb y z x) (qc T C.Lb x y z)) = true
      rw [a2]; exact win_used r pure small S (r.rev q.b.edge)⟩
  obtain ⟨a, b, c, e, g, k⟩ := face_case ok.symm ok.n ok.full ok.Q cq l 0 1 2 (inQ ..) (inQ ..) (inQ ..) hu nl
  have val : gs C.D.M (cq 0) (cq 1) (cq 2) (l 0) (l 1) (l 2) = cval T C.D C.Lb L x z + (cval T C.D C.Lb L y x + cval T C.D C.Lb L z y) := by
    show cv _ (adr (qc T C.Lb x y z) (qc T C.Lb z x y) (qc T C.Lb y z x)) (L z x) (L x y) + (cv _ (adr (qc T C.Lb y z x) (qc T C.Lb x y z) (qc T C.Lb z x y)) (L x y) (L y z)
      + cv _ (adr (qc T C.Lb z x y) (qc T C.Lb y z x) (qc T C.Lb x y z)) (L y z) (L z x)) = _
    rw [a1, a2, a3]; unfold cval
    rw [e1, e2, e3, Ls z x, Ls x y, Ls y z]
  have mv : m {x, y, z} = C.c + (gs C.D.M (cq 0) (cq 1) (cq 2) (l 0) (l 1) (l 2) : ℕ) / 2 ^ 20 := by rw [hm, val]; push_cast; ring
  rw [← g] at mv
  have fx := qc_fit C small (x := x) (y := y) (z := z) e2
  have fy := qc_fit C small (x := y) (y := z) (z := x) e3
  have fz := qc_fit C small (x := z) (y := x) (z := y) e1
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
    have mv' : m {z, y, x} = C.c + (gs C.D.M (qc T C.Lb z x y) (qc T C.Lb y z x) (qc T C.Lb x y z) (L y x) (L z x) (L z y) : ℕ) / 2 ^ 20 := by
      rw [← p, Ls y x, Ls z y]; exact mv
    have k' : (L y x = false ∧ L z x = false ∧ L z y = false ∧ faS C.D (qc T C.Lb z x y) (qc T C.Lb y z x) (qc T C.Lb x y z) ∈ C.F.map (fS C.D)) ∨
        (L y x = true ∧ L z y = false ∧ faL C.D (qc T C.Lb z x y) (qc T C.Lb y z x) (qc T C.Lb x y z) ∈ C.F.flatMap (fL C.D)) := by
      rw [Ls y x, Ls z y]; exact k
    exact ⟨z, y, x, p, mk_checked ok hL fz.1 fy.1 fx.1 fz.2.2 fy.2.1 fx.2.2 mv' k'⟩

theorem distinct {a b c : Label} (h : ({a, b, c} : Finset Label).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h
  · rw [insert_idem]; exact fun h => absurd (card_le_two (a := a) (b := c)) (by omega)
  · rw [insert_comm, pair_eq_singleton]; exact fun h => absurd (card_le_two (a := b) (b := a)) (by omega)
  · rw [pair_eq_singleton]; exact fun h => absurd (card_le_two (a := a) (b := b)) (by omega)

theorem total {N : Label → Finset Label} {W : Label → Label → ℕ} {d s g : Label → ℕ} {c e m z u E U' : ℝ} (cR : (∑ v, ((N v).card : ℝ)) = 114)
    (key : e + ∑ v, ∑ x ∈ N v, ((W v x : ℝ) / 2 ^ 20 + c / 3) - 2 * Real.pi * ∑ v, (m / 2 ^ 20 + (d v : ℝ) / 2 ^ 20) ≤ 2 * E) (e2 : 2 * E < 2 * U')
    (all : ∑ v, (2 * Real.pi * (m / 2 ^ 20 + (d v : ℝ) / 2 ^ 20) + (((N v).card : ℝ) * z + (u * s v + g v)) / 2 ^ 20) ≤ ∑ v, ((∑ x ∈ N v, W v x : ℕ) : ℝ) / 2 ^ 20) :
    u * ∑ v, (s v : ℝ) + ∑ v, (g v : ℝ) < 2 ^ 20 * (2 * U' - e - 38 * c) - 114 * z := by
  have a1 : ∑ v, ∑ x ∈ N v, ((W v x : ℝ) / 2 ^ 20 + c / 3) = (∑ v, ((∑ x ∈ N v, W v x : ℕ) : ℝ) / 2 ^ 20) + 38 * c := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, cR, Nat.cast_sum, sum_div]; ring
  have a2 : ∑ v, (2 * Real.pi * (m / 2 ^ 20 + (d v : ℝ) / 2 ^ 20) + (((N v).card : ℝ) * z + (u * s v + g v)) / 2 ^ 20) =
      2 * Real.pi * ∑ v, (m / 2 ^ 20 + (d v : ℝ) / 2 ^ 20) + (114 * z + (u * ∑ v, (s v : ℝ) + ∑ v, (g v : ℝ))) / 2 ^ 20 := by
    have q : ∑ v, (((N v).card : ℝ) * z + (u * s v + g v)) = 114 * z + (u * ∑ v, (s v : ℝ) + ∑ v, (g v : ℝ)) := by
      rw [sum_add_distrib, ← sum_mul, cR, sum_add_distrib, ← mul_sum]
    rw [← q, sum_add_distrib, ← mul_sum, ← sum_div]
  rw [a1] at key; rw [a2] at all
  have : (114 * z + (u * ∑ v, (s v : ℝ) + ∑ v, (g v : ℝ))) / 2 ^ 20 < 2 * U' - e - 38 * c := by linarith
  rw [div_lt_iff₀ (by positivity)] at this
  linarith

theorem star_real {S B s u h z g m d : ℕ} (a : B + u * s ≤ S) (b : 2 * (m + d) * 3141593 + (h * z + g) * 1000000 ≤ B * 1000000) :
    2 * Real.pi * ((m : ℝ) / 2 ^ 20 + (d : ℝ) / 2 ^ 20) + ((h : ℝ) * z + (u * s + g)) / 2 ^ 20 ≤ (S : ℝ) / 2 ^ 20 := by
  have a' : (B : ℝ) + u * s ≤ S := by exact_mod_cast a
  have b' : 2 * ((m : ℝ) + d) * 3141593 + (h * z + g) * 1000000 ≤ B * 1000000 := by exact_mod_cast b
  have q : Real.pi * ((m : ℝ) + d) ≤ 3.141593 * ((m : ℝ) + d) := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (by positivity)
  rw [← add_div, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem third (pure : T.Pure) {x y z : Label} (h : ({y, z, x} : Finset Label) ∈ T.surface) (yz : y ≠ z) (yx : y ≠ x) (zx : z ≠ x) :
    T.turn y z = x ∨ T.turn z y = x := by
  obtain ⟨⟨⟨a, b⟩, e⟩, -, h⟩ := mem_image.mp h
  obtain ⟨c, q⟩ := pure a b e
  have e1 := q.a.next; have e2 := q.b.next; have e3 := q.c.next
  have h : ({a, b, T.turn a b} : Finset Label) = {y, z, x} := h
  rw [e1] at h
  have m (l : Label) : l ∈ ({y, z, x} : Finset Label) → l = a ∨ l = b ∨ l = c := by rw [← h]; simp only [mem_insert, mem_singleton]; exact id
  have my := m y (by simp); have mz := m z (by simp); have mx := m x (by simp)
  clear m pure q
  rcases my with rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl <;> rcases mx with rfl | rfl | rfl <;>
    first | exact absurd rfl yz | exact absurd rfl yx | exact absurd rfl zx | exact .inl e1 | exact .inl e2 | exact .inl e3 | exact .inr e1 | exact .inr e2 | exact .inr e3

theorem edge_ok (ok : C.OK O) (pure : T.Pure) (mem : ∀ v, dc T v ∈ O) {y z x x' : Label} (ne : x ≠ x')
    (h : ({y, z, x} : Finset Label) ∈ T.surface) (h' : ({y, z, x'} : Finset Label) ∈ T.surface)
    (yz : y ≠ z) (yx : y ≠ x) (zx : z ≠ x) (yx' : y ≠ x') (zx' : z ≠ x') :
    ∀ i < 61, lane (C.x (dc T x) (dc T (opp T x y z))) i + lane (C.x (dc T x') (dc T (opp T x' y z))) i ≤ 2 * lane C.b i := by
  have a := third pure h yz yx zx
  have b := third pure h' yz yx' zx'
  have o : opp T x y z = x' ∧ opp T x' y z = x := by unfold opp; grind
  rw [o.1, o.2]
  exact Face.edge_sound ok.vb (ok.vx _ (mem _) _ (mem _)) (ok.vx _ (mem _) _ (mem _)) (ok.edge _ (mem _) _ (mem _))

theorem not_all_long (h16 : S16) (h19 : S19) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {x y z : Label} (ht : ({x, y, z} : Finset Label) ∈ A.tiles)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : ¬ (con% < chord Y y z ∧ con% < chord Y z x ∧ con% < chord Y x y) := by
  obtain ⟨n, s, hn, -, on, sup⟩ := A.tile_plane (h19 Y hY) ht
  have := h16 Y hY n s hn sup x y z xy yz zx (on x (by simp)) (on y (by simp)) (on z (by simp))
  rintro ⟨a, b, c⟩
  rcases this with h | h | h
  · exact absurd h (not_lt.mpr c.le)
  · exact absurd h (not_lt.mpr a.le)
  · exact absurd h (not_lt.mpr b.le)

/-- **The inequality of a class certificate.** -/
theorem class_bound (h07 : S07) (h11 : S11) (h15 : S15) (h16 : S16) (h19 : S19) (h23 : S23) (h24a : S24a) (h24c : S24c) {Y : Config} (hY : minimizes Y)
    (A : Faceted Y) (ok : C.OK O) (mem : ∀ v, dc A.atlas v ∈ O) (S : Stars A.atlas C.D C.Lb C.B C.V C.u) :
    (C.u : ℝ) * ∑ v, (C.s A.atlas v : ℝ) + ∑ v, (C.g (A.atlas.nbr v).card : ℝ) < 2 ^ 20 * (2 * U - Face.e0 C.H - 38 * C.c) - 114 * C.z := by
  have cap := h19 Y hY
  have fac := h15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have cnt := (A.sphere_counts hY.1 hh cap fac deg).2
  have eq := tiles_eq A hY.1 hh cap fac
  have small x := ok.small _ (mem x)
  let L : Label → Label → Bool := fun x y => decide (con% < chord Y x y)
  have Ls : ∀ x y, L x y = L y x := fun x y => by show decide _ = decide _; rw [show chord Y x y = chord Y y x from norm_sub_rev _ _]
  obtain ⟨m, hm, sm⟩ := Atlas.regroup r pure fun v x => (cval A.atlas C.D C.Lb L v x : ℝ) / 2 ^ 20 + C.c / 3
  have key := Face.hull_one h07 h11 h15 h19 h23 h24a h24c hY A (p := C.p) (m := C.m) (d := fun v => wt C.D.d (16 * lb A.atlas C.Lb v))
    (X := fun x y z => C.x (dc A.atlas x) (dc A.atlas (opp A.atlas x y z))) (f := m) (H := C.H) (b := C.b) ok.len ok.side ok.out ok.lam
    (fun x y z => by rw [opp_symm]) (fun y z x x' ne t t' => by
      obtain ⟨a1, a2, a3⟩ := distinct (A.tile_card t)
      obtain ⟨-, b2, b3⟩ := distinct (A.tile_card t')
      rw [eq] at t t'
      have := edge_ok ok pure mem ne t t' a1 a2 a3 b2 b3
      exact ⟨fun _ a ha => this _ (by omega), fun _ a ha => this _ (by omega)⟩) (fun t ht => by
      have ht' := ht
      rw [eq] at ht'
      obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp ht'
      obtain ⟨z, q⟩ := pure x y e
      have ts : A.atlas.tile ⟨(x, y), e⟩ = {x, y, z} := by show ({x, y, A.atlas.turn x y} : Finset Label) = _; rw [q.a.next]
      rw [ts] at ht ⊢
      have nl := not_all_long h16 h19 hY A ht (r.ne q.a.edge) (r.ne q.b.edge) (r.ne q.c.edge)
      refine face_ok ok r pure mem S (fun _ _ => rfl) Ls q (fun h => nl ⟨of_decide_eq_true h.1, of_decide_eq_true h.2.1, of_decide_eq_true h.2.2⟩) ?_
      have := hm x y e
      rwa [q.a.next] at this)
  rw [eq, sm] at key
  have e2 : 2 * energy Y < 2 * U := by have := (h07 Y hY).1; linarith
  have all := sum_le_sum fun v (_ : v ∈ univ) => star_real (star_s r pure small S L v) (lab_ok ok r pure mem S v).2
  have cR : (∑ v, ((A.atlas.nbr v).card : ℝ)) = 114 := by exact_mod_cast cnt
  exact total (g := fun v => C.g (A.atlas.nbr v).card) cR key e2 all

/-- A closed class: no slack is left. -/
theorem class_closed (h07 : S07) (h11 : S11) (h15 : S15) (h16 : S16) (h19 : S19) (h23 : S23) (h24a : S24a) (h24c : S24c) {Y : Config} (hY : minimizes Y)
    (A : Faceted Y) (ok : C.OK O) (mem : ∀ v, dc A.atlas v ∈ O) (S : Stars A.atlas C.D C.Lb C.B C.V C.u)
    (neg : 2 ^ 20 * (2 * U - Face.e0 C.H - 38 * C.c) - 114 * C.z ≤ ∑ v, (C.g (A.atlas.nbr v).card : ℝ)) : False := by
  have := class_bound h07 h11 h15 h16 h19 h23 h24a h24c hY A ok mem S
  have pos : (0 : ℝ) ≤ (C.u : ℝ) * ∑ v, (C.s A.atlas v : ℝ) := by positivity
  linarith
end main

end T21.Cls
