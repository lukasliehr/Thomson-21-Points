import T21.TwoCells
import T21.TwoThree
import T21.TwoShift

/-! Soundness of `nodeOK`: the free-point inequality at one node. -/
noncomputable section
namespace T21.Two
open Finset Zonal

/-! ### Polynomials in `y` with packed coefficients in `q` -/

def YV (X : ℤ) (q y : ℝ) : List PK → ℝ → Prop
  | [], v => v = 0
  | a :: l, v => ∃ f w, Rel X a f ∧ YV X q y l w ∧ v = f q + y * w

section
variable {X : ℤ} {q y : ℝ}

theorem YV.congr {l : List PK} {v w : ℝ} (h : YV X q y l v) (e : v = w) : YV X q y l w := e ▸ h

theorem YV.add {p l : List PK} {v w : ℝ} (h : YV X q y p v) (g : YV X q y l w) : YV X q y (yadd X p l) (v + w) := by
  induction p generalizing l v w with
  | nil => simp only [YV] at h; subst h; simpa [yadd] using g
  | cons a p ih =>
    cases l with
    | nil => simp only [YV] at g; subst g; simpa [yadd] using h
    | cons b l =>
      obtain ⟨f, v', h1, h2, rfl⟩ := h
      obtain ⟨f', w', g1, g2, rfl⟩ := g
      exact ⟨_, _, h1.add g1, ih h2 g2, by ring⟩

theorem YV.scal {c : PK} {F : ℝ → ℝ} (hc : Rel X c F) {p : List PK} {v : ℝ} (h : YV X q y p v) :
    YV X q y (yscal X c p) (F q * v) := by
  induction p generalizing v with
  | nil => simp only [YV] at h; subst h; simp [yscal, YV]
  | cons a p ih =>
    obtain ⟨f, v', h1, h2, rfl⟩ := h
    exact ⟨_, _, hc.mul h1, ih h2, by ring⟩

theorem YV.smul (c : ℤ) {p : List PK} {v : ℝ} (h : YV X q y p v) : YV X q y (ysmul X c p) (c * v) := by
  induction p generalizing v with
  | nil => simp only [YV] at h; subst h; simp [ysmul, YV]
  | cons a p ih =>
    obtain ⟨f, v', h1, h2, rfl⟩ := h
    exact ⟨_, _, h1.smul c, ih h2, by ring⟩

theorem YV.up {p : List PK} {v : ℝ} (h : YV X q y p v) : YV X q y ((pk X).of [] :: p) (y * v) :=
  ⟨_, _, Rel.of X [], h, by simp⟩

theorem YV.conv (e : List ℤ) {u : List PK} {U : ℝ} (h : YV X q y u U) : YV X q y (yconv X e u) (ev e y * U) := by
  induction e with
  | nil => simp [yconv, YV]
  | cons c e ih => exact ((h.smul c).add ih.up).congr (by rw [ev_cons]; ring)

end

theorem ev_dbl (p : Poly) (r : ℝ) : ev (dbl p) r = ev p (r^2) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [dbl]
    | cons b p => simp only [dbl, ev_cons, ih]; push_cast; ring

theorem upQ_sound {X H : ℤ} (hX : X = 2 * H) {r x : ℝ} (n b : ℕ) (l : List PK) {v : ℝ}
    (h : YV X (r^2) (r * x) l v) (ok : (upQ X H n b l).2 = true) : evQ (upQ X H n b l).1 r x = r^(3+b) * v := by
  induction l generalizing n b v with
  | nil => simp only [YV] at h; subst h; cases n <;> simp [upQ, evQ]
  | cons a l ih =>
    obtain ⟨f, w, h1, h2, rfl⟩ := h
    cases n with
    | zero =>
      simp only [upQ, Bool.and_eq_true] at ok
      have t := ih 0 (b+1) h2 ok.2.2
      have u := h1.unp hX ok.1 0 ok.2.1 (r^2)
      have e : (upQ X H 0 (b+1) l).1 = [] := by cases l <;> rfl
      rw [e] at t
      simp only [evQ, unp, ev_nil, upQ] at t u ⊢
      have : r^(3+b) * (r * w) = 0 := by rw [t]; ring
      linear_combination r^(3+b) * u + x * t
    | succ n =>
      simp only [upQ, Bool.and_eq_true] at ok
      have t := ih n (b+1) h2 ok.2.2
      have u := h1.unp hX ok.1 (n+1) ok.2.1 (r^2)
      simp only [upQ, evQ, ev_zeros, ev_dbl, t, u]
      ring

/-! ### The shifts -/

theorem ev_lin_sum (c : List ℤ) (ps : List Poly) (n : ℕ) (h : ps.length ≤ n) (x : ℝ) :
    ev (lin c ps) x = ∑ l ∈ range n, (c.getD l 0 : ℝ) * ev (ps.getD l []) x := by
  induction c generalizing ps n with
  | nil => simp [lin]
  | cons a c ih =>
    cases ps with
    | nil => simp [lin]
    | cons p ps =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [lin, ev_add, ev_smul, ih ps m (by simpa using h), sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

/-- The `k`-th derivatives of the Legendre polynomials up to degree `L`. -/
def DS (L k : ℕ) (ds : List Poly) : Prop :=
  ds.length ≤ L + 1 ∧ ∀ l < L + 1, ∀ x, ev (ds.getD l []) x = 2097152 * D l k x

theorem DS.zero {L : ℕ} (h : L < 22) : DS L 0 (leg.take (L + 1)) := by
  refine ⟨by simp, fun l hl x => ?_⟩
  have := isLeg_leg l (by omega) x
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, ← List.getD_eq_getElem?_getD, this]; rfl

theorem DS.succ {L k : ℕ} {ds : List Poly} (h : DS L k ds) : DS L (k+1) (ds.map der) := by
  refine ⟨by simpa using h.1, fun l hl x => ?_⟩
  have e : (ds.map der).getD l [] = der (ds.getD l []) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ds[l]? <;> rfl
  have a := ev_der (ds.getD l []) x
  rw [show ev (ds.getD l []) = fun x => 2097152 * D l k x from funext (h.2 l hl)] at a
  rw [e]
  exact a.unique ((D_deriv_all l k x).const_mul _)

def sumA (z X : ℝ) : List Poly → ℕ → ℝ
  | [], _ => 0
  | p :: ps, k => ev p z * Az k z X + sumA z X ps (k+1)

theorem mixP_sound {L : ℕ} (z X : ℝ) (G : List (List ℤ)) {ds : List Poly} {k : ℕ} (h : DS L k ds) :
    sumA z X (mixP G ds) k = 2097152 * ∑ j ∈ range G.length, ∑ l ∈ range (L+1),
      ((G.getD j []).getD l 0 : ℝ) * (D l (k+j) z * Az (k+j) z X) := by
  induction G generalizing ds k with
  | nil => simp [mixP, sumA]
  | cons g G ih =>
    rw [mixP, sumA, ih h.succ, List.length_cons, sum_range_succ', ev_lin_sum _ _ _ h.1]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, mul_add, sum_mul, mul_sum]
    rw [add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_) (sum_congr rfl fun l hl => ?_)
    · rw [show k + 1 + j = k + (j + 1) by ring]
    · rw [h.2 l (mem_range.mp hl)]; ring

/-- The shifts of a node. -/
def gN (D : Node) (l k : ℕ) : ℝ := ((D.G.getD k []).getD l 0 : ℝ) / 2^60

theorem Sg_eq {D : Node} (h : (D.G.getD 0 []).getD 0 0 = 0) (z X : ℝ) :
    2^60 * Sg D.L (gN D) z X = ∑ j ∈ range D.G.length, ∑ l ∈ range (D.L+1),
      ((D.G.getD j []).getD l 0 : ℝ) * (Zonal.D l j z * Az j z X) := by
  set M := max (D.L + 1) D.G.length
  have a : ∀ l ∈ Icc 1 D.L, ∑ k ∈ range (l+1), gN D l k * (Zonal.D l k z * Az k z X) =
      ∑ k ∈ range M, gN D l k * (Zonal.D l k z * Az k z X) := fun l hl => by
    refine sum_subset (range_subset_range.mpr (by have := mem_Icc.mp hl; omega)) fun k _ hk => ?_
    rw [D_hi (by simpa using hk)]; ring
  have b : ∀ f : ℕ → ℝ, ∑ l ∈ range (D.L+1), f l = (∑ l ∈ Icc 1 D.L, f l) + f 0 := fun f => by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (c := 1) (f := f)]; rfl
  rw [Sg, sum_congr rfl a, sum_comm, mul_sum]
  symm
  refine (sum_subset (range_subset_range.mpr (le_max_right _ _)) fun j _ hj => sum_eq_zero fun l _ => ?_).trans
    (sum_congr rfl fun j _ => ?_)
  · rw [List.getD_eq_getElem?_getD (l := D.G), List.getElem?_eq_none (by simpa using hj)]; simp
  · rw [b, mul_sum]
    have : ((D.G.getD j []).getD 0 0 : ℝ) * (Zonal.D 0 j z * Az j z X) = 0 := by
      cases j with
      | zero => rw [h]; simp
      | succ j => rw [D_hi (by omega)]; ring
    rw [this, add_zero]
    refine sum_congr rfl fun l _ => ?_
    rw [gN]; ring

section
variable {D : Node} {z X q y : ℝ}

theorem ysum_sound {Y : ℤ} (hz : (D.N : ℝ) * z = D.ζ - D.σ * y)
    (hX : 2 * (D.σ : ℝ) * D.N * X = 2 * (D.N^2 - D.h * D.ζ) - D.N^2 * q + 2 * D.h * D.σ * y) (N0 : (D.N : ℝ) ≠ 0)
    (ps : List Poly) (n k K M : ℕ) (hl : lensOK n ps = true) (hK : ps ≠ [] → ps.length + k = K + 1) (hM : n + k = M)
    {u v : List PK} (hu : YV Y q y u ((2 * D.σ * D.N)^k * Az k z X))
    (hv : YV Y q y v ((2 * D.σ * D.N)^(k+1) * Az (k+1) z X)) :
    YV Y q y (ysum Y D ps u v) ((2 * D.σ)^K * D.N^M * sumA z X ps k) := by
  induction ps generalizing n k u v with
  | nil => simp [ysum, YV, sumA]
  | cons p ps ih =>
    cases n with
    | zero => simp [lensOK] at hl
    | succ n =>
      simp only [lensOK, Bool.and_eq_true, Nat.beq_eq] at hl
      have K1 := hK (by simp)
      rw [List.length_cons] at K1
      refine ((YV.conv _ hu).add (ih n (k+1) hl.2 (fun _ => by omega) (by omega) hv ?_)).congr ?_
      · have r1 := Rel.of Y [4 * (D.N ^ 2 - D.h * D.ζ), -2 * D.N ^ 2]
        refine (((hv.scal r1).add (hv.smul _).up).add ((hu.smul _).add ((hu.smul _).add (hu.smul _).up).up)).congr ?_
        rw [show k + 1 + 1 = k + 2 by ring, Az]
        simp only [ev_cons, ev_nil]
        push_cast
        have e1 : (2 * (D.σ:ℝ) * D.N)^2 * (1 - z^2) = 4 * D.σ^2 * (D.N^2 - D.ζ^2) + 8 * D.σ^3 * D.ζ * y - 4 * D.σ^4 * y^2 := by
          have : (D.N : ℝ)^2 * z^2 = (D.ζ - D.σ * y)^2 := by rw [← hz]; ring
          linear_combination (-4 * (D.σ:ℝ)^2) * this
        linear_combination (-2 * (2 * (D.σ:ℝ) * D.N)^(k+1) * Az (k+1) z X) * hX + ((2 * (D.σ:ℝ) * D.N)^k * Az k z X) * e1
      · have h := hom_fst [D.ζ, -D.σ] [D.N] p y (y := z) (by simp; linarith)
        have K2 : K = ps.length + k := by omega
        rw [ev_smul, h, sumA, K2, ← hM, hl.1]
        simp only [ev_cons, ev_nil, mul_zero, add_zero]
        push_cast
        ring

theorem evQ_addHead (a b : Poly) (l : List Poly) (r x : ℝ) : evQ (addHead a b l) r x = ev a r + x * ev b r + evQ l r x := by
  match l with
  | [] => simp [addHead, evQ]
  | [p] => simp only [addHead, evQ, ev_add]; ring
  | p :: p' :: l => simp only [addHead, evQ, ev_add]; ring

theorem freeQ_sound {r x : ℝ} (hz : (D.N : ℝ) * z = D.ζ - D.σ * (r * x)) (hL : D.L < 22) (h0 : (D.G.getD 0 []).getD 0 0 = 0)
    (hX : 2 * (D.σ : ℝ) * D.N * X = 2 * (D.N^2 - D.h * D.ζ) - D.N^2 * r^2 + 2 * D.h * D.σ * (r * x)) (N0 : (D.N : ℝ) ≠ 0)
    (r0 : r ≠ 0) (ok : (freeQ D).2 = true) : ∃ K, evQ (freeQ D).1 r x = 2 * unitQ D K * D.N * 2^60 * r^3 *
      (ptTerm (D.lam / 2^60) (D.h / D.N) (1 - r^2/2) z r + Sg D.L (gN D) z X - D.m / 2^60 - D.q / 2^60 * r⁻¹^3) := by
  simp only [freeQ, Bool.and_eq_true, Nat.blt_eq] at ok ⊢
  obtain ⟨o1, o2, o3⟩ := ok
  refine ⟨(mixP D.G (leg.take (D.L + 1))).length - 1, ?_⟩
  set K := (mixP D.G (leg.take (D.L + 1))).length - 1 with hK
  have s := ysum_sound (Y := 2 * 2^D.v0) hz hX N0 _ (D.L+1) 0 K (D.L+1) o2 (fun _ => by omega) rfl
    (u := [(pk (2 * 2 ^ D.v0)).of [1]])
    (v := [(pk (2 * 2 ^ D.v0)).of [2 * (D.N ^ 2 - D.h * D.ζ), -D.N ^ 2], (pk (2 * 2 ^ D.v0)).of [2 * D.h * D.σ]])
    ⟨_, 0, Rel.of _ [1], rfl, by simp [Az]⟩
    ⟨_, _, Rel.of _ _, ⟨_, 0, Rel.of _ _, rfl, rfl⟩, by
      simp only [ev_cons, ev_nil, Az, pow_one, zero_add]; push_cast; linear_combination hX⟩
  have t := upQ_sound rfl (D.L+1) 0 _ s o1
  rw [evQ_addHead]
  rw [show ysum _ D _ _ _ = shiftQ D _ from rfl] at t
  rw [t, mixP_sound z X D.G (DS.zero hL)]
  have w := Sg_eq h0 z X
  simp only [zero_add, add_zero, pow_zero]
  rw [← w, unitQ, ptTerm]
  simp only [ev_cons, ev_nil]
  push_cast
  have : z = (D.ζ - D.σ * (r * x)) / D.N := by rw [← hz]; field_simp
  rw [this]
  field_simp
  ring

theorem ballQ_sound {r x : ℝ} (c1 : (D.h : ℝ)^2 + (D.σ:ℝ)^2 = (D.N:ℝ)^2) (hz : (D.N : ℝ) * z = D.ζ - D.σ * (r * x))
    (hX : 2 * (D.σ : ℝ) * D.N * X = 2 * (D.N^2 - D.h * D.ζ) - D.N^2 * r^2 + 2 * D.h * D.σ * (r * x)) :
    ev (scaleP D.E (ballQ D)).1 r + ev (scaleP D.E (ballQ D)).2.1 r * x + ev (scaleP D.E (ballQ D)).2.2 r * x^2 =
      D.E * (2 * D.σ * D.N)^2 * (1 - z^2 - X^2) := by
  simp only [scaleP, ballQ, ev_smul, ev_cons, ev_nil, Int.ofNat_eq_natCast, Int.cast_natCast]
  push_cast
  have a : ((D.N : ℝ) * z)^2 = (D.ζ - D.σ * (r * x))^2 := by rw [hz]
  have b : (2 * (D.σ : ℝ) * D.N * X)^2 = (2 * (D.N^2 - D.h * D.ζ) - D.N^2 * r^2 + 2 * D.h * D.σ * (r * x))^2 := by rw [hX]
  linear_combination (4 * D.σ^2 * D.E : ℝ) * a + (D.E : ℝ) * b + (4 * D.σ^2 * D.E * (r * x)^2 : ℝ) * c1

end

theorem geo_sound {D : Node} (h : geoOK D = true) : D.h^2 + D.σ^2 = D.N^2 ∧ 0 < D.σ ∧ 0 < D.N ∧ 0 ≤ D.h ∧ D.h ≤ D.ζ ∧
    0 < D.d ∧ 0 < D.e ∧ 0 < D.rc ∧ D.xc = 0 ∧ D.L < 22 ∧ 2 * D.d < lastN D.rc D.rl ∧
    (D.e : ℤ) * ((D.ζ - D.h) * D.d + D.N * D.rc) < lastN D.xc D.xl * (D.σ * D.rc) ∧ (D.G.getD 0 []).getD 0 0 = 0 := by
  simp only [geoOK, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨c1, s0, N0, h0, hz, d0, e0, rc0, xc0, L22, r2, x2, g0⟩ := h
  refine ⟨c1, s0, N0, h0, hz, d0, e0, rc0, xc0, L22, r2, x2, ?_⟩
  revert g0
  cases D.G with
  | nil => simp
  | cons g G => cases g with
    | nil => simp
    | cons a g => simp

theorem unitQ_pos {D : Node} (s0 : 0 < D.σ) (N0 : 0 < D.N) (K : ℕ) : (0 : ℝ) < unitQ D K := by
  have : 0 < unitQ D K := by unfold unitQ; positivity
  exact_mod_cast this

/-- What the tests of the node prove. -/
def NodeOK (D : Node) : Prop := geoOK D = true ∧ (freeQ D).2 = true ∧ ∀ r x : ℝ, (D.rc : ℝ) ≤ D.d * r → D.d * r < lastN D.rc D.rl →
  (D.xc : ℝ) ≤ D.e * x → D.e * x < lastN D.xc D.xl →
  0 ≤ ev (scaleP D.E (ballQ D)).1 r + ev (scaleP D.E (ballQ D)).2.1 r * x + ev (scaleP D.E (ballQ D)).2.2 r * x ^ 2 →
  0 ≤ evQ (freeQ D).1 r x

theorem part_sound {D : Node} {xc : ℕ} {xl : List ℕ} {mus : List (List (ℕ × ℕ × ℕ))} (h : partOK D xc xl mus = true) :
    geoOK D = true ∧ (freeQ D).2 = true ∧ ∀ r x : ℝ, (D.rc : ℝ) ≤ D.d * r → D.d * r < lastN D.rc D.rl →
      (xc : ℝ) ≤ D.e * x → D.e * x < lastN xc xl →
      0 ≤ ev (scaleP D.E (ballQ D)).1 r + ev (scaleP D.E (ballQ D)).2.1 r * x + ev (scaleP D.E (ballQ D)).2.2 r * x ^ 2 →
      0 ≤ evQ (freeQ D).1 r x := by
  have h' : (geoOK D && ((freeQ D).2 && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e xc xl mus (freeQ D).1
    (scaleP D.E (ballQ D)))) = true := h
  clear h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨g, ok, box⟩ := h'
  obtain ⟨-, -, -, -, -, d0, e0, -⟩ := geo_sound g
  exact ⟨g, ok, fun r x r0 r1 x0 x1 hg => boxes_sound box (by omega) d0 e0 r0 r1 x0 x1 hg⟩

theorem NodeOK.of {D : Node} (h : nodeOK D = true) : NodeOK D := part_sound h

theorem lastN_drop (a k : ℕ) (l : List ℕ) : lastN (lastN a (l.take k)) (l.drop k) = lastN a l := by
  induction l generalizing a k with
  | nil => simp [lastN]
  | cons b l ih => cases k with
    | zero => rfl
    | succ k => simpa [lastN] using ih b k

theorem NodeOK.of2 {D : Node} {k : ℕ} (h1 : nodeFst k D = true) (h2 : nodeSnd k D = true) : NodeOK D := by
  obtain ⟨g, ok, p1⟩ := part_sound h1
  obtain ⟨-, -, p2⟩ := part_sound h2
  refine ⟨g, ok, fun r x r0 r1 x0 x1 hg => ?_⟩
  rcases lt_or_ge ((D.e : ℝ) * x) (lastN D.xc (D.xl.take k)) with h | h
  · exact p1 r x r0 r1 x0 h hg
  · exact p2 r x r0 r1 h (by rwa [lastN_drop]) hg

set_option maxHeartbeats 1000000 in
theorem node_sound {D : Node} (h : NodeOK D) :
    FreeOk D.L (gN D) (D.lam / 2^60) (D.h / D.N) (D.σ / D.N) (D.m / 2^60) (D.q / 2^60) (D.ζ / D.N) (D.rc / D.d) := by
  obtain ⟨g, ok, box⟩ := h
  obtain ⟨c1, s0, N0, h0, hz0, d0, e0, rc0, xc0, L22, r2, x2, g0⟩ := geo_sound g
  intro z X r hzX hzZ hr hr2
  have N0' : (0 : ℝ) < D.N := by exact_mod_cast N0
  have s0' : (0 : ℝ) < D.σ := by exact_mod_cast s0
  have h0' : (0 : ℝ) ≤ D.h := by exact_mod_cast h0
  have d0' : (0 : ℝ) < D.d := by exact_mod_cast d0
  have e0' : (0 : ℝ) < D.e := by exact_mod_cast e0
  have rc0' : (0 : ℝ) < D.rc := by exact_mod_cast rc0
  have c1' : (D.h : ℝ)^2 + (D.σ:ℝ)^2 = (D.N:ℝ)^2 := by exact_mod_cast c1
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  set H := (D.h : ℝ) / D.N with hH
  set s := (D.σ : ℝ) / D.N with hs
  have c2 : H^2 + s^2 = 1 := by rw [hH, hs]; field_simp; exact c1'
  have sp : 0 < s := by positivity
  set x := ((D.ζ : ℝ) - D.N * z) / (D.σ * r) with hx
  have hz : (D.N : ℝ) * z = D.ζ - D.σ * (r * x) := by rw [hx]; field_simp; ring
  have hX : 2 * (D.σ : ℝ) * D.N * X = 2 * (D.N^2 - D.h * D.ζ) - D.N^2 * r^2 + 2 * D.h * D.σ * (r * x) := by
    have e1 : (D.σ : ℝ) * (r * x) = D.ζ - D.N * z := by linarith
    have e2 : (D.N : ℝ)^2 * r^2 = 2 * D.N^2 - 2 * (D.h * D.N * z + D.σ * D.N * X) := by
      rw [hr2, hH, hs]; field_simp
    linear_combination (-2 * (D.h : ℝ)) * e1 + e2
  have x0 : 0 ≤ x := div_nonneg (by have := (le_div_iff₀ N0').mp hzZ; linarith) (by positivity)
  -- the range of `r`
  have ru : r ≤ 2 := by
    have : (H*z + s*X)^2 ≤ 1 := by nlinarith [sq_nonneg (H*X - s*z)]
    have := (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp this)).1
    nlinarith
  have Hz : H - z ≤ r := by
    have : (H - z)^2 ≤ r^2 := by nlinarith [sq_nonneg (s - X)]
    exact le_of_sq_le_sq this rp.le |> fun h => h
  have xu : D.e * x < lastN D.xc D.xl := by
    have x2' : (D.e : ℝ) * ((D.ζ - D.h) * D.d + D.N * D.rc) < lastN D.xc D.xl * (D.σ * D.rc) := by exact_mod_cast x2
    have q1 : (D.N : ℝ) * z ≥ D.h - D.N * r := by
      have : D.N * (H - z) ≤ D.N * r := mul_le_mul_of_nonneg_left Hz N0'.le
      have : (D.N : ℝ) * H = D.h := by rw [hH]; field_simp
      linarith
    have q2 : (D.rc : ℝ) ≤ D.d * r := by rwa [div_le_iff₀' d0'] at hr
    have q3 : (0 : ℝ) ≤ D.ζ - D.h := by have : (D.h : ℝ) ≤ D.ζ := by exact_mod_cast hz0
                                        linarith
    have q4 : (D.σ : ℝ) * (r * x) ≤ (D.ζ - D.h) + D.N * r := by linarith
    have q5 : (D.σ : ℝ) * (r * x) * D.rc ≤ r * ((D.ζ - D.h) * D.d + D.N * D.rc) := by
      have := mul_le_mul_of_nonneg_right q4 rc0'.le
      have := mul_le_mul_of_nonneg_left q2 q3
      linarith
    have q6 := mul_le_mul_of_nonneg_left q5 e0'.le
    have q7 := mul_lt_mul_of_pos_left x2' rp
    have q8 : (r * (D.σ * D.rc)) * (D.e * x) < (r * (D.σ * D.rc)) * lastN D.xc D.xl := by linarith
    exact lt_of_mul_lt_mul_left q8 (by positivity)
  obtain ⟨K, F⟩ := freeQ_sound hz L22 g0 hX N0'.ne' rp.ne' ok
  have B := box r x (by rwa [div_le_iff₀' d0'] at hr) (by
      have : (2 * D.d : ℝ) < lastN D.rc D.rl := by exact_mod_cast r2
      nlinarith) (by rw [xc0]; simpa using by positivity) xu (by
      rw [ballQ_sound c1' hz hX]
      exact mul_nonneg (by positivity) (by linarith))
  rw [F] at B
  have U : 0 < 2 * (unitQ D K : ℝ) * D.N * 2^60 * r^3 := by
    have := unitQ_pos s0 N0 K
    positivity
  have := nonneg_of_mul_nonneg_right B U
  rw [show H * z + s * X = 1 - r^2/2 by linarith]
  linarith

end T21.Two
