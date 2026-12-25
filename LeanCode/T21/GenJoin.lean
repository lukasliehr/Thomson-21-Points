import T21.GenClose
import T21.GenRow

/-! # From the inequality of a class certificate to the input of the search -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry T21.Cls
open scoped Classical

/-! ### Two ways to number a word -/
/-- all words with `n` further letters: `P` is the number with 4 letters, first letter lowest, `Q` the one with 5 letters, first letter highest -/
def cmp (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun P _ Q => f P Q) fun _ ih P s Q =>
    and (ih P (Nat.mul 4 s) (Nat.add (Nat.mul 5 Q) 1)) (and (ih (Nat.add P s) (Nat.mul 4 s) (Nat.add (Nat.mul 5 Q) 2))
      (and (ih (Nat.add P (Nat.mul 2 s)) (Nat.mul 4 s) (Nat.add (Nat.mul 5 Q) 3)) (ih (Nat.add P (Nat.mul 3 s)) (Nat.mul 4 s) (Nat.add (Nat.mul 5 Q) 4))))
def num5 (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 5 * num5 c n + (c n + 1)
theorem num5_succ' (c : ℕ → ℕ) : ∀ n, num5 c (n + 1) = (c 0 + 1) * 5 ^ n + num5 (fun i => c (i + 1)) n
  | 0 => by simp [num5]
  | n + 1 => by rw [num5, num5_succ' c n, num5, pow_succ]; ring
theorem cmp_sound {f : ℕ → ℕ → Bool} : ∀ (n P s Q : ℕ), cmp f n P s Q = true → ∀ c : ℕ → ℕ, (∀ i < n, c i < 4) →
    f (P + s * Cls.num c n) (Q * 5 ^ n + num5 c n) = true
  | 0, P, s, Q, h, c, _ => by
    have h : f P Q = true := h
    simpa [Cls.num, num5] using h
  | n + 1, P, s, Q, h, c, hc => by
    obtain ⟨h0, h⟩ := and_iff.mp (h : and (cmp f n P (4 * s) (5 * Q + 1)) (and (cmp f n (P + s) (4 * s) (5 * Q + 2))
      (and (cmp f n (P + 2 * s) (4 * s) (5 * Q + 3)) (cmp f n (P + 3 * s) (4 * s) (5 * Q + 4)))) = true)
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h
    have k : cmp f n (P + c 0 * s) (4 * s) (5 * Q + (c 0 + 1)) = true := by
      have := hc 0 (by omega)
      obtain e | e | e | e : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 ∨ c 0 = 3 := by omega
      all_goals rw [e]; simpa using by assumption
    have := cmp_sound n _ _ _ k (fun i => c (i + 1)) fun i hi => hc _ (by omega)
    rw [num_succ', num5_succ', pow_succ]
    convert this using 2 <;> ring

theorem rev_num : ∀ (n R : ℕ) (c : ℕ → ℕ), (∀ i < n, c i < 4) → Cls.rev n (Cls.num c n) R = R * 4 ^ n + Cls.num (fun i => c (n - 1 - i)) n
  | 0, R, c, _ => by simp [Cls.num]; rfl
  | n + 1, R, c, hc => by
    have h0 := hc 0 (by omega)
    have a : Cls.num c (n + 1) >>> 2 = Cls.num (fun i => c (i + 1)) n := by
      rw [num_succ', Nat.shiftRight_eq_div_pow]; omega
    have b : Cls.num c (n + 1) &&& 3 = c 0 := by
      rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, num_succ']; omega
    show Cls.rev n (Cls.num c (n + 1) >>> 2) (4 * R + (Cls.num c (n + 1) &&& 3)) = _
    rw [a, b, rev_num n _ _ fun i hi => hc _ (by omega), Cls.num_succ, pow_succ, Nat.add_sub_cancel, Nat.sub_self]
    rw [num_congr (c := fun i => c (n - 1 - i + 1)) (c' := fun i => c (n - i)) fun i hi => by rw [show n - 1 - i + 1 = n - i by omega]]
    ring

/-- the number of a word in the table of the search -/
theorem wnum_eq (c : ℕ → ℕ) : ∀ n, wnum ((List.range n).map fun i => c i + 4) = num5 c n
  | 0 => rfl
  | n + 1 => by
    have := wnum_eq c n
    rw [wnum] at this ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, this, num5]
    show c n + 4 - 3 + 5 * num5 c n = _; omega

/-- The table `t` of the search is nowhere larger than the tables `V` of the certificate. -/
def slOK (t : Tr) (V : ℕ → ℕ) (h : ℕ) : Bool := cmp (fun P Q => Nat.ble (tabVal t 3 h Q) (tb (V h) 16 65535 P)) h 0 1 0

section one
variable {T : Atlas} {t : Tr} {V : ℕ → ℕ}
theorem sl_le {h : ℕ} (ok : slOK t V h = true) {c : ℕ → ℕ} (hc : ∀ i < h, c i < 4) :
    tabVal t 3 h (wnum ((List.range h).map fun i => c i + 4)) ≤ tb (V h) 16 65535 (Cls.num c h) := by
  have := Nat.le_of_ble_eq_true (cmp_sound h 0 1 0 ok c hc)
  rwa [zero_add, one_mul, zero_mul, zero_add, ← wnum_eq] at this

theorem word_eq (r : T.Regular) (v u : Label) : T.word v u = (List.range (T.nbr v).card).map fun i => wd T v u i + 4 :=
  List.map_congr_left fun i _ => deg_eq r _

/-- the slack of the certificate bounds the table of the search at every star, read in both directions -/
theorem both_of {C : CD} {O : List ℕ} {B : ℕ} (r : T.Regular) (small : ∀ v, dc T v < 4) (mem : ∀ v, dc T v ∈ O) (S : Stars T C.D C.Lb C.B C.V C.u)
    (ok : ∀ d ∈ O, slOK t C.V (d + 4) = true) : Both T (C.s T) (Cls.sl ⟨B, t⟩) := by
  have ok v : slOK t C.V (T.nbr v).card = true := by rw [deg_eq r v]; exact ok _ (mem v)
  refine ⟨fun v u e => ?_, fun v u e => ?_⟩
  · refine le_trans ?_ (C.s_le e)
    rw [word_eq r]
    exact sl_le (ok v) fun i _ => small _
  · refine le_trans ?_ (C.s_le e)
    rw [(S v u e).rev, rev_num _ 0 (wd T v u) fun i _ => small _, zero_mul, zero_add, word_eq r, ← List.map_reverse]
    have : (List.range (T.nbr v).card).reverse.map (fun i => wd T v u i + 4) =
        (List.range (T.nbr v).card).map fun i => wd T v u ((T.nbr v).card - 1 - i) + 4 := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [this]
    exact sl_le (c := fun i => wd T v u ((T.nbr v).card - 1 - i)) (ok v) fun i _ => small _
end one

/-! ### One class -/
/-- What the kernel facts of a certificate `C` say about the class with `a` vertices of degree 4 and `b` of degree 7: the table `t` is valid with the budget `B`. -/
structure Slack (C : CD) (O : List ℕ) (n K : ℕ → ℕ) (a b B : ℕ) (t : Tr) : Prop where
  ok : C.OK O
  W : WordsOK n O C.D C.Lb C.B C.V C.u K
  hO : ∀ d < 4, d ∈ O ∨ n d = 0
  n0 : a = n 0
  n1 : n 1 + 2 * a = 12 + b
  n2 : n 2 + 2 * b = 9 + a
  n3 : b = n 3
  u : 0 < C.u
  sl : ∀ d ∈ O, slOK t C.V (d + 4) = true
  bud : C.R ≤ (C.u * (B + 1) + gain C.g a b) * (2 ^ 30 * 1000000)

theorem gain_sum {T : Atlas} (r : T.Regular) (small : ∀ v, dc T v < 4) (g : ℕ → ℕ) (e1 : Cls.cn T 1 + 2 * Cls.cn T 0 = 12 + Cls.cn T 3)
    (e2 : Cls.cn T 2 + 2 * Cls.cn T 3 = 9 + Cls.cn T 0) : ∑ v, (g (T.nbr v).card : ℝ) = ((gain g (Cls.cn T 0) (Cls.cn T 3) : ℤ) : ℝ) := by
  have s : ∑ v, (g (T.nbr v).card : ℤ) = gain g (Cls.cn T 0) (Cls.cn T 3) := by
    have := cn_sum T small fun d => g (d + 4)
    rw [sum_congr rfl fun v _ => by rw [deg_eq r v]]
    rw [this, gain]
    have e1 : (Cls.cn T 1 : ℤ) = 12 + Cls.cn T 3 - 2 * Cls.cn T 0 := by omega
    have e2 : (Cls.cn T 2 : ℤ) = 9 + Cls.cn T 0 - 2 * Cls.cn T 3 := by omega
    rw [e1, e2]; ring
  rw [← s]; push_cast; rfl

variable {C : CD} {O : List ℕ} {n K : ℕ → ℕ} {a b B : ℕ} {t : Tr}

theorem Slack.both (S : Slack C O n K a b B t) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7)
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) :
    Both A.atlas (C.s A.atlas) (Cls.sl ⟨B, t⟩) ∧ ∑ v, C.s A.atlas v ≤ B := by
  obtain ⟨r, pure, -, small, e1, e2⟩ := facts h07 hY A h7
  have caps : Caps A.atlas n := ⟨small, fun d hd => by
    have := S.n0; have := S.n1; have := S.n2; have := S.n3
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega⟩
  have mem := caps.mem S.hO
  have st := S.W.stars r caps mem
  refine ⟨both_of r small mem st S.sl, ?_⟩
  have k := class_bound h07.s07 h07.s11 h07.s15 h07.s16 h07.s19 h07.s23 h07.s24a h07.s24c hY A S.ok mem st
  rw [gain_sum r small _ e1 e2, ha, hb] at k
  have l : (C.R : ℝ) ≤ (C.u * (B + 1) + ((gain C.g a b : ℤ) : ℝ)) * (2 ^ 30 * 1000000) := by exact_mod_cast S.bud
  replace l := C.R_ge.trans l
  have u : (0 : ℝ) < C.u := by exact_mod_cast S.u
  have m : (C.u : ℝ) * ∑ v, (C.s A.atlas v : ℝ) < C.u * (B + 1) := by nlinarith
  have := lt_of_mul_lt_mul_left m u.le
  have : (∑ v, C.s A.atlas v) < B + 1 := by exact_mod_cast this
  omega

/-- **Input of the search** -/
theorem Slack.input (S : Slack C O n K a b B t) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7)
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) : Input A.atlas (C.s A.atlas) ⟨B, t⟩ [a, n 1, n 2, b] := by
  obtain ⟨r, pure, sph, small, e1, e2⟩ := facts h07 hY A h7
  obtain ⟨B', le⟩ := S.both h07 hY A h7 ha hb
  refine ⟨sph, pure, ?_, fun v => ⟨r.degree v, h7 v⟩, fun k h4 hk => ?_, le, B'.fw, B'.bw⟩
  · rw [show relation A.atlas = adjacent A.mask from funext fun i => funext (A.atlas_edges i)]
    exact A.connected_graph hY.1 (by norm_num) (h07.s19 Y hY)
  · have e : (univ.filter fun v => (A.atlas.nbr v).card = k) = univ.filter fun v => dc A.atlas v = k - 4 :=
      filter_congr fun v _ => by have := deg_eq r v; omega
    have := S.n1; have := S.n2
    rw [show (univ.filter fun v => (A.atlas.nbr v).card = k).card = Cls.cn A.atlas (k - 4) by rw [e, Cls.cn]]
    have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.sub_self, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] <;> omega

theorem Slack.valid (S : Slack C O n K a b B t) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7)
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) : Valid A.atlas ⟨B, t⟩ := ⟨_, S.both h07 hY A h7 ha hb⟩

/-! ### Without a table -/
/-- the table of a class in which nothing is pruned: every word has the slack 0, the budget is 0 -/
def free : Gen.Cls := ⟨0, .row 0⟩
theorem free_get : ∀ k, (Tr.row 0).get k = 0 := fun _ => rfl
theorem free_val (st h i : ℕ) : tabVal free.t st h i = 0 := by
  show 0 / _ % _ = 0; rw [Nat.zero_div]
theorem free_tab : TabOk free.t := fun _ _ _ _ _ _ _ => by rw [free_val]; exact Nat.zero_le _

/-- **Input of the search without a table**: only the numbers of the degrees are used. -/
theorem free_input (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7) {a b n5 n6 : ℕ}
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 9 + a) :
    Input A.atlas (fun _ => 0) free [a, n5, n6, b] := by
  obtain ⟨r, pure, sph, small, e1, e2⟩ := facts h07 hY A h7
  have z : ∀ v u, Cls.sl free v u ≤ 0 := fun v u => (free_val _ _ _).le
  refine ⟨sph, pure, ?_, fun v => ⟨r.degree v, h7 v⟩, fun k h4 hk => ?_, by simp, fun v u _ => z _ _, fun v u _ => z _ _⟩
  · rw [show relation A.atlas = adjacent A.mask from funext fun i => funext (A.atlas_edges i)]
    exact A.connected_graph hY.1 (by norm_num) (h07.s19 Y hY)
  · have e : (univ.filter fun v => (A.atlas.nbr v).card = k) = univ.filter fun v => dc A.atlas v = k - 4 :=
      filter_congr fun v _ => by have := deg_eq r v; omega
    rw [show (univ.filter fun v => (A.atlas.nbr v).card = k).card = Cls.cn A.atlas (k - 4) by rw [e, Cls.cn]]
    have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.sub_self, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] <;> omega

/-! ### Rows -/
/-- The hull is one of the rows of the list `FL` if all degrees are at most 7 and `P n4 n7` holds. -/
def Done (FL : List ℕ) (P : ℕ → ℕ → Prop) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) →
  P (Cls.cn A.atlas 0) (Cls.cn A.atlas 3) → ∃ r ∈ FL, IsRow A r
theorem done_of {FL : List ℕ} {P : ℕ → ℕ → Prop} (h : Shut P) : Done FL P := fun Y hY A h7 p => absurd p (h Y hY A h7)

/-- the hulls from number `k` on are rows of the list `FL`; the data give for every hull its row and the labels -/
def rowsChk (FL : List ℕ) (HH : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (r, l) :: L => and (FL.any (Nat.beq r)) (and (rowChk (hullAt HH k) r l) (rowsChk FL HH (k + 1) L))
theorem rowsChk_get {FL : List ℕ} {HH : ℕ} : ∀ {L : List (ℕ × List ℕ)} {k : ℕ}, rowsChk FL HH k L = true → ∀ i < L.length,
    ∃ r ∈ FL, ∃ l, rowChk (hullAt HH (k + i)) r l = true
  | [], _, _, i, hi => absurd hi (by simp)
  | (r, l) :: L, k, h, i, hi => by
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h
    match i with
    | 0 =>
      obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h1
      obtain rfl := Nat.eq_of_beq_eq_true e
      exact ⟨r, hx, l, h2⟩
    | i + 1 =>
      have := rowsChk_get h3 i (by simpa using hi)
      rwa [show k + 1 + i = k + (i + 1) by ring] at this

/-- **A searched class**: the search, the certificate of its table, those of the further tables, and the hulls that are left. -/
theorem search_done (h07 : Known) {FL : List ℕ} {HH nH n5 n6 : ℕ} {D : List Gen.Cls} {L : List (ℕ × List ℕ)} (left : Left HH nH D ⟨B, t⟩ [a, n5, n6, b])
    (S : Slack C O n K a b B t) (e1 : n5 = n 1) (e2 : n6 = n 2)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E)
    (rows : rowsChk FL HH 0 L = true) (len : nH ≤ L.length) : Done FL fun x y => x = a ∧ y = b := by
  rintro Y hY A h7 ⟨ha, hb⟩
  subst e1 e2
  obtain ⟨k, hk, fit⟩ := left _ _ (S.input h07 hY A h7 ha hb) fun E hE => val E hE Y hY A h7 ha hb
  obtain ⟨r, hr, l, c⟩ := rowsChk_get rows k (by omega)
  rw [zero_add] at c
  obtain ⟨reg, pure, -⟩ := facts h07 hY A h7
  exact ⟨r, hr, isRow_of reg pure fit c⟩
end T21.Gen
#print axioms T21.Gen.search_done
#print axioms T21.Gen.free_input
