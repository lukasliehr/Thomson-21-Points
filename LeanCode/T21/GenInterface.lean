import T21.GenClass

/-! # Interface of the hull search

One class is the set of triangulations with given numbers `N = [n4, n5, n6, n7]` of vertices of degree 4, 5, 6, 7.

* `Input T s C N` is what a class needs: the triangulation `T` of the hull, integer slacks `s` of its vertices with sum at most
  the budget `C.B`, and `C.sl h ds ≤ s v` for the word `ds` of every star, read from any neighbour in both directions. The value
  `C.sl h ds` is an entry of the packed table of the class (65535 for a forbidden word).
* `Search J C N`: the search of the class is complete up to finished states to which the test `J` applies. The test gets data and
  the number of the finished state; `Shape T w φ` (file `T21/GenShape.lean`) says how the number describes `T`.
* `Hulls HH nH C N`: `T` or its mirror image is one of `nH` hulls.

The files `T21/GenC<class>.lean` prove `Search` for one class each. -/

noncomputable section
namespace T21.Gen
open Hull27 Hull27.Atlas

structure Input (T : Atlas) (s : Label → ℕ) (C : Cls) (N : List ℕ) : Prop where
  sphere : T.Sphere
  pure : T.Pure
  conn : Linked (relation T) (support (relation T))
  reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7
  num : ∀ k, 4 ≤ k → k ≤ 7 → (Finset.univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0
  sum : ∑ v, s v ≤ C.B
  fw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u) ≤ s v
  bw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u).reverse ≤ s v

def Search (J : List ℕ → ℕ → Bool) (C : Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : Label → ℕ), Input T s C N → Never J T → Never J (flip T) → False

def Hulls (HH nH : ℕ) (C : Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : Label → ℕ), Input T s C N → ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (flip T) (hullAt HH k)

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {N : List ℕ} {J : List ℕ → ℕ → Bool} {HH nH : ℕ}

theorem Input.cap (I : Input T s C N) : Cap T := fun v => (I.reg v).2
theorem Input.ctx (I : Input T s C N) : Ctx T s C := ⟨I.sphere, I.pure, I.conn, fun v => by rw [I.cap.deg]; exact I.reg v, I.sum⟩
theorem Input.both (I : Input T s C N) : Both T s C.sl := ⟨I.fw, I.bw⟩
theorem Input.cnt (I : Input T s C N) : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = cn N k := fun k h4 h7 => by
  rw [cn, ← I.num k h4 h7]; unfold Gen.num
  refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
  rw [I.cap.deg]

/-- The mirror image satisfies the same hypotheses, so a test needs a proof only for one `T`. -/
theorem Input.flip (I : Input T s C N) : Input (flip T) s C N :=
  have X := I.ctx.flip
  have B := Both.flip I.ctx I.both
  ⟨X.ht, X.pure, X.conn, I.reg, I.num, X.sum, B.fw, B.bw⟩

theorem Search.hulls (h : Search (hullJ HH nH) C N) (good : goodHulls HH nH 0 = true) : Hulls HH nH C N :=
  fun T s I => list_ok good I.ctx (h T s I)

/-- Two tests, for example a second table and a list of hulls -/
theorem Search.or {J1 J2 : List ℕ → ℕ → Bool} (h : Search (orJ J1 J2) C N) : ∀ (T : Atlas) (s : Label → ℕ), Input T s C N →
    Never J1 T → Never J1 (Gen.flip T) → Never J2 T → Never J2 (Gen.flip T) → False :=
  fun T s I a1 a2 b1 b2 => h T s I (a1.or b1) (a2.or b2)

end T21.Gen
