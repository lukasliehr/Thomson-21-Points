module

public import T21.RefCertK
public import CAP.PSD.Kernel

/-! Kernel part of the lift certificate (`Init` only): the coefficients of the pair polynomials with one square per pair and one
square per point, the entries of the quadratic form and of the matrix of the traces, and the two definite matrices. -/

@[expose] public section
namespace T21.Ref.Lift
open CAP CAP.PSD T21.Ref.Cert

/-- The data of a certificate, in addition to `Dat` (coordinates, classes, chords, coefficients, soft vectors, penalty, margin). -/
structure Lft where
  /-- the square of a pair is `(fa p² - fb q)²`; classes, slots of 24 bits, factor `2 ^ 17` -/
  fa : Nat
  fb : Nat
  /-- the part of the fourth powers of a class, slots of 40 bits, factor `2 ^ 34` -/
  ta : Nat
  /-- the weights of the points, slots of 24 bits, factor `2 ^ 17` -/
  na : Nat
  /-- the weights of the radial terms and of the gauge, factor `2 ^ 34` -/
  mu : Int
  om : Int
  /-- the matrix of order 126: the inverse, the coupling and the quadratic form -/
  P : Params
  rows : Nat
  /-- the matrix of order 231: the bound minus the traces -/
  Q : Params
  gows : Nat
  /-- the bound of the traces -/
  ga : Nat

noncomputable def allN (f : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => and (f k) ih) n

/-- `F v` with the value of `v` as a numeral. -/
noncomputable def frcI {α : Type} (v : Int) (F : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => frcN n fun m => F (Int.ofNat m)) (fun n => frcN n fun m => F (Int.negSucc m)) v

/-- The coordinate `a` of a point. -/
def comp (x : V3 Int) (a : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) x.x (fun k _ => Nat.rec (motive := fun _ => Int) x.y (fun _ _ => x.z) k) a
/-- The entry of the identity matrix. -/
def dl (a c : Nat) : Int := cond (Nat.beq a c) (Int.ofNat 1) (Int.ofNat 0)
def le (a b : Int) : Bool := decide (a ≤ b)
/-- `|z| ≤ b`. -/
def nea (z b : Int) : Bool := and (le (Int.neg b) z) (le z b)

section
variable (D : Dat) (L : Lft)

noncomputable def bk (c k : Nat) : Int := dec 44 44 (slot 484 D.b c) k
/-- The class of the pair of two different points. -/
noncomputable def cl2 (i j : Nat) : Nat := cond (Nat.blt i j) (cls D i j) (cls D j i)
noncomputable def faN (c : Nat) : Int := Int.ofNat (slot 24 L.fa c)
noncomputable def fbN (c : Nat) : Int := Int.ofNat (slot 24 L.fb c)
noncomputable def taN (c : Nat) : Int := Int.ofNat (slot 40 L.ta c)
noncomputable def naN (i : Nat) : Int := Int.ofNat (slot 24 L.na i)

/-- The coefficients of a class: a square of a combination of `p²` and `q`, and a remainder that is bounded by fourth powers. -/
noncomputable def coefOk (c : Nat) : Bool :=
  frcI (bk D c 2) fun b2 => frcI (bk D c 4) fun b4 => frcI (bk D c 9) fun b9 => frcI (faN L c) fun fa => frcI (fbN L c) fun fb =>
  and (le (Int.sub (Int.mul 2 b2) (bk D c 8)) 0) <| and (le 0 (Int.sub (Int.mul 2 b2) (bk D c 8))) <|
  and (nea (bk D c 3) 0) <| and (nea (bk D c 10) 0) <| and (nea (Int.add (bk D c 6) (Int.mul fa fa)) 0) <|
  and (nea (Int.sub (bk D c 5) (Int.mul 2 (Int.mul fa fb))) 0) <|
  and (allN (fun k => nea (bk D c k) 2199023255552) 11) <|
  frcI (Int.sub (Int.add (Int.mul 2 b4) (Int.mul 2 (Int.mul fb fb))) b9) fun u =>
  and (le 0 u) (le (Int.mul b9 b9) (Int.mul 2 (Int.mul u (taN L c))))

/-- The weight of a point contains the fourth powers of its pairs and the radial term. -/
noncomputable def nodeOk (i : Nat) : Bool :=
  le (Int.add (Int.mul 2 (sumN intAr (fun j => cond (Nat.beq j i) 0 (taN L (cl2 D i j))) 21)) L.mu) (Int.mul (naN L i) (naN L i))

/-- `∑ₐ (S a i)ₐ (S a j)_c` over the three soft vectors. -/
noncomputable def sS (i j a c : Nat) : Int :=
  Int.add (Int.add (Int.mul (comp (sP D i 0) a) (comp (sP D j 0) c)) (Int.mul (comp (sP D i 1) a) (comp (sP D j 1) c)))
    (Int.mul (comp (sP D i 2) a) (comp (sP D j 2) c))

/-- The coefficient of `u a * v c` for the points `i < j`, with the factor `2 ^ 102`. -/
noncomputable def crossE (i j a c : Nat) : Int :=
  let xi := xP D i
  let xj := xP D j
  let x := sub3 intAr xi xj
  let k := cls D i j
  Int.add (Int.add (Int.sub (Int.sub
    (Int.mul (dl a c) (Int.add (Int.mul (pw 68) (Int.sub (bk D k 7) (Int.mul 2 (bk D k 0)))) (Int.mul (Int.mul 2 L.om) (dot3 intAr xi xj))))
    (Int.mul (Int.mul 2 (bk D k 1)) (Int.mul (comp x a) (comp x c))))
    (Int.mul (Int.mul 2 (bk D k 8)) (Int.sub (Int.mul (comp x a) (comp xj c)) (Int.mul (comp xi a) (comp x c)))))
    (Int.neg (Int.mul (Int.mul 2 L.om) (Int.mul (comp xj a) (comp xi c)))))
    (Int.mul (Int.mul D.W.kap (pw 15)) (sS D i j a c))

/-- The part of the pair of `i` and `j` in the coefficient of `u a * u c`, `a ≤ c`; `f` is `1` for `a = c` and `2` otherwise. -/
noncomputable def partE (i j a c : Nat) (f : Int) : Int :=
  let xi := xP D i
  let x := sub3 intAr xi (xP D j)
  let k := cl2 D i j
  Int.add (Int.mul (dl a c) (Int.mul (pw 67) (Int.add (Int.mul 2 (bk D k 0)) (bk D k 7))))
    (Int.mul f (Int.sub (Int.mul (bk D k 1) (Int.mul (comp x a) (comp x c)))
      (Int.mul (bk D k 8) (Int.add (Int.mul (comp x a) (comp xi c)) (Int.mul (comp x c) (comp xi a))))))

/-- The coefficient of `u a * u c` for the point `i`, `a ≤ c`, with the factor `2 ^ 102`. -/
noncomputable def ownE (i a c : Nat) : Int :=
  let xi := xP D i
  let f : Int := cond (Nat.beq a c) 1 2
  Int.add (sumN intAr (fun j => cond (Nat.beq j i) 0 (partE D i j a c f)) 21)
    (Int.sub (Int.add (Int.add (Int.mul f (Int.mul (Int.sub (Int.mul 4 L.mu) L.om) (Int.mul (comp xi a) (comp xi c)))) (Int.mul (dl a c) (Int.mul L.om (sq3 intAr xi))))
      (Int.mul (Int.mul D.W.kap (pw 14)) (Int.mul f (sS D i i a c)))) (Int.mul (dl a c) (Int.mul D.la (pw 82))))

/-- `k` slots of a row of a packed triangle. -/
noncomputable def cutP (P : Params) (rows a b k : Nat) : Nat :=
  Nat.land (Nat.shiftRight rows (Nat.mul P.w (Nat.add (Nat.sub (Nat.mul a P.n) (Nat.div (Nat.mul a (Nat.sub a 1)) 2)) (Nat.sub b a))))
    (mask (Nat.mul P.w k))

/-- The stored form is the quadratic form, rounded to multiples of `2 ^ 62`. -/
noncomputable def crossOk (i j : Nat) : Bool :=
  allN (fun a => frcN (cutP L.P L.rows (Nat.add 63 (Nat.add (Nat.mul 3 i) a)) (Nat.add 63 (Nat.mul 3 j)) 3) fun r =>
    allN (fun c => nea (Int.sub (Int.mul (pw 62) (dec L.P.w L.P.a r c)) (crossE D L i j a c)) (pw 62)) 3) 3
noncomputable def ownOk (i : Nat) : Bool :=
  allN (fun a => frcN (cutP L.P L.rows (Nat.add 63 (Nat.add (Nat.mul 3 i) a)) (Nat.add 63 (Nat.add (Nat.mul 3 i) a)) (Nat.sub 3 a)) fun r =>
    allN (fun c => nea (Int.sub (Int.mul (pw 62) (dec L.P.w L.P.a r c)) (ownE D L i a (Nat.add a c))) (pw 62)) (Nat.sub 3 a)) 3
/-- The coupling of the two halves is `- 2 ^ 35`. -/
noncomputable def coupOk (s : Nat) : Bool :=
  frcN (cutP L.P L.rows s 63 63) fun r =>
    allN (fun t => nea (Int.add (dec L.P.w L.P.a r t) (Int.mul (dl t s) (pw 35))) 0) 63

/-! ### The features -/

/-- The points of the features: the pairs `i ≤ j` in the order of the packed triangle. -/
def ti : Nat := 315234334899234927382199545337851778310403822266293332172880940429804328532892930961265489269894643538296953865843150416865292402484093473488600271657178113818483462558355176480712705547755829611525530869721195956444359096668881688421951162259757901787023858737872876957559444314360445632293957475925889546131457777252139244025644960627004398370816
def tj : Nat := 315713191751666388100527754731525671389246160922622313570940361296225267798426840589933410029220335214294102547129924169698823208040641602793738918133462983479711354112795967432059846022566781141478691695869297499223549499017848020611025054363376957386443848475164640461941187239742144781001340663280348215043983924997338306709402510390356032456736
def fi (s : Nat) : Nat := slot 5 ti s
def fj (s : Nat) : Nat := slot 5 tj s
/-- The number of the pair `i ≤ j`. -/
def ps (i j : Nat) : Nat := Nat.add (Nat.sub (Nat.mul i 21) (Nat.div (Nat.mul i (Nat.sub i 1)) 2)) (Nat.sub j i)

/-- A feature: the points, the sign of the second point (`0` for a single point), the direction and the two factors. -/
structure Ft where
  i : Nat
  j : Nat
  c : Int
  x : V3 Int
  a : Int
  b : Int

noncomputable def ftr (i j : Nat) : Ft :=
  cond (Nat.beq i j) ⟨i, i, Int.ofNat 0, xP D i, Int.ofNat 0, naN L i⟩
    ⟨i, j, Int.negSucc 0, sub3 intAr (xP D i) (xP D j), faN L (cls D i j), fbN L (cls D i j)⟩

/-- `F` at the feature `f`, with numerals. -/
noncomputable def ftK (f : Ft) (F : Ft → Bool) : Bool :=
  frcN f.i fun i => frcN f.j fun j => frcI f.c fun c => frcI f.x.x fun x => frcI f.x.y fun y => frcI f.x.z fun z =>
  frcI f.a fun a => frcI f.b fun b => F ⟨i, j, c, ⟨x, y, z⟩, a, b⟩

/-- The entry `(s, t)` of the symmetric matrix of a packed triangle. -/
noncomputable def ent (P : Params) (rows s t : Nat) : Int := dec P.w P.a (cutP P rows s t 1) 0
noncomputable def sgE (P : Params) (rows s t : Nat) : Int :=
  cond (Nat.beq s t) (Int.mul 2 (ent P rows s s)) (cond (Nat.blt s t) (ent P rows s t) (ent P rows t s))

/-- The scalar product of the parts of two features at the points. -/
noncomputable def nod (f g : Ft) : Int :=
  Int.add (Int.add (dl f.i g.i) (Int.mul g.c (dl f.i g.j))) (Int.add (Int.mul f.c (dl f.j g.i)) (Int.mul (Int.mul f.c g.c) (dl f.j g.j)))
/-- The entry of the inverse for two features. -/
noncomputable def nnE (f g : Ft) (a c : Nat) : Int :=
  let N := fun p q => sgE L.P L.rows (Nat.add (Nat.mul 3 p) a) (Nat.add (Nat.mul 3 q) c)
  Int.add (Int.add (N f.i g.i) (Int.mul g.c (N f.i g.j))) (Int.add (Int.mul f.c (N f.j g.i)) (Int.mul (Int.mul f.c g.c) (N f.j g.j)))
noncomputable def bl (n : Nat → Nat → Int) (x y : V3 Int) : Int :=
  Int.add (Int.add (Int.mul x.x (Int.add (Int.add (Int.mul (n 0 0) y.x) (Int.mul (n 0 1) y.y)) (Int.mul (n 0 2) y.z)))
    (Int.mul x.y (Int.add (Int.add (Int.mul (n 1 0) y.x) (Int.mul (n 1 1) y.y)) (Int.mul (n 1 2) y.z))))
    (Int.mul x.z (Int.add (Int.add (Int.mul (n 2 0) y.x) (Int.mul (n 2 1) y.y)) (Int.mul (n 2 2) y.z)))
/-- The trace for the two directions. -/
noncomputable def trE (f g : Ft) (n : Nat → Nat → Int) : Int :=
  let s := Int.mul f.b (pw 68)
  let t := Int.mul g.b (pw 68)
  Int.add (Int.sub (Int.sub (Int.mul (Int.mul (Int.mul f.a g.a) (dot3 intAr f.x g.x)) (bl n f.x g.x)) (Int.mul (Int.mul f.a t) (bl n f.x f.x)))
    (Int.mul (Int.mul s g.a) (bl n g.x g.x))) (Int.mul (Int.mul s t) (Int.add (Int.add (n 0 0) (n 1 1)) (n 2 2)))
/-- Nine numbers, evaluated once. -/
noncomputable def nine (n : Nat → Nat → Int) (F : (Nat → Nat → Int) → Bool) : Bool :=
  frcI (n 0 0) fun a => frcI (n 0 1) fun b => frcI (n 0 2) fun c => frcI (n 1 0) fun d => frcI (n 1 1) fun e => frcI (n 1 2) fun f =>
  frcI (n 2 0) fun g => frcI (n 2 1) fun h => frcI (n 2 2) fun i => F fun p q => comp (comp3 ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩ p) q
where
  comp3 (x y z : V3 Int) (a : Nat) : V3 Int :=
    Nat.rec (motive := fun _ => V3 Int) x (fun k _ => Nat.rec (motive := fun _ => V3 Int) y (fun _ _ => z) k) a

/-- The stored entry `z` of the matrix of order 231 (`z` is half of the entry on the diagonal): twice the bound minus the trace, rounded
to multiples of `2 ^ 178`. -/
noncomputable def trOk (f g : Ft) (e : Bool) (z : Int) : Bool :=
  frcI (cond e (Int.mul (pw 179) (Int.sub (Int.ofNat L.ga) z)) (Int.neg (Int.mul (pw 178) z))) fun y =>
  frcI (nod f g) fun x => cond (nea x 0) (nea y (pw 179)) (nine (nnE L f g) fun n => nea (Int.sub y (Int.mul x (trE f g n))) (pw 179))

/-- The row `s` of the matrix of the traces. -/
noncomputable def rowOk (s : Nat) : Bool :=
  ftK (ftr D L (fi s) (fj s)) fun f => frcN (cutP L.Q L.gows s s (Nat.sub 231 s)) fun r =>
    allN (fun k => ftK (ftr D L (fi (Nat.add s k)) (fj (Nat.add s k))) fun g => trOk L f g (Nat.beq k 0) (dec L.Q.w L.Q.a r k)) (Nat.sub 231 s)
end
end T21.Ref.Lift
