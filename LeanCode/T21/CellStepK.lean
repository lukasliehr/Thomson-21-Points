module

public import T21.CellK
public import T21.PackPsdK

/-! **One step of a leaf** in the kernel (`Init` only). Every quadratic inequality is a pair of natural numbers `P, N` (the matrix of order 64 is
their difference, lanes of 94 bits as in `T21/CellK.lean`) with a bound `B` of the entries. A step adds the inequalities with natural multipliers
and tests that the sum is definite: so one of them is wrong, namely the assumption that the configuration is outside the ball of the target.
Meaning: `T21/CellStep.lean`. -/

@[expose] public section
namespace T21.Ref.Cell
open CAP T21.Pd

/-- `f 0 + … + f (n - 1)`. -/
noncomputable def sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (f k)) n
noncomputable def al (f : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => and (f k) ih) n

/-- The 63 coordinates of a centre as a row, as a column, their sum, and the product of two. -/
noncomputable def rowN (C : Nat) : Nat := sm (fun r => Nat.shiftLeft (slot 22 C r) (Nat.mul 94 r)) 63
noncomputable def colN (C : Nat) : Nat := sm (fun r => Nat.shiftLeft (slot 22 C r) (Nat.mul 6016 r)) 63
noncomputable def sumN (C : Nat) : Nat := sm (fun r => slot 22 C r) 63
noncomputable def dotN (A C : Nat) : Nat := sm (fun r => Nat.mul (slot 22 A r) (slot 22 C r)) 63

/-- A linear functional: the row, its square as a difference `p - n`, the column at the last index, the sum. -/
structure Sl where
  s : Nat
  p : Nat
  n : Nat
  c : Nat
  m : Nat

/-- The identity, the ones in the last column, the offsets of all lanes, the functionals. -/
structure Env where
  g : Nat
  c1 : Nat
  z : Nat
  l : List Sl

noncomputable def mkSl (R1 C1 s : Nat) (F : Sl → Bool) : Bool :=
  frcN (colN s) fun c => frcN (rowN s) fun r => frcN (Nat.add (Nat.mul c r) (Nat.mul 4398046511104 (Nat.mul C1 R1))) fun p =>
  frcN (Nat.mul 2097152 (Nat.add (Nat.mul c R1) (Nat.mul C1 r))) fun n => frcN (Nat.shiftLeft c 5922) fun c => frcN (sumN s) fun m => F ⟨s, p, n, c, m⟩

noncomputable def mkSls (R1 C1 : Nat) (l : List Nat) : (List Sl → Bool) → Bool :=
  List.rec (motive := fun _ => (List Sl → Bool) → Bool) (fun F => F []) (fun s _ ih F => mkSl R1 C1 s fun x => ih fun l => F (x :: l)) l

noncomputable def envK (l : List Nat) (F : Env → Bool) : Bool :=
  frcN (ones 22 63) fun o => frcN (rowN o) fun R1 => frcN (colN o) fun C1 => frcN (Nat.shiftLeft C1 5922) fun c1 =>
  frcN (sm (fun r => Nat.shiftLeft 1 (Nat.mul 6110 r)) 63) fun g => frcN (Nat.shiftLeft (ones 94 4096) 91) fun z => mkSls R1 C1 l fun l => F ⟨g, c1, z, l⟩

/-- The intervals of the functionals, with the multipliers `t`; `sc` the sum of the centre. -/
noncomputable def slb (c1 c sc lo hi t : Nat) (F : Nat → Nat → Nat → Bool) (l : List Sl) : Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ => F)
    (fun x _ ih i P N B => frcN (slot 40 t i) fun t =>
      cond (Nat.beq t 0) (ih (Nat.add i 1) P N B)
      (frcN (Nat.add (dotN x.s c) 435406604599296) fun D => frcN (Nat.mul 2097152 (Nat.add x.m sc)) fun E =>
      frcN (Nat.add E (slot 48 lo i)) fun L => frcN (Nat.add E (slot 48 hi i)) fun H =>
      frcN (Nat.shiftRight (Nat.sub (Nat.add D 8191) L) 13) fun a => frcN (Nat.shiftRight (Nat.sub D H) 13) fun b => frcN (Nat.add a b) fun g =>
      and (and (Nat.ble L D) (Nat.ble H D)) (and (and (and (Nat.ble a 2281701376) (Nat.ble 2013265920 a)) (and (Nat.ble b 2281701376) (Nat.ble 2013265920 b)))
      (frcN (Nat.add P (Nat.mul t (Nat.add (Nat.add (Nat.mul 2 x.p) (Nat.add (Nat.mul g x.c) (Nat.mul 9007199254740992 c1)))
          (Nat.shiftLeft (Nat.mul 2 (Nat.add (Nat.mul a b) 4611686018427387904)) 384930)))) fun P =>
       frcN (Nat.add N (Nat.mul t (Nat.add (Nat.add (Nat.mul 2 x.n) (Nat.add (Nat.mul 4294967296 x.c) (Nat.mul (Nat.mul g 2097152) c1)))
          (Nat.shiftLeft (Nat.mul 4294967296 g) 384930)))) fun N =>
       frcN (Nat.add B (Nat.mul t (Nat.add 1125899906842624 (Nat.mul 2 (Nat.mul (Nat.add (Nat.sub a 2147483648) (Nat.sub 2147483648 a)) (Nat.add (Nat.sub b 2147483648) (Nat.sub 2147483648 b))))))) fun B => ih (Nat.add i 1) P N B)))) l

/-- A step: the region, the multipliers of the functionals (40 bits each), of the ball, of the ball of the table and of the inequality of the table (for
later steps), of the inequality of the centre, of the target; the
target and the square of its radius (unit `2 ^ (-40)`). -/
structure Stp where
  r : Nat
  t : Nat
  t0 : Nat
  tr : Nat
  tt : Nat
  ta : Nat
  l : Nat
  c : Nat
  q : Nat

def par64 : Par := ⟨64, 94, 91, 41, 92, 43, 100, 137438953472, 16⟩

noncomputable def lst1 (E : Env) (P N B : Nat) : Bool := and (Nat.ble B 2475880078570760549798248448) (pd par64 (Nat.sub (Nat.add P E.z) N))

/-- The ball with the centre `c`, the target, and the test. -/
noncomputable def fin (E : Env) (c q : Nat) (s : Stp) (P N B : Nat) : Bool :=
  frcN (Nat.add P (Nat.mul (Nat.mul s.t0 67108864) E.g)) fun P => frcN (Nat.add N (Nat.shiftLeft (Nat.mul s.t0 q) 384930)) fun N =>
  frcN (Nat.add B (Nat.mul s.t0 (Nat.add 67108864 q))) fun B =>
  cond (Nat.beq s.l 0) (lst1 E P N B)
    (frcN (Nat.sub (Nat.add (dotN c c) (dotN s.c s.c)) (Nat.mul 2 (dotN c s.c))) fun W =>
      (lst1 E (Nat.add P (Nat.mul s.l (Nat.add (Nat.shiftLeft (colN s.c) 5935) (Nat.shiftLeft s.q 384930))))
        (Nat.add N (Nat.mul s.l (Nat.add (Nat.mul 67108864 E.g) (Nat.add (Nat.shiftLeft (colN c) 5935) (Nat.shiftLeft W 384930)))))
        (Nat.add B (Nat.mul s.l (Nat.add 68719476736 (Nat.add W s.q))))))

/-- The metric of a region: rows of the triangle, 36 bits, offset `2 ^ 35`; as a difference. -/
noncomputable def metP (M : Nat) : Nat :=
  sm (fun r => Nat.shiftLeft (frcN (Nat.land (Nat.shiftRight M (Nat.mul 36 (Nat.sub (Nat.mul 63 r) (Nat.div (Nat.mul r (Nat.sub r 1)) 2)))) (mask (Nat.mul 36 (Nat.sub 63 r)))) fun R =>
    sm (fun s => Nat.shiftLeft (slot 36 R s) (Nat.mul 94 s)) (Nat.sub 63 r)) (Nat.mul 6110 r)) 63
noncomputable def metN : Nat := sm (fun r => Nat.shiftLeft (Nat.mul 34359738368 (ones 94 (Nat.sub 63 r))) (Nat.mul 6110 r)) 63

/-- A region, as far as the steps see it: the root, `16 μ`, the largest square of the radius, the windows of the squares of the chords, the
least square of the projection on the root, the metric. -/
structure Rg where
  g : Nat
  m : Nat
  q : Nat
  s1 : Nat
  s2 : Nat
  kg : Nat
  M : Nat

/-- The admission of a centre at the pair `j < i`. -/
noncomputable def adm1 (R : Rg) (c i j : Nat) : Bool :=
  frcN (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j) fun e =>
  (fun x y z x' y' z' =>
    (fun u v w u' v' w' =>
      frcN (Nat.add (Nat.add (Nat.mul x x) (Nat.mul x' x')) (Nat.add (Nat.add (Nat.mul y y) (Nat.mul y' y')) (Nat.add (Nat.mul z z) (Nat.mul z' z')))) fun p =>
      frcN (Nat.mul 2 (Nat.add (Nat.mul x x') (Nat.add (Nat.mul y y') (Nat.mul z z')))) fun n => frcN (Nat.sub p n) fun N =>
      frcN (Nat.add (Nat.add (Nat.mul u x) (Nat.mul u' x')) (Nat.add (Nat.add (Nat.mul v y) (Nat.mul v' y')) (Nat.add (Nat.mul w z) (Nat.mul w' z')))) fun p =>
      frcN (Nat.add (Nat.add (Nat.mul u x') (Nat.mul u' x)) (Nat.add (Nat.add (Nat.mul v y') (Nat.mul v' y)) (Nat.add (Nat.mul w z') (Nat.mul w' z)))) fun n =>
      frcN (Nat.sub p n) fun I =>
      and (and (Nat.ble (slot 44 R.s1 e) N) (Nat.ble N (slot 44 R.s2 e))) (and (Nat.ble n p) (Nat.ble (Nat.mul (slot 44 R.kg e) N) (Nat.mul I I))))
      (slot 22 R.g (Nat.mul 3 i)) (slot 22 R.g (Nat.add (Nat.mul 3 i) 1)) (slot 22 R.g (Nat.add (Nat.mul 3 i) 2))
      (slot 22 R.g (Nat.mul 3 j)) (slot 22 R.g (Nat.add (Nat.mul 3 j) 1)) (slot 22 R.g (Nat.add (Nat.mul 3 j) 2)))
    (slot 22 c (Nat.mul 3 i)) (slot 22 c (Nat.add (Nat.mul 3 i) 1)) (slot 22 c (Nat.add (Nat.mul 3 i) 2))
    (slot 22 c (Nat.mul 3 j)) (slot 22 c (Nat.add (Nat.mul 3 j) 1)) (slot 22 c (Nat.add (Nat.mul 3 j) 2))
noncomputable def adm (R : Rg) (c q : Nat) : Bool := and (Nat.ble q R.q) (al (fun i => al (adm1 R c i) i) 21)

/-- The comparison with the table: `lam |Y - c|² + f (Y - c) ≤ pen Σ (S (Y - c))² + (K - k)`, units `2 ^ -20` (`lam`, `pen`, `f`) and `2 ^ -40` (`K`, `k`);
`f` has 63 lanes of 22 bits with the offset `2 ^ 21`, as the centre. -/
structure Tbl where
  c : Nat
  q : Nat
  lam : Nat
  pen : Nat
  K : Nat
  k : Nat
  f : Nat

/-- The ball of the table, seen from the centre `c`. -/
noncomputable def oldB (E : Env) (T : Tbl) (c t : Nat) (F : Nat → Nat → Nat → Bool) (P N B : Nat) : Bool :=
  cond (Nat.beq t 0) (F P N B)
    (frcN (Nat.sub (Nat.add (dotN c c) (dotN T.c T.c)) (Nat.mul 2 (dotN c T.c))) fun W =>
      frcN (Nat.add P (Nat.mul t (Nat.add (Nat.mul 67108864 E.g) (Nat.add (Nat.shiftLeft (colN c) 5935) (Nat.shiftLeft W 384930))))) fun P =>
      frcN (Nat.add N (Nat.mul t (Nat.add (Nat.shiftLeft (colN T.c) 5935) (Nat.shiftLeft T.q 384930)))) fun N =>
      F P N (Nat.add B (Nat.mul t (Nat.add 68719476736 (Nat.add W T.q)))))

/-- The part of the first `n` functionals in the inequality of the table, seen from `c`: `- p (S d + β)²`. -/
noncomputable def oldS (T : Tbl) (c1 c p : Nat) (F : Nat → Nat → Nat → Bool) (n : Nat) : List Sl → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Sl → Nat → Nat → Nat → Bool) (fun _ => F)
    (fun _ ih l => List.rec (motive := fun _ => Nat → Nat → Nat → Bool) F (fun x l _ P N B =>
      frcN (Nat.add (dotN x.s c) (Nat.mul 2097152 (sumN T.c))) fun u => frcN (Nat.add (dotN x.s T.c) (Nat.mul 2097152 (sumN c))) fun v =>
      frcN (Nat.add (Nat.sub u v) (Nat.sub v u)) fun b =>
      and (Nat.ble b 2199023255552) (
      frcN (Nat.add P (Nat.mul p (Nat.add (Nat.mul 8192 x.n) (Nat.add (Nat.mul v x.c) (Nat.mul (Nat.mul u 2097152) c1))))) fun P =>
      frcN (Nat.add N (Nat.add (Nat.mul p (Nat.add (Nat.mul 8192 x.p) (Nat.add (Nat.mul u x.c) (Nat.mul (Nat.mul v 2097152) c1))))
        (Nat.shiftLeft (Nat.shiftRight (Nat.add (Nat.mul p (Nat.mul b b)) 8191) 13) 384930))) fun N =>
      ih l P N (Nat.add B (Nat.mul p 1180591620717411303424)))) l) n

/-- The inequality of the table, seen from `c`. -/
noncomputable def oldT (E : Env) (T : Tbl) (c t : Nat) (F : Nat → Nat → Nat → Bool) (P N B : Nat) : Bool :=
  cond (Nat.beq t 0) (F P N B)
    (frcN (Nat.sub (Nat.add (dotN c c) (dotN T.c T.c)) (Nat.mul 2 (dotN c T.c))) fun W =>
      frcN (Nat.shiftRight (Nat.mul t T.lam) 13) fun a => frcN (Nat.shiftRight (Nat.add (Nat.mul t T.pen) 9007199254740991) 53) fun p =>
      frcN (Nat.add (dotN T.f c) (Nat.mul 2097152 (sumN T.c))) fun u => frcN (Nat.add (dotN T.f T.c) (Nat.mul 2097152 (sumN c))) fun v =>
      frcN (Nat.add (Nat.shiftRight (Nat.mul a W) 13) (Nat.shiftRight (Nat.mul t (Nat.add u T.k)) 6)) fun w =>
      frcN (Nat.shiftRight (Nat.add (Nat.mul t (Nat.add v T.K)) 63) 6) fun k => frcN (Nat.mul 64 t) fun t' =>
      frcN (Nat.add P (Nat.add (Nat.add (Nat.mul a (Nat.add (Nat.mul 8192 E.g) (Nat.shiftLeft (colN c) 5922))) (Nat.mul t' (Nat.shiftLeft (colN T.f) 5922)))
        (Nat.shiftLeft w 384930))) fun P =>
      frcN (Nat.add N (Nat.add (Nat.add (Nat.mul a (Nat.shiftLeft (colN T.c) 5922)) (Nat.mul t' (Nat.mul 2097152 E.c1))) (Nat.shiftLeft k 384930))) fun N =>
      oldS T E.c1 c p F 3 E.l P N (Nat.add B (Nat.add (Nat.add (Nat.mul a 8388608) (Nat.mul t' 2097152)) (Nat.add (Nat.sub w k) (Nat.sub k w)))))

/-- **A step from the ball** `|Y - c|² ≤ q / 2 ^ 40`. The constant is `12 U 2 ^ 80 + 210 · 2 ^ 44`, `U = 167.6416224`. -/
noncomputable def nxt (E : Env) (T : Tbl) (R : Rg) (c q lo hi : Nat) (s : Stp) : Bool :=
  and (adm R c q) (
  asm (Nat.mul 67108864 R.m) c fun cu ce tp tn =>
  frcN (Nat.mul 12884901888 cu) fun kp =>
  frcN (Nat.add (Nat.add (Nat.shiftRight (Nat.mul 3 ce) 10) 1) (Nat.add 2431995429141048490534724016 (Nat.mul 22548578304 R.m))) fun kn =>
  and (and (Nat.ble kp (Nat.add kn 1208925819614629174706176)) (Nat.ble kn (Nat.add kp 1208925819614629174706176))) (
  frcN (Nat.mul 16 q) fun q4 =>
  frcN (Nat.mul s.ta (Nat.add (Nat.add tp (Nat.shiftLeft kp 384930)) (Nat.mul q4 metN))) fun P =>
  frcN (Nat.mul s.ta (Nat.add (Nat.add tn (Nat.shiftLeft kn 384930)) (Nat.add (Nat.mul 5629499534213120 E.g) (Nat.mul q4 (metP R.M))))) fun N =>
  slb E.c1 c (sumN c) lo hi s.t (oldB E T c s.tr (oldT E T c s.tt (fin E c q s))) E.l 0 P N (Nat.mul s.ta (Nat.add 4835703278458516698824704 (Nat.mul q4 34359738368)))))

/-- The sum of the squares of the first `n` functionals. -/
noncomputable def sq (f : Sl → Nat) (n : Nat) : List Sl → Nat :=
  Nat.rec (motive := fun _ => List Sl → Nat) (fun _ => 0) (fun _ ih l => List.rec (motive := fun _ => Nat) 0 (fun x l _ => Nat.add (f x) (ih l)) l) n

/-- **The first step**, from the table. -/
noncomputable def fst (E : Env) (T : Tbl) (lo hi : Nat) (s : Stp) : Bool :=
  and (and (Nat.ble T.lam 1048576) (and (Nat.ble T.pen 1048576) (and (Nat.ble T.K 1099511627776) (Nat.ble T.k 1099511627776)))) (
  frcN (Nat.mul s.ta (Nat.add (Nat.add (Nat.mul (Nat.mul T.lam 1099511627776) E.g) (Nat.mul T.pen (sq Sl.n 3 E.l)))
    (Nat.add (Nat.shiftLeft T.k 384964) (Nat.shiftLeft (colN T.f) 5968)))) fun P =>
  frcN (Nat.mul s.ta (Nat.add (Nat.add (Nat.shiftLeft T.K 384964) (Nat.mul T.pen (sq Sl.p 3 E.l))) (Nat.mul 147573952589676412928 E.c1))) fun N =>
  slb E.c1 T.c (sumN T.c) lo hi s.t (fin E T.c T.q s) E.l 0 P N (Nat.mul s.ta 37778931862957161709568))

/-! ### A leaf -/

/-- The steps after the first one; `G` is the test of the last ball. -/
noncomputable def chn (E : Env) (T : Tbl) (R : Nat → Rg) (G : Nat → Nat → Bool) (lo hi : Nat) (l : List Stp) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun la c q => cond (Nat.beq la 0) true (G c q))
    (fun s _ ih _ c q => and (nxt E T (R s.r) c q lo hi s) (ih s.l s.c s.q)) l

/-- A leaf: the intervals (48 bits, offset `2 ^ 47`) and the steps. -/
structure Lf where
  lo : Nat
  hi : Nat
  s : Stp
  l : List Stp

noncomputable def leaf (E : Env) (T : Tbl) (R : Nat → Rg) (G : Nat → Nat → Bool) (L : Lf) : Bool :=
  and (fst E T L.lo L.hi L.s) (chn E T R G L.lo L.hi L.l L.s.l L.s.c L.s.q)
end T21.Ref.Cell
