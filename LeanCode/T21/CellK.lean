module

public import CAP.Core.Force
public import CAP.Core.Packed

/-! **The form of a centre** in the kernel (`Init` only). A centre is one number, 63 lanes of 22 bits, unit `2 ^ (-20)`, offset `2 ^ 21`. The form is a
matrix of order 64 (coordinate `a` of the point `i` has the index `3 i + a`, the last index is the constant `2 ^ (-7)`), packed in lanes of 94 bits,
the lane `64 r + s` for the entry `(r, s)`, and given as a difference of two natural numbers: natural numbers are twenty times cheaper than integers.
Meaning: `T21/CellAsm.lean`. -/

@[expose] public section
namespace T21.Ref.Cell
open CAP

/-- A point: row, column, reversed row; column times row; the row of ones times `2 ^ 21` with the column and the column of ones times `2 ^ 21` with the
row; the squared norm; `2 ^ 40` minus the squared norm of the point without the offset. -/
structure Pt where
  r : Nat
  c : Nat
  v : Nat
  K : Nat
  F : Nat
  G : Nat
  s : Nat
  e : Nat

/-- The identity of a block; the ones as a row and as a column, times `2 ^ 21`. -/
def J : Nat := Nat.add 1 (Nat.add (Nat.pow 2 6110) (Nat.pow 2 12220))
def er : Nat := Nat.mul 2097152 (Nat.add 1 (Nat.add (Nat.pow 2 94) (Nat.pow 2 188)))
def ec : Nat := Nat.mul 2097152 (Nat.add 1 (Nat.add (Nat.pow 2 6016) (Nat.pow 2 12032)))

noncomputable def mkPt (er ec C i : Nat) (F : Pt → Bool) : Bool :=
  (fun x y z =>
    frcN (Nat.add x (Nat.add (Nat.shiftLeft y 94) (Nat.shiftLeft z 188))) fun r =>
    frcN (Nat.add x (Nat.add (Nat.shiftLeft y 6016) (Nat.shiftLeft z 12032))) fun c =>
    frcN (Nat.add z (Nat.add (Nat.shiftLeft y 94) (Nat.shiftLeft x 188))) fun v =>
    frcN (Nat.mul c r) fun K => frcN (Nat.mul ec r) fun f => frcN (Nat.mul c er) fun g =>
    frcN (Nat.add (Nat.mul x x) (Nat.add (Nat.mul y y) (Nat.mul z z))) fun s =>
    frcN (Nat.add (Nat.mul 4194304 (Nat.add x (Nat.add y z))) 1099511627776) fun t =>
    frcN (Nat.sub t (Nat.add s 13194139533312)) fun e =>
      and (Nat.ble (Nat.add s 13194139533312) t) (and (Nat.ble e 65536) (F ⟨r, c, v, K, f, g, s, e⟩)))
  (slot 22 C (Nat.mul 3 i)) (slot 22 C (Nat.add (Nat.mul 3 i) 1)) (slot 22 C (Nat.add (Nat.mul 3 i) 2))

/-- The first `n` points, the last one first. -/
noncomputable def pts (er ec C n : Nat) (F : List Pt → Bool) : Bool :=
  Nat.rec (motive := fun _ => (List Pt → Bool) → Bool) (fun F => F []) (fun i ih F => ih fun l => mkPt er ec C i fun p => F (p :: l)) n F

/-- A step of Newton for `2 ^ 70 / √N`; six steps from a linear function. The result is tested, not proved. -/
def nwt (N y : Nat) : Nat := Nat.shiftRight (Nat.mul y (Nat.sub 3458764513820540928 (Nat.shiftRight (Nat.mul N (Nat.mul y y)) 80))) 61
def isq (N : Nat) : Nat := nwt N (nwt N (nwt N (nwt N (nwt N (nwt N (Nat.sub 1632550418034688 (Nat.mul N 276)))))))

/-- The three blocks of a pair, `p` the later point, each as a difference: `(p, p)`, `(q, q)`, `(q, p)`. -/
noncomputable def blk (p q : Pt) (cp Y KS s6 b3 uJ aJ : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  (fun Q1 Q2 => F
      (Nat.add (Nat.add Q1 uJ) (Nat.mul b3 (Nat.add Y (Nat.add p.F p.G)))) (Nat.add Q2 (Nat.mul b3 (Nat.add (Nat.mul 2 p.K) (Nat.add q.F q.G))))
      (Nat.add (Nat.add Q1 uJ) (Nat.mul b3 (Nat.add Y (Nat.add q.F q.G)))) (Nat.add Q2 (Nat.mul b3 (Nat.add (Nat.mul 2 q.K) (Nat.add p.F p.G))))
      (Nat.add Q2 (Nat.mul b3 (Nat.add KS (Nat.add p.F q.G)))) (Nat.add Q1 (Nat.mul b3 (Nat.add (Nat.mul 2 cp) (Nat.add p.G q.F)))))
    (Nat.mul s6 KS) (Nat.add (Nat.mul s6 Y) aJ)

/-- The pairs of the point `p` with the points of the list (the last one first); `si = 94 · 3 i`, `sb = 94 · (63 - 3 i)`, `sj = 94 · 3 j`. -/
noncomputable def inn (J ec : Nat) (p : Pt) (si sb : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (l : List Pt) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ => F)
   (fun q _ ih sj cu ce dp dn ap an =>
     frcN (Nat.sub (Nat.add p.s q.s) (Nat.mul 2 (slot 94 (Nat.mul p.r q.v) 2))) fun N =>
     frcN (isq N) fun u =>
     and (and (Nat.ble 1393796574908084934183468428242578257575936 (Nat.mul (Nat.mul u u) N)) (Nat.ble (Nat.mul (Nat.mul u u) N) 1393796574908163946345982392040522594123776))
      ((fun a3 u4 cp Y =>
        (fun a8 => blk p q cp Y (Nat.add p.K q.K) (Nat.mul 6 (Nat.shiftRight (Nat.mul (Nat.mul u u) a3) 126)) (Nat.shiftRight a3 26)
          (Nat.mul (Nat.shiftLeft u 16) J) (Nat.mul (Nat.shiftLeft a3 15) J) fun pp pn qp qn cp cn =>
        frcN (Nat.add cu u) fun cu => frcN (Nat.add ce (Nat.mul u (Nat.add p.e q.e))) fun ce =>
        frcN (Nat.add dp (Nat.add pp (Nat.shiftLeft (Nat.add (Nat.mul a8 q.c) (Nat.mul u4 p.c)) sb))) fun dp =>
        frcN (Nat.add dn (Nat.add pn (Nat.shiftLeft (Nat.add (Nat.mul a8 p.c) (Nat.mul u4 ec)) sb))) fun dn =>
        frcN (Nat.add (Nat.shiftLeft ap 18048) (Nat.add (Nat.shiftLeft cp si) (Nat.add (Nat.shiftLeft qp sj) (Nat.shiftLeft (Nat.add (Nat.mul a8 p.c) (Nat.mul u4 q.c)) 5922)))) fun ap =>
        frcN (Nat.add (Nat.shiftLeft an 18048) (Nat.add (Nat.shiftLeft cn si) (Nat.add (Nat.shiftLeft qn sj) (Nat.shiftLeft (Nat.add (Nat.mul a8 q.c) (Nat.mul u4 ec)) 5922)))) fun an =>
        ih (Nat.sub sj 282) cu ce dp dn ap an)
        (Nat.sub (Nat.mul 8 a3) (Nat.shiftRight (Nat.mul (Nat.add p.e q.e) a3) 39)))
        (Nat.shiftRight (Nat.mul (Nat.mul u u) u) 98) (Nat.shiftLeft u 4) (Nat.mul q.c p.r) (Nat.add (Nat.mul q.c p.r) (Nat.mul p.c q.r)))) l

/-- All pairs. `m` is the weight of the radial squares, `EE` the block of ones times `2 ^ 42`. -/
noncomputable def out (J ec m EE : Nat) (F : Nat → Nat → Nat → Nat → Bool) (l : List Pt) : Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ => F)
   (fun p l ih i cu ce tp tn =>
     frcN (Nat.mul 282 i) fun si => frcN (Nat.sub 5922 si) fun sb =>
     inn J ec p si sb (fun cu ce dp dn ap an =>
       frcN (Nat.add tp (Nat.add ap (Nat.shiftLeft dp (Nat.mul 18330 i)))) fun tp =>
       frcN (Nat.add tn (Nat.add an (Nat.shiftLeft dn (Nat.mul 18330 i)))) fun tn => ih (Nat.sub i 1) cu ce tp tn) l (Nat.sub si 282) cu ce
         (Nat.mul m (Nat.add p.K EE)) (Nat.mul m (Nat.add p.F p.G)) 0 0) l

/-- **The form of the centre** `C`: the matrix without its last entry as a difference, and the sums `Σ u`, `Σ u (ε i + ε j)` for the last entry.
`m = 2 ^ 26 · 16 μ`. -/
noncomputable def asm (m C : Nat) (F : Nat → Nat → Nat → Nat → Bool) : Bool :=
  frcN J fun J => frcN er fun er => frcN ec fun ec => frcN (Nat.mul ec er) fun EE => pts er ec C 21 fun l => out J ec m EE F l 20 0 0 0 0
end T21.Ref.Cell
