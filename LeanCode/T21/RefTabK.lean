module

public import T21.RefCertK

/-! Kernel checks of a table of a certificate (`Init` only): the points are almost unit vectors, the intervals of the chords, the second
moments. -/

@[expose] public section
namespace T21.Ref.Cert
open CAP

/-- The length of the integer vector of the point `i` is within `1` of `2 ^ 34`. -/
noncomputable def unitOk (D : Dat) (i : Nat) : Bool :=
  decide (Int.ofNat 295147905144993087489 ≤ sq3 intAr (xP D i)) && decide (sq3 intAr (xP D i) ≤ Int.ofNat 295147905213712564225)

/-- The square of the distance of two rounded points. -/
noncomputable def sqd (D : Dat) (i j : Nat) : Int := sq3 intAr (sub3 intAr (xP D i) (xP D j))

/-- The chord of the pair is in the interval of its class: `S / 2 ^ 20 < s < (S + 2) / 2 ^ 20`. -/
noncomputable def chordOk (D : Dat) (i j : Nat) : Bool :=
  frcN (sN D (cls D i j)) fun S =>
    decide (Int.add (Int.ofNat (Nat.mul (Nat.pow S 2) 268435456)) (Int.ofNat 1099511627776) ≤ sqd D i j) &&
    decide (Int.add (sqd D i j) (Int.ofNat 1099511627776) ≤ Int.ofNat (Nat.mul (Nat.pow (Nat.add S 2) 2) 268435456))

/-- A moment of the rounded coordinates, with the factor `2 ^ 68`. -/
noncomputable def mom (D : Dat) (f g : V3 Int → Int) : Int := sumN intAr (fun i => Int.mul (f (xP D i)) (g (xP D i))) 21
/-- The absolute value of an integer. -/
def az (z : Int) : Int := Int.ofNat (Int.natAbs z)
/-- The matrix of the moments is at least `m / 1000`. -/
noncomputable def momOk (D : Dat) (m : Nat) : Bool :=
  let l := Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936)
  decide (Int.add l (Int.mul 1000 (Int.add (az (mom D V3.x V3.y)) (az (mom D V3.x V3.z)))) ≤ Int.mul 1000 (mom D V3.x V3.x)) &&
  (decide (Int.add l (Int.mul 1000 (Int.add (az (mom D V3.x V3.y)) (az (mom D V3.y V3.z)))) ≤ Int.mul 1000 (mom D V3.y V3.y)) &&
  decide (Int.add l (Int.mul 1000 (Int.add (az (mom D V3.x V3.z)) (az (mom D V3.y V3.z)))) ≤ Int.mul 1000 (mom D V3.z V3.z)))
end T21.Ref.Cert
