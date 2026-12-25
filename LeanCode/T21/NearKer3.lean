import T21.NearKer2

/-! # Kernel test: the bounds of a hull are covered by boxes, by cells and by local chains of claims -/
namespace T21.Near.K
open T21.Face.K T21.One.K T21.Cov.K

/-- A cover of a table: a leaf `lf` is a box with a relabelling, `su` a cell that is treated elsewhere, moved by an automorphism of the hull, `nd` divides the interval of the product of the pair `i, j`
(`j < i`) at `v`, `cl` proves a claim from the bounds and goes on with the smaller table (a claim with `i = 0` is a contradiction and ends the branch). -/
inductive Ct where
  | lf (k : Nat) (m : Au)
  | su (k : Nat) (m : Au)
  | nd (i j v : Nat) (x y : Ct)
  | cl (c : Cl) (x : Ct)
/-- The bounds `K` are inside the bounds `C` moved by the automorphism `m`. -/
def inT (K : TB) (m : Au) (C : TB) : Bool := allN (fun i => allN (fun j => (fun q => Nat.ble (lw C i j) (fld K.lo q) && Nat.ble (fld K.hi q) (up C i j))
  (pix (Nat.max (gg m i) (gg m j)) (Nat.min (gg m i) (gg m j)))) i) 21
/-- The claim `f` is put into the table. -/
noncomputable def upF (f : Fc) (lo hi : Nat) (k : Nat → Nat → Bool) : Bool :=
  bif f.s then force (pt hi (pix f.i f.j) f.b) fun h => k lo h else force (pt lo (pix f.i f.j) f.b) fun l => k l hi
noncomputable def cvL (R : RW) (L : List NP) (Bs : List (List (Nat × Nat))) (Cs : List TB) : Ct → Nat → Nat → Bool
  | .lf k m, lo, hi => boxK ⟨lo, hi⟩ m (List.getD Bs k []) && Nat.blt k (List.length Bs)
  | .su k m, lo, hi => (auK R m && inT ⟨lo, hi⟩ m (List.getD Cs k ⟨0, 0⟩)) && Nat.blt k (List.length Cs)
  | .nd i j v x y, lo, hi => ((Nat.blt i 21 && Nat.blt j i) && Nat.blt v 4294967296) &&
      ((force (pt hi (pix i j) v) fun h => cvL R L Bs Cs x lo h) && force (pt lo (pix i j) v) fun l => cvL R L Bs Cs y l hi)
  | .cl c x, lo, hi => (Nat.blt c.f.b 4294967296 && clK R L ⟨lo, hi⟩ c) && (Nat.beq c.f.i 0 || upF c.f lo hi fun l h => cvL R L Bs Cs x l h)
/-- The claims in their order, from the table `lo, hi` of a cell to the table `K'` (without automorphisms). -/
noncomputable def chC (R : RW) (L : List NP) (K' : TB) : List Cl → Nat → Nat → Bool
  | [], lo, hi => Nat.beq lo K'.lo && Nat.beq hi K'.hi
  | c :: C, lo, hi => (Nat.blt c.f.b 4294967296 && clK R L ⟨lo, hi⟩ c) && upF c.f lo hi fun l h => chC R L K' C l h
end T21.Near.K
