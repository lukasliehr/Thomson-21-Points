module
public import T21.CellRegK
@[expose] public section
namespace T21.Ref.Cell.K.Fast
open CAP T21.Pd
/-- W is a 64x64 array with a padding vertex. Entries have 43 bits and offset 2^42. -/
def wrow (w i : Nat) : Nat := slot 2752 w i
def swap (w d : Nat) : Nat :=
  let mask0 := Nat.mul (Nat.mul (sh (mask (43*d)) (43*d)) (ones (86*d) (32/d)))
    (Nat.mul (ones 2752 d) (ones (5504*d) (32/d)))
  let gap := Nat.mul 2709 d
  let t := Nat.land (Nat.xor w (Nat.shiftRight w gap)) mask0
  Nat.xor w (Nat.lor t (sh t gap))
noncomputable def symmetric (w : Nat) : Bool :=
  frcN (swap w 1) fun a => frcN (swap a 2) fun a => frcN (swap a 4) fun a =>
  frcN (swap a 8) fun a => frcN (swap a 16) fun a => Nat.beq w (swap a 32)

def smask (b s k : Nat) : Nat := Nat.mul (mask (Nat.mul b k)) (ones (Nat.mul (Nat.mul 2 k) s) (Nat.div 32 k))
noncomputable def widen (b s : Nat) (F : (Nat → Nat) → Bool) : Bool :=
  frcN (smask b s 32) fun a => frcN (smask b s 16) fun c => frcN (smask b s 8) fun d =>
  frcN (smask b s 4) fun e => frcN (smask b s 2) fun f => frcN (smask b s 1) fun g =>
  let z := fun (x m gap : Nat) =>
    let l := Nat.land x m
    Nat.add l (sh (Nat.sub x l) gap)
  F (fun x => z (z (z (z (z (z x a (32*(s-b))) c (16*(s-b))) d (8*(s-b))) e (4*(s-b))) f (2*(s-b))) g (s-b))

noncomputable def block (m w : Nat) (F : Nat → Bool) : Bool :=
  widen 36 82 fun wm => widen 43 82 fun wi =>
  frcN (sh (ones 82 126) 66) fun blank => frcN (ones 82 63) fun on =>
  let go := fun k (next : Nat → Bool) acc =>
    let j := Nat.sub 63 k
    let v := Nat.land (Nat.shiftRight m (Nat.mul 36 (mh k k))) (mask (Nat.mul 36 j))
    let mrow := Nat.sub (Nat.add blank (sh (wm v) (Nat.add (Nat.mul 82 k) 29)))
      (Nat.add (sh (ones 82 j) (Nat.add (Nat.mul 82 k) 64)) (sh 1 (Nat.add (Nat.mul 82 (Nat.add 63 k)) 60)))
    let wr := Nat.add (sh on 66) (sh (wi (Nat.land (wrow w k) (mask 2709))) (Nat.add (Nat.mul 82 63) 24))
    frcN (Nat.add (Nat.add acc (sh mrow (Nat.mul 10332 k))) (sh wr (Nat.mul 10332 (Nat.add 63 k)))) next
  (List.range 63).foldr go F 0

noncomputable def strips (w : Nat) (F : List Nat → Bool) : Bool :=
  widen 43 (15*lane) fun wid =>
  let go := fun i (next : List Nat → Bool) acc =>
    frcN (wid (Nat.land (wrow w (3*i)) (mask 2709))) fun x =>
    frcN (wid (Nat.land (wrow w (3*i+1)) (mask 2709))) fun y =>
    frcN (wid (Nat.land (wrow w (3*i+2)) (mask 2709))) fun z =>
    frcN (x + sh y lane + sh z (2*lane)) fun q => next (q::acc)
  (List.range 21).foldr go (fun a => F a.reverse) []

noncomputable def first (m w : Nat) : Bool := symmetric w && block m w (pd (par 126))

structure Fe where
  i : Nat
  j : Nat
  id : Nat
  dir : Sg
  rev : Sg
def s3 (a b c : Nat) (i j k : Nat) : Nat :=
  Nat.add (sh a i) (Nat.add (sh b j) (sh c k))
def three (x y z : Sg) (a b c : Nat) : Sg :=
  (s3 x.1 y.1 z.1 a b c, s3 x.2 y.2 z.2 a b c)
def prod (u v : Sg) (l a bp bn diag : Nat) : Sg :=
  let p := times u v
  (Nat.mul l (Nat.add (Nat.mul a p.1) (Nat.mul bn diag)),
   Nat.mul l (Nat.add (Nat.mul a p.2) (Nat.mul bp diag)))
noncomputable def mk (D : RegDat) (k i j : Nat) (f : Fe → Bool) : Bool :=
  let diag := s3 1 1 1 (2*lane) (6*lane) (10*lane)
  let diag' := s3 1 1 1 (42*lane) (22*lane) (2*lane)
  if i=j then
    frcN (sh (slot 40 D.nu i) 80) fun a =>
    frcN (Nat.mul a diag) fun d => frcN (Nat.mul a diag') fun r => f ⟨i,j,k,(d,0),(r,0)⟩
  else
    forceS (dx D i j 0) fun x => forceS (dx D i j 1) fun y => forceS (dx D i j 2) fun z =>
    frcN (n2 x+n2 y+n2 z) fun norm =>
    frcN (Nat.mul norm (slot 40 D.bp k)) fun bp => frcN (Nat.mul norm (slot 40 D.bn k)) fun bn =>
    frcN (slot 48 D.l k) fun l => frcN (slot 40 D.a k) fun a =>
    forceS (prod (three x y z (2*lane) lane 0) (three x y z 0 (5*lane) (10*lane)) l a bp bn diag) fun d =>
    forceS (prod (three x y z (30*lane) (15*lane) 0) (three x y z (12*lane) (7*lane) (2*lane)) l a bp bn diag') fun r =>
    f ⟨i,j,k,d,r⟩
noncomputable def features (D : RegDat) (F : List Fe → Bool) : Bool :=
  pairs.foldr (fun ij (next : Nat → List Fe → Bool) s acc =>
    mk D s ij.1 ij.2 fun f => next (Nat.add s 1) (f::acc)) (fun _ l => F l.reverse) 0 []
noncomputable def visit (wf sel : Sg) (ls : List Fe) (k i j node start : Nat) (neg : Bool)
    (F : Nat → Bool) : Bool :=
  ls.foldr (fun t (next : Nat → Bool) row =>
    if t.id<k || (neg && t.id==k) then next row else
      let ni := t.i==t.j
      let other := if i=t.i then t.j else t.i
      let va := if ni then sel else
        (Nat.add sel.1 (block9 wf.2 other), Nat.add sel.2 (block9 wf.1 other))
      let dot := times va t.rev
      let sign := (i != t.i) != neg
      let mul := if t.id=k && i != j then 2 else 1
      frcN (Nat.mul mul (slot lane dot.1 44)) fun dp => frcN (Nat.mul mul (slot lane dot.2 44)) fun dn =>
      let v := if sign then (dn,dp) else (dp,dn)
      let z := if t.id=k then 2^66+32*2^60-231 else 2^66
      frcN ((sh z 200)+v.2+2^199-1) fun b =>
      Nat.ble v.1 b && frcN ((b-v.1) >>> 200) fun a =>
      Nat.blt a (2^67) && frcN (Nat.add row (sh a (82*t.id)) - sh (2^66) (82*t.id)) next
    ) F start
noncomputable def goRow (cols : List Nat) (stars : List (List Fe)) (off base : Nat) (s : Fe) (f : Nat → Bool) : Bool :=
  frcN (cols.getD s.i 0) fun x => frcN (if s.i=s.j then off else cols.getD s.j 0) fun y =>
  forceS (times (x,y) s.dir) fun wf =>
  forceS (block9 wf.1 s.i, block9 wf.2 s.i) fun v =>
  visit wf v (stars.getD s.i []) s.id s.i s.j s.i base false fun row =>
  if s.i=s.j then f row else
  forceS (block9 wf.1 s.j, block9 wf.2 s.j) fun u =>
  visit wf u (stars.getD s.j []) s.id s.j s.i s.j row true f
noncomputable def traceK (D : RegDat) (w : Nat) (f : Nat → Bool) : Bool :=
  Fast.strips w fun cols => features D fun fs =>
  let stars := (List.range 21).map fun p => fs.filter fun t => t.i==p || t.j==p
  frcN (sh ((ones (15*lane) 63)*(ones lane 3)) 42) fun off =>
  frcN (sh (ones 82 231) 66) fun base =>
  (fs.foldr (fun s (next : Nat → Bool) acc =>
    goRow cols stars off base s fun row => frcN (Nat.add acc (sh row (18942*s.id))) next) f) 0
noncomputable def mk9 (D : RegDat) (k i j : Nat) (f : Fe → Bool) : Bool :=
  let diag := s3 1 1 1 (2*lane) (6*lane) (10*lane)
  let diag' := s3 1 1 1 (8*lane) (4*lane) 0
  if i=j then
    frcN (sh (slot 40 D.nu i) 80) fun a =>
    frcN (Nat.mul a diag) fun d => frcN (Nat.mul a diag') fun r => f ⟨i,j,k,(d,0),(r,0)⟩
  else
    forceS (dx D i j 0) fun x => forceS (dx D i j 1) fun y => forceS (dx D i j 2) fun z =>
    frcN (n2 x+n2 y+n2 z) fun norm =>
    frcN (Nat.mul norm (slot 40 D.bp k)) fun bp => frcN (Nat.mul norm (slot 40 D.bn k)) fun bn =>
    frcN (slot 48 D.l k) fun l => frcN (slot 40 D.a k) fun a =>
    forceS (prod (three x y z (2*lane) lane 0) (three x y z 0 (5*lane) (10*lane)) l a bp bn diag) fun d =>
    forceS (prod (three x y z (6*lane) (3*lane) 0) (three x y z (2*lane) lane 0) l a bp bn diag') fun r =>
    f ⟨i,j,k,d,r⟩
noncomputable def features9 (D : RegDat) (F : List Fe → Bool) : Bool :=
  pairs.foldr (fun ij (next : Nat → List Fe → Bool) s acc =>
    mk9 D s ij.1 ij.2 fun f => next (Nat.add s 1) (f::acc)) (fun _ l => F l.reverse) 0 []
def mag (a b : Nat) : Nat := if Nat.ble b a then Nat.sub a b else Nat.sub b a
def biasedProduct (z a b c d : Nat) (flip : Bool) : Nat :=
  let r := Nat.mul (mag a b) (mag c d)
  if (Nat.blt a b != Nat.blt c d) != flip then Nat.sub z r else Nat.add z r
def gatherStage (k cap x : Nat) : Nat :=
  let lo := Nat.land x (Nat.mul (mask (lane*k)) (ones (10*k*lane) (cap/(2*k))))
  Nat.add lo (Nat.shiftRight (Nat.sub x lo) (4*k*lane))
noncomputable def gather9 (x : Nat) : Nat :=
  let v := Nat.land (Nat.shiftRight x (2*lane)) (Nat.mul (ones (5*lane) 189) (mask lane))
  gatherStage 128 256 (gatherStage 64 256 (gatherStage 32 256 (gatherStage 16 256
    (gatherStage 8 256 (gatherStage 4 256 (gatherStage 2 256 (gatherStage 1 256 v)))))))
def eid (i j : Nat) : Nat :=
  if i=j then 210+i else let a:=min i j; let b:=max i j; a*(41-a)/2+b-a-1
structure Group7 where
  p : Nat
  start : Nat
  vp : Nat
  vn : Nat
noncomputable def pack7 (a : Array Fe) (p start : Nat) (f : Group7 → Bool) : Bool :=
  ((List.range 7).foldr (fun j (next : Nat → Nat → Bool) x y =>
    match a[eid p (start+j)]? with
    | none => false
    | some t => next (x+sh t.rev.1 (63*lane*j)) (y+sh t.rev.2 (63*lane*j)))
    (fun x y => frcN x fun v => frcN y fun w => f ⟨p,start,v,w⟩)) 0 0
noncomputable def mkGroups (a : Array Fe) (F : Array Group7 → Bool) : Bool :=
  (List.range 63).foldr (fun k (next : Array Group7 → Bool) acc =>
    pack7 a (k/3) (7*(k%3)) fun v => next (acc.push v)) F #[]
noncomputable def adjust7 (s : Fe) (c : Group7) (z row : Nat) (f : Nat → Bool) : Bool :=
  (List.range 7).foldr (fun j (next : Nat → Bool) r =>
    let t := eid c.p (c.start+j)
    if Nat.blt t s.id then next r else
    frcN (slot lane z (8+72*j)) fun v =>
    let hi := Nat.shiftRight v 267
    Nat.beq hi (2^68) &&
    frcN (Nat.land (Nat.shiftRight v 200) (mask 67)) fun e =>
    -- The diagonal is accumulated once per incident vertex; guard both updates.
    let old := slot 82 r t
    let u := Nat.add old e
    Nat.ble (2^66) u && Nat.blt u (3*2^66) &&
    next (Nat.sub (Nat.add r (sh e (82*t))) (sh (2^66) (82*t))))
    f row
noncomputable def star7 (cs : Array Group7) (s : Fe) (p H z0 bias start : Nat)
    (flip : Bool) (f : Nat → Bool) : Bool :=
  frcN (slot (9*lane) H p) fun hp =>
  frcN (hp*(ones (9*lane) 7)) fun left =>
  ((List.range 3).foldr (fun k (next : Nat → Bool) row =>
    match cs[3*p+k]? with
    | none => false
    | some c =>
      let X := slot (63*lane) H k
      let right := if p/7=k then X+sh z0 (9*lane*(p%7))-sh hp (9*lane*(p%7)) else X
      frcN (biasedProduct bias left right c.vp c.vn (!flip)) fun z =>
        adjust7 s c z row next) f) start
noncomputable def grouped (D : RegDat) (w : Nat) (F : Nat → Bool) : Bool :=
  Fast.strips w fun cols => features9 D fun fs => mkGroups fs.toArray fun groups =>
  frcN (sh ((ones (15*lane) 63)*(ones lane 3)) 42) fun off =>
  frcN (sh (ones lane 945) 190) fun qbias =>
  frcN (sh (ones lane 9) 190) fun zero9 =>
  frcN ((2^335+2^266+2^199-1)*ones lane 449) fun bias =>
  frcN (sh (ones 82 231) 66) fun base =>
  fs.foldr (fun s (next : Nat → Bool) acc =>
    let x := cols.getD s.i 0
    let y := if s.i=s.j then off else cols.getD s.j 0
    frcN (gather9 (biasedProduct qbias x y s.dir.1 s.dir.2 false)) fun H =>
    let finish := fun row => frcN (acc+sh row (18942*s.id)) next
    star7 groups s s.i H zero9 bias (base+sh (32*2^60-231) (82*s.id)) false fun row =>
    if s.i=s.j then finish row else star7 groups s s.j H zero9 bias row true finish)
    F 0
structure Group3 where
  p : Nat
  start : Nat
  vp : Nat
  vn : Nat
noncomputable def pack3 (D : RegDat) (p start : Nat) (f : Group3 → Bool) : Bool :=
  ((List.range 3).foldr (fun j (next : Nat → Nat → Bool) x y =>
    let k := start+j
    mk9 D (eid p k) (min p k) (max p k) fun t =>
    next (x+sh t.rev.1 (27*lane*j)) (y+sh t.rev.2 (27*lane*j)))
    (fun x y => frcN (mag x y) fun v =>
      if Nat.ble y x then f ⟨p,start,v,0⟩ else f ⟨p,start,0,v⟩)) 0 0
noncomputable def directGroups (D : RegDat) (F : List Group3 → Bool) : Bool :=
  (List.range 147).foldr (fun k (next : List Group3 → Bool) acc =>
    pack3 D (k/7) (3*(k%7)) fun v => next (v::acc)) (fun l => F l.reverse) []
noncomputable def adjust3 (s : Fe) (c : Group3) (z row : Nat) (f : Nat → Bool) : Bool :=
  (List.range 3).foldr (fun j (next : Nat → Bool) r =>
    let t := eid c.p (c.start+j)
    if Nat.blt t s.id then next r else
    frcN (slot lane z (8+36*j)) fun v =>
    let hi := Nat.shiftRight v 267
    Nat.beq hi (2^68) &&
    frcN (Nat.land (Nat.shiftRight v 200) (mask 67)) fun e =>
    -- The diagonal is accumulated once per incident vertex; guard both updates.
    let old := slot 82 r t
    let u := Nat.add old e
    Nat.ble (2^66) u && Nat.blt u (3*2^66) &&
    next (Nat.sub (Nat.add r (sh e (82*t))) (sh (2^66) (82*t))))
    f row
noncomputable def star3 (cs : List Group3) (s : Fe) (p H z0 bias start : Nat)
    (flip : Bool) (f : Nat → Bool) : Bool :=
  frcN (slot (9*lane) H p) fun hp =>
  frcN (hp*(ones (9*lane) 3)) fun left =>
  ((List.range 7).foldr (fun k (next : Nat → Bool) row =>
    match cs[7*p+k]? with
    | none => false
    | some c =>
      let X := slot (27*lane) H k
      let right := if p/3=k then X+sh z0 (9*lane*(p%3))-sh hp (9*lane*(p%3)) else X
      frcN (biasedProduct bias left right c.vp c.vn (!flip)) fun z =>
        adjust3 s c z row next) f) start
noncomputable def group3 (D : RegDat) (w : Nat) (F : Nat → Bool) : Bool :=
  Fast.strips w fun cols => features9 D fun fs => directGroups D fun groups =>
  frcN (sh ((ones (15*lane) 63)*(ones lane 3)) 42) fun off =>
  frcN (sh (ones lane 945) 190) fun qbias =>
  frcN (sh (ones lane 9) 190) fun zero9 =>
  frcN ((2^335+2^266+2^199-1)*ones lane 89) fun bias =>
  frcN (sh (ones 82 231) 66) fun base =>
  fs.foldr (fun s (next : Nat → Bool) acc =>
    let x := cols.getD s.i 0
    let y := if s.i=s.j then off else cols.getD s.j 0
    frcN (gather9 (biasedProduct qbias x y s.dir.1 s.dir.2 false)) fun H =>
    let finish := fun row => frcN (acc+sh row (18942*s.id)) next
    star3 groups s s.i H zero9 bias (base+sh (32*2^60-231) (82*s.id)) false fun row =>
    if s.i=s.j then finish row else star3 groups s s.j H zero9 bias row true finish)
    F 0
noncomputable def block24 (m w : Nat) (F : Nat → Bool) : Bool :=
  widen 36 82 fun wm => widen 43 82 fun wi =>
  frcN (sh (ones 82 126) 66) fun blank => frcN (ones 82 63) fun on =>
  let go := fun k (next : Nat → Bool) acc =>
    let j := Nat.sub 63 k
    let v := Nat.land (Nat.shiftRight m (Nat.mul 36 (mh k k))) (mask (Nat.mul 36 j))
    let mrow := Nat.sub (Nat.add blank (sh (wm v) (Nat.add (Nat.mul 82 k) 31)))
      (Nat.add (sh (ones 82 j) (Nat.add (Nat.mul 82 k) 66)) (sh 1 (Nat.add (Nat.mul 82 (Nat.add 63 k)) 60)))
    let wr := Nat.add (sh on 66) (sh (wi (Nat.land (wrow w k) (mask 2709))) (Nat.add (Nat.mul 82 63) 24))
    frcN (Nat.add (Nat.add acc (sh mrow (Nat.mul 10332 k))) (sh wr (Nat.mul 10332 (Nat.add 63 k)))) next
  (List.range 63).foldr go F 0

noncomputable def first24 (m w : Nat) : Bool := symmetric w && block24 m w (pd (par 126))
noncomputable def groupPart (beg count : Nat) (D : RegDat) (w : Nat) (F : Nat → Bool) : Bool :=
  Fast.strips w fun cols => features9 D fun fs => directGroups D fun groups =>
  frcN (sh ((ones (15*lane) 63)*(ones lane 3)) 42) fun off =>
  frcN (sh (ones lane 945) 190) fun qbias =>
  frcN (sh (ones lane 9) 190) fun zero9 =>
  frcN ((2^335+2^266+2^199-1)*ones lane 89) fun bias =>
  frcN (sh (ones 82 231) 66) fun base =>
  ((fs.drop beg).take count).foldr (fun s (next : Nat → Bool) acc =>
    let x := cols.getD s.i 0
    let y := if s.i=s.j then off else cols.getD s.j 0
    frcN (gather9 (biasedProduct qbias x y s.dir.1 s.dir.2 false)) fun H =>
    let finish := fun row => frcN (acc+sh row (18942*s.id)) next
    star3 groups s s.i H zero9 bias (base+sh (32*2^60-231) (82*s.id)) false fun row =>
    if s.i=s.j then finish row else star3 groups s s.j H zero9 bias row true finish)
    F 0
end T21.Ref.Cell.K.Fast
