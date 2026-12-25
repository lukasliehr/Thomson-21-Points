import T21.UValidK
import T21.CellStep
set_option maxRecDepth 100000
namespace T21.Ref.Cell.K.UTrace
open CAP Finset
theorem al_intro {f : Nat → Bool} {n : Nat} (h : ∀ i<n, f i=true) : al f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

theorem rev_eq {D : RegDat} {t u v : Nat} (h : T.loc t = (u,v)) : revI D t u v = T.reverseF D t := by
  simp [revI,packRevU_eq,packRev,T.reverseF,T.af,h]
theorem pack_congr (n w : Nat) (f g : Nat → Nat) (h : ∀ j<n, f j = g j) : packN n w f = packN n w g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change packN n w f + sh (f n) (n*w) = packN n w g + sh (g n) (n*w)
    rw [h n (by omega),ih (fun j hj => h j (by omega))]
theorem column_eq (w r : Nat) : columnI w r = T.column w r := by
  unfold columnI T.column
  simp only [frcN_eq]
  apply pack_congr;intro j hj
  unfold T.wpv
  rw [slot_eq 2752]
  have e := slot_mod 43 (w/2^(2752*r)) 64 j (by omega)
  rw [show 43*64=2752 from rfl] at e
  rw [e,show 2752*r=43*(64*r) by omega, slot_div]
theorem whole_eq {D : RegDat} {w s i j a : Nat} (h : T.loc s = (i,j)) : wholeI D w s i j a = T.whole D w s a := by
  simp [wholeI,T.whole,T.col,T.af,h,frcN_eq,column_eq]
theorem gap_read {q k n v : Nat} (h : gap q (82*k) (mask (82*n)) v = true) {z : Nat} (hz : z<n) :
    slot 82 q (k+z) = slot 82 v z := by
  have h := Nat.eq_of_beq_eq_true h
  have e : (q / 2^(82*k)) % 2^(82*n) = v := by
    change (q >>> (82*k)) &&& mask (82*n) = v at h
    rwa [mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h
  rw [← slot_div, ← slot_mod _ _ n _ hz,e]
theorem near0 {s t : Nat} (h : s≠t) : T.near T.zero s t (2^66) = true := by
  simp only [T.near,T.zero,if_neg h]; decide +kernel

theorem scan_sound (D : RegDat) {s i j : Nat} (loc : T.loc s = (i,j)) (x y z : V) (q : Nat) (l : List Item) :
    ∀ k, valid s i j l k=true → scan D s x y z q l=true →
    ∀ t, k≤t → t<231 → T.near (T.bind x y z D s t) s t (slot 82 q t)=true := by
  induction l with
  | nil =>
    intro k hv hs t ht hl
    have e : k=231 := by simpa [valid] using hv
    omega
  | cons it l ih =>
    intro k hv hs t ht hl
    cases it with
    | run n off m v =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
      obtain ⟨⟨⟨rfl,rfl⟩,all⟩,tail⟩ := hv
      obtain ⟨one,rest⟩ := bt hs
      by_cases c : k+n≤t
      · exact ih _ tail rest t c hl
      · have hz : t-k<n := by omega
        have ok := al_sound all hz
        have et : k+(t-k)=t := by omega
        simp only [gapOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,et,incAt] at ok
        rw [T.bind,loc,if_pos ok.1.2]
        rcases Bool.or_eq_true_iff.mp one with quick | slow
        · rw [← et,gap_read quick hz,et,ok.2];exact near0 ok.1.1
        · have u := al_sound slow hz
          simpa [et] using u
    | hit a u v p n =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hv
      obtain ⟨⟨⟨⟨rfl,lt⟩,inc⟩,hn⟩,tail⟩ := hv
      obtain ⟨one,rest⟩ := bt hs
      by_cases e : t=a
      · subst t
        have hn' : ¬ (p=0 ∧ n=0) := by omega
        simpa [T.bind,loc,lt,inc,hn',dotI,nz,rev_eq lt] using one
      · exact ih _ tail rest _ (by omega) hl
theorem valid_end {s i j} {l : List Item} {k} (h : valid s i j l k=true) : k≤231 := by
  induction l generalizing k with
  | nil => simpa [valid] using le_of_eq (show k=231 by simpa [valid] using h)
  | cons a l ih =>
    cases a with
    | run n o m v => have e := ih (bt h).2;omega
    | hit t a b p n => have e := ih (bt h).2;omega

theorem scan_complete (D : RegDat) {s i j : Nat} (loc : T.loc s = (i,j)) (x y z : V) (q : Nat) (l : List Item) :
    ∀ k, valid s i j l k=true → k≤231 →
    (∀ t,k≤t → t<231 → T.near (T.bind x y z D s t) s t (slot 82 q t)=true) →
    scan D s x y z q l=true := by
  induction l with
  | nil => intros;rfl
  | cons it l ih =>
    intro k hv hk hold
    cases it with
    | run n off m v =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
      obtain ⟨⟨⟨rfl,rfl⟩,all⟩,tail⟩ := hv
      have last : k+n ≤ 231 := valid_end tail
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply Bool.or_eq_true_iff.mpr;right;apply al_intro
        intro j hj
        have hh := al_sound all hj
        simp only [gapOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,incAt] at hh
        have v := hold (k+j) (by omega) (by omega)
        rw [T.bind,loc,if_pos hh.1.2] at v
        simpa using v
      · exact ih _ tail last (fun t h h' => hold t (by omega) h')
    | hit a u v p n =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hv
      obtain ⟨⟨⟨⟨rfl,lt⟩,inc⟩,hn⟩,tail⟩ := hv
      have last : a+1≤231 := valid_end tail
      apply Bool.and_eq_true_iff.mpr
      constructor
      · have hn' : ¬(p=0 ∧ n=0) := by omega
        have h := hold a (by omega) (by omega)
        simpa [T.bind,loc,lt,inc,hn',dotI,nz,rev_eq lt] using h
      · exact ih _ tail last (fun t h h' => hold t (by omega) h')

theorem row_eq (D : RegDat) (A : T.ProofData) {s i j : Nat} (loc : T.loc s=(i,j))
    (l : List Item) (hv : valid s i j l s=true) :
    withRow D A s i j (fun x y z q => scan D s x y z q l) = T.rowOK D A s := by
  unfold withRow T.rowOK
  simp only [forceS,frcN_eq,whole_eq loc]
  generalize T.whole D A.W s 0 = a
  generalize T.whole D A.W s 1 = b
  generalize T.whole D A.W s 2 = c
  let q := slot 18942 A.Q s
  have read (t : Nat) (ht : t<231) : slot 82 q t = slot 82 (Nat.shiftRight A.Q (18942*s)) t := by
    dsimp [q];rw [slot_eq 18942,Nat.shiftRight_eq_div_pow];exact slot_mod 82 _ 231 t ht
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h;apply al_intro;intro k hk
    rw [← read _ (by omega)]
    exact scan_sound _ loc _ _ _ _ _ _ hv h _ (by omega) (by omega)
  · intro h;apply scan_complete _ loc _ _ _ _ _ _ hv (valid_end hv)
    intro t ht h'
    have a := al_sound h (show t-s<231-s by omega)
    rw [read _ h']
    simpa [show s+(t-s)=t by omega] using a
end T21.Ref.Cell.K.UTrace
