import T21.CellRegBase
import T21.CellRegTraceK
namespace T21.Ref.Cell.Region.Packed
open CAP Finset K
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
local notation "wid" => K.lane
theorem nadd (a b : ℕ) : Nat.add a b = a+b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a*b := rfl
def represents (n : ℕ) (x : Sg) (f : ℕ → Sg) : Prop :=
  x.1 = packSum wid n (fun i => (f i).1) ∧ x.2 = packSum wid n (fun i => (f i).2)
def cap (x : Sg) (e : ℕ) : Prop := x.1 < 2^e ∧ x.2 < 2^e
def value (x : Sg) : ℝ := (x.1:ℝ)-(x.2:ℝ)
@[simp] theorem value_add (x y : Sg) : value (pls x y) = value x+value y := by simp [value,pls];ring
@[simp] theorem value_times (x y : Sg) : value (times x y) = value x*value y := by simp [value,times];ring
@[simp] theorem value_sw (x : Sg) : value (sw x) = -value x := by simp [sw,value]
@[simp] theorem value_sc (n : ℕ) (x : Sg) : value (sc n x) = n*value x := by simp [sc,value];ring
@[simp] theorem value_red (a b : ℕ) : value (red a b) = (a:ℝ)-b := by
  by_cases h : a≤b
  · simp [value,red,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
  · have h' := le_of_not_ge h
    simp [value,red,Nat.sub_eq_zero_of_le h',Nat.cast_sub h']
theorem rep_add {n : ℕ} {x y : Sg} {f g : ℕ → Sg} (hx : represents n x f) (hy : represents n y g) :
    represents n (pls x y) (fun i => pls (f i) (g i)) := by
  rcases hx with ⟨h1,h2⟩;rcases hy with ⟨h3,h4⟩
  simp [represents,pls,h1,h2,h3,h4,packSum,add_mul,sum_add_distrib]
theorem rep_times {n : ℕ} {x : Sg} {f : ℕ → Sg} (hx : represents n x f) (y : Sg) :
    represents n (times x y) (fun i => times (f i) y) := by
  rcases hx with ⟨a,b⟩
  simp only [represents,times,nadd,nmul,a,b,packSum,sum_mul,add_mul,sum_add_distrib,mul_right_comm,true_and]

def cval (w s b i : ℕ) : Sg :=
  (T.wpv w (3*(T.loc s).1+b) i, if (T.loc s).1=(T.loc s).2 then 2^42 else T.wpv w (3*(T.loc s).2+b) i)
noncomputable def hval (D : RegDat) (w s a i : ℕ) : Sg :=
  T.sum3 fun b => times (cval w s b i) (T.af D s b a)
theorem rep_col (w s b : ℕ) : represents 63 (T.col w s b) (cval w s b) := by
  simp only [represents,T.col,T.column,cval,PB.packN_eq]
  constructor
  · trivial
  · split_ifs
    · change (ones wid 63 <<< 42) = _
      rw [Nat.shiftLeft_eq, ones_eq _ _ (by decide)]
      simp only [packSum,one_mul,sum_mul];exact sum_congr rfl fun _ _ => by ring
    · rfl
theorem rep_whole (D : RegDat) (w s a : ℕ) : represents 63 (T.whole D w s a) (hval D w s a) :=
  rep_add (rep_times (rep_col _ _ _) _) (rep_add (rep_times (rep_col _ _ _) _) (rep_times (rep_col _ _ _) _))

theorem sc_cap {x : Sg} {n a b : ℕ} (hx : cap x a) (hn : n<2^b) : cap (sc n x) (b+a) := by
  simp only [cap,sc,pow_add]
  exact ⟨Nat.mul_lt_mul_of_lt_of_le hn hx.1.le (by positivity),Nat.mul_lt_mul_of_lt_of_le hn hx.2.le (by positivity)⟩
theorem sum_cap {x y : Sg} {a : ℕ} (hx : cap x a) (hy : cap y a) : cap (pls x y) (a+1) := by
  simp only [cap,pls,pow_succ,nadd];rcases hx with ⟨h1,h2⟩;rcases hy with ⟨h3,h4⟩;constructor <;> omega
theorem cap_mono {x : Sg} {a b : ℕ} (h : cap x a) (le : a≤b) : cap x b :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) le),h.2.trans_le (Nat.pow_le_pow_right (by decide) le)⟩
theorem mul_cap {x y : Sg} {a b : ℕ} (hx : cap x a) (hy : cap y b) : cap (times x y) (a+b+1) := by
  have step : ∀ {u v : ℕ}, u<2^a → v<2^b → u*v <2^(a+b) := by
    intro u v hu hv
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv.le) (Nat.mul_lt_mul_of_pos_right hu (by positivity))
  have h1:=step hx.1 hy.1;have h2:=step hx.2 hy.2
  have h3:=step hx.1 hy.2;have h4:=step hx.2 hy.1
  simp only [cap,times,pow_succ,nmul,nadd];constructor <;> omega
theorem red_cap {a b m : ℕ} (x : a<2^m) (y : b<2^m) : cap (red a b) m :=
  ⟨(Nat.sub_le ..).trans_lt x,(Nat.sub_le ..).trans_lt y⟩
theorem dx_cap (D : RegDat) (i j a : ℕ) : cap (dx D i j a) 22 :=
  red_cap (slot_lt _ _ _) (slot_lt _ _ _)
theorem dx_sq (D : RegDat) (i j a : ℕ) : n2 (dx D i j a) < 2^46 := by
  obtain ⟨h1,h2⟩ := dx_cap D i j a
  have u : (dx D i j a).1 + (dx D i j a).2 < 2^23 := by omega
  unfold n2
  nlinarith only [Nat.mul_self_lt_mul_self u]
theorem af_cap (D : RegDat) (s a b : ℕ) : cap (T.af D s a b) 140 := by
  let i := (T.loc s).1
  let j := (T.loc s).2
  change cap (coefficient D s i j a b) 140
  by_cases hij : i=j
  · have h := slot_lt 40 D.nu i
    by_cases eq : a=b
    · simp only [coefficient,if_pos hij,if_pos eq,cap]
      constructor
      · change (slot 40 D.nu i <<< 80) < 2^140
        rw [Nat.shiftLeft_eq];omega
      · decide
    · simp only [coefficient,if_pos hij,if_neg eq,cap];decide
  · simp only [coefficient,if_neg hij]
    have v := sc_cap (mul_cap (dx_cap D i j a) (dx_cap D i j b)) (slot_lt 40 D.a s)
    have norm : sm (fun p => n2 (dx D i j p)) 3 < 2^48 := by
      have h0:=dx_sq D i j 0;have h1:=dx_sq D i j 1;have h2:=dx_sq D i j 2
      change (0+n2 (dx D i j 0)+n2 (dx D i j 1)+n2 (dx D i j 2)) < _
      omega
    have nn : (if a=b then sm (fun p => n2 (dx D i j p)) 3 else 0) < 2^48 := by split <;> first | assumption | decide
    have ab : cap (slot 40 D.bn s,slot 40 D.bp s) 40 := ⟨slot_lt ..,slot_lt ..⟩
    have w := sc_cap ab nn
    have h := sum_cap (cap_mono v (by decide : 40+(22+22+1)≤88)) w
    exact cap_mono (sc_cap (red_cap h.1 h.2) (slot_lt 48 D.l s)) (by decide : 48+(88+1)≤140)

theorem cval_cap (w s b i : ℕ) : cap (cval w s b i) 43 := by
  constructor
  · exact slot_lt 43 _ _
  · unfold cval;simp only
    split <;> first | decide | exact slot_lt 43 _ _
theorem hval_cap (D : RegDat) (w s a i : ℕ) : cap (hval D w s a i) 186 := by
  have h (b) := mul_cap (cval_cap w s b i) (af_cap D s b a)
  exact sum_cap (cap_mono (h 0) (by decide : 43+140+1≤185)) (sum_cap (h 1) (h 2))

theorem subslot (n k z i j : ℕ) (hj : j<k) :
    slot n (slot (k*n) z i) j = slot n z (k*i+j) := by
  rw [slot_eq (k*n),Nat.mul_comm k n,slot_mod _ _ _ _ hj,
    Nat.mul_assoc,slot_div]
theorem part_rep {x : Sg} {f : ℕ → Sg} (h : represents 63 x f) {i : ℕ} (hi : i<21)
    (hb : ∀ j<63,cap (f j) wid) :
    represents 3 (T.part x i) (fun j => f (3*i+j)) := by
  have one (z : ℕ) (g : ℕ → ℕ) (e : z=packSum wid 63 g) (hg : ∀ j<63,g j<2^wid) :
      slot (3*wid) z i=packSum wid 3 (fun j => g (3*i+j)) := by
    rw [← packSum_slot wid 3 (slot (3*wid) z i) (by rw [Nat.mul_comm wid 3]; exact slot_lt ..)]
    apply packSum_congr
    intro j hj;rw [subslot _ _ _ _ _ hj,e,slot_packSum _ _ _ hg _ (by omega)]
  change _ ∧ _
  exact ⟨one x.1 (fun j => (f j).1) h.1 (fun j h => (hb j h).1),one x.2 (fun j => (f j).2) h.2 (fun j h => (hb j h).2)⟩
def diff (f : ℕ → Sg) (i j k : ℕ) : Sg := if i=j then f (3*i+k) else pls (f (3*i+k)) (sw (f (3*j+k)))
theorem apart_rep {x : Sg} {f : ℕ → Sg} (h : represents 63 x f) {i j : ℕ} (hi : i<21) (hj : j<21)
    (hb : ∀ j<63,cap (f j) wid) : represents 3 (T.apart x i j) (diff f i j) := by
  by_cases e : i=j
  · subst j
    have he : diff f i i = fun k => f (3*i+k) := funext fun k => if_pos rfl
    rw [he,T.apart,if_pos rfl]
    exact part_rep h hi hb
  · have he : diff f i j = fun k => pls (f (3*i+k)) (sw (f (3*j+k))) := funext fun k => if_neg e
    rw [he,T.apart,if_neg e]
    have hr := part_rep h hj hb
    have hs : represents 3 (sw (T.part x j)) (fun k => sw (f (3*j+k))) := ⟨hr.2,hr.1⟩
    exact rep_add (part_rep h hi hb) hs
end T21.Ref.Cell.Region.Packed
