import T21.CellTargetRot
import T21.EndBall
namespace T21.Ref.Cell.Target
open Finset CAP Ref.Cert Glue
noncomputable section
def Enc (X : Nat) (U : Config) : Prop := ∀ (i : Label) (k : Fin 3),
    |2^34 * U i k - ((code X i k : ℝ) - 2^36)| ≤ 1

theorem enc_of_close {D : Dat} {U : Config} (h : ∀ i : Label, Close (xP D i) (U i)) : Enc D.x U := by
  intro i k
  have a := h i
  have e (j : ℕ) := Lift.End.dec_slot D.x j
  fin_cases k
  · change |2^34 * U i (0 : Fin 3) - ((slot 37 D.x (3*i.val+0) : ℝ) - 2^36)| ≤ 1
    simpa only [show (xP D i).x = dec 37 37 D.x (3*i.val+0) from rfl, e, code] using a.1
  · change |2^34 * U i (1 : Fin 3) - ((slot 37 D.x (3*i.val+1) : ℝ) - 2^36)| ≤ 1
    simpa only [show (xP D i).y = dec 37 37 D.x (3*i.val+1) from rfl, e, code] using a.2.1
  · change |2^34 * U i (2 : Fin 3) - ((slot 37 D.x (3*i.val+2) : ℝ) - 2^36)| ≤ 1
    simpa only [show (xP D i).z = dec 37 37 D.x (3*i.val+2) from rfl, e, code] using a.2.2

theorem rc_coord (C : ℕ) (i : Label) (k : Fin 3) :
    rc C i k = ((slot 22 C (3*i.val+k.val) : ℝ) - 2^21)/2^20 := by
  fin_cases k <;> rw [show (2:ℝ)^21 = 2097152 by norm_num] <;>
    simp [rc, zz, kk]

variable {z : Cert} {X C : Nat} {U : Config}
theorem component (h : imageK z X C = true) (enc : Enc X U) (i : Label) (k : Fin 3) :
    |2^34 * (iso (orth h) (U (permE h i)) k - rc C i k)| ≤ (z.err i k : ℝ) := by
  let D : ℝ := z.den
  let a (j : Fin 3) : ℝ := z.a k j
  let b (j : Fin 3) : ℝ := code X (z.pi i) j
  let v := U (permE h i)
  let c : ℝ := slot 22 C (3*i.val+k.val)
  let E : ℝ := z.err i k
  have hd : 0 < z.den := of_decide_eq_true (bt h).1
  have pos : 0 < D := by dsimp [D]; exact_mod_cast hd
  have bd (j : Fin 3) : |a j-D| ≤ D := by
    have e : z.a k j ≤ 2*z.den := of_decide_eq_true (bt (al_sound (al_sound (bt (bt h).2).1 k.isLt) j.isLt)).1
    have e' : a j ≤ 2*D := by dsimp [a,D]; exact_mod_cast e
    have e0 : 0 ≤ a j := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have small (j : Fin 3) : |(a j-D)*(2^34*v j - (b j-2^36))| ≤ D*1 := by
    rw [abs_mul]
    exact mul_le_mul (bd j) (enc (permE h i) j) (abs_nonneg _) pos.le
  have test := al_sound (al_sound (bt (bt (bt (bt h).2).2).2).1 i.isLt) k.isLt
  unfold cc at test
  obtain ⟨hl,hu⟩ := bt test
  have hl := of_decide_eq_true hl
  have hu := of_decide_eq_true hu
  unfold dp rows at hl hu
  obtain ⟨l0,u0⟩ := abs_le.mp (small 0)
  obtain ⟨l1,u1⟩ := abs_le.mp (small 1)
  obtain ⟨l2,u2⟩ := abs_le.mp (small 2)
  let L := a 0*b 0+a 1*b 1+a 2*b 2+3*D*2^36+D*2^35
  let H := D*(b 0+b 1+b 2)+2^36*(a 0+a 1+a 2)+D*2^14*c
  have hL : L + 3*D ≤ H+D*E := by dsimp [L,H,a,b,c,D,E]; exact_mod_cast hl
  have hH : H + 3*D ≤ L+D*E := by dsimp [L,H,a,b,c,D,E]; exact_mod_cast hu
  rw [iso_coord h, Fin.sum_univ_three, rc_coord, abs_le]
  change -E ≤ 2^34*(((a 0-D)/D*v 0+(a 1-D)/D*v 1+(a 2-D)/D*v 2)-(c-2^21)/2^20) ∧ _
  change _ ∧ 2^34*(((a 0-D)/D*v 0+(a 1-D)/D*v 1+(a 2-D)/D*v 2)-(c-2^21)/2^20) ≤ E
  dsimp only [L,H] at hL hH
  constructor <;> field_simp <;> linarith only [hL,hH,l0,l1,l2,u0,u1,u2]
end
end T21.Ref.Cell.Target
