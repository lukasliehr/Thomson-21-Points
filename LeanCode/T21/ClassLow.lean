import T21.ClassCover
import T21.EightAll
import T21.GenKBB
import T21.GenKBF
import T21.GenKB03
import T21.GenKB04
import T21.GenKB13
import T21.GenKB14
import T21.GenKB23
import T21.GenKB24
import T21.GenKB33
import T21.GenKB34
import T21.GenKB43
import T21.GenKB44
import T21.GenKB50
import T21.GenKB51
import T21.GenKB52
import T21.GenKB53
import T21.GenKB54

/-! # The class certificates: every class outside of the searched ones is excluded -/
namespace T21
open T21.Gen T21.Cls

theorem sub {P Q : ℕ → ℕ → Prop} (H : Shut P) (h : ∀ x y, Q x y → P x y) : Shut Q := fun Y hY A le q => H Y hY A le (h _ _ q)

theorem low (h07 : Known) : ∀ r ∈ rects7, Shut (Rect7 r) := by
  unfold rects7
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨sub (GenKBB.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKBF.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB03.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB04.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB13.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB14.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB23.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB24.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB33.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB34.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB43.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB44.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB50.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB51.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB52.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB53.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega, 
    sub (GenKB54.shut h07) fun x y h => by unfold Rect7 at h; dsimp only at h; omega⟩

/-- **All class certificates hold.** -/
theorem certs (h07 : Known) : Certs := ⟨C8.Nine.top h07, C8.two h07, C8.one h07, low h07⟩
end T21
#print axioms T21.certs
