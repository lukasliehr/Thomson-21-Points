import T21.OneOutT

/-! Checks of the tables of `T21/OneOutT.lean` in the kernel. -/
set_option Elab.async false
namespace T21.One.K
open T21.Face.K
theorem oo_ok : Nat.beq (Nat.mul 18446744073709551615 oo + 1) (Nat.pow 2 261824) = true := by decide +kernel
theorem oy_ok : allR (fun i => Nat.ble 4091 i || Nat.beq (lane oy i) (Nat.mul 380 i)) 12 0 = true := by decide +kernel
theorem ob_ok : rhsOK ob oq = true := by decide +kernel
theorem ob_small : allR (fun i => Nat.ble (lane ob i) 36028797018963968) 12 0 = true := by decide +kernel
theorem ov_small : (ot.vp ++ ot.vn).all (fun V => allR (fun i => Nat.ble (lane V i) 1073741824) 12 0) = true := by decide +kernel
theorem sz_ok : (List.cons oy (List.cons ob (ot.vp ++ ot.vn))).all (fun x => Nat.blt x (Nat.pow 2 261824)) = true := by decide +kernel
theorem col0 : colOK ov0p ov0n 0 = true := by decide +kernel
theorem col1 : colOK ov1p ov1n 1 = true := by decide +kernel
theorem col2 : colOK ov2p ov2n 2 = true := by decide +kernel
theorem col3 : colOK ov3p ov3n 3 = true := by decide +kernel
theorem col4 : colOK ov4p ov4n 4 = true := by decide +kernel
theorem col5 : colOK ov5p ov5n 5 = true := by decide +kernel
theorem col6 : colOK ov6p ov6n 6 = true := by decide +kernel
theorem col7 : colOK ov7p ov7n 7 = true := by decide +kernel
end T21.One.K
