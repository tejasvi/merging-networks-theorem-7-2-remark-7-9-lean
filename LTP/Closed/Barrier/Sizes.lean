module

public import LTP.Closed.BatcherC

@[expose] public section

/-!
# Batcher's sizes C(m, n) for m = 4, ..., 7 as expressions in floor divisions

From the recursion `C_rec` and the closed forms `C_two`, `C_three`. With these, `omega` decides the comparisons of
C(m, n) with linear bounds on each residue class of n.
-/

namespace LTP.Closed.Barrier

open LTP.Closed

theorem C_four_div {n : Nat} (hn : 1 ≤ n) :
    C 4 n = (3 * ((n + 1) / 2) + 1) / 2 + (3 * (n / 2) + 1) / 2 + (n + 3) / 2 := by
  rw [C_rec (by omega) hn (by omega)]
  simp only [show (4 + 1) / 2 = 2 from rfl]
  rw [C_two, C_two]
  omega

theorem C_five_div {n : Nat} (hn : 1 ≤ n) :
    C 5 n = (7 * ((n + 1) / 2) + 6) / 4 + (3 * (n / 2) + 1) / 2 + (n + 4) / 2 := by
  rw [C_rec (by omega) hn (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_six_div {n : Nat} (hn : 2 ≤ n) :
    C 6 n = (7 * ((n + 1) / 2) + 6) / 4 + (7 * (n / 2) + 6) / 4 + (n + 5) / 2 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (6 + 1) / 2 = 3 from rfl]
  rw [C_three (by omega), C_three (by omega)]
  omega

theorem C_seven_div {n : Nat} (hn : 2 ≤ n) :
    C 7 n = ((3 * (((n + 1) / 2 + 1) / 2) + 1) / 2 + (3 * ((n + 1) / 2 / 2) + 1) / 2 + ((n + 1) / 2 + 3) / 2) +
      (7 * (n / 2) + 6) / 4 + (n + 6) / 2 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (7 + 1) / 2 = 4 from rfl, show (7 : Nat) / 2 = 3 from rfl]
  rw [C_four_div (by omega), C_three (by omega)]
  omega

theorem C_six_25 : C 6 25 = 61 := by
  have := C_six_div (n := 25) (by omega)
  omega

theorem C_seven_25 : C 7 25 = 65 := by
  have := C_seven_div (n := 25) (by omega)
  omega

end LTP.Closed.Barrier
