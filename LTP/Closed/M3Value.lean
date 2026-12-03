module

public import LTP.Closed.BatcherC
public import LTP.Closed.M3

@[expose] public section

/-!
# `M(3, n)` for every `n ≥ 8`

The theorem `M3_value` is copied from `LTP/Closed/Values.lean` of the Lean record, which also states `M(2, n)` and
`M(4, n)` (the latter through compiled checks).
-/

namespace LTP.Closed

/-- `M(3, n) = ⌈(7n+3)/4⌉` for every `n ≥ 8`, also for general merging networks. -/
theorem M3_value (n : Nat) (hn : 8 ≤ n) : MinMergeGen 3 n ((7 * n + 6) / 4) :=
  minMerge_iff_gen.mp ⟨M3.M3_lower n hn, by rw [← C_three (by omega)]; exact upper 3 n⟩

end LTP.Closed
