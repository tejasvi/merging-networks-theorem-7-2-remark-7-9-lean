module

public import LTP.Closed.Barrier.Fixed
public import LTP.Closed.Barrier.Classes

@[expose] public section

/-!
# Remark 7.9: the limits of the parity type

A potential of a type is a typed potential (`Typed`, LTP/Closed/Typed.lean, the framework of Theorems 7.6-7.8) whose
features are those of the type: for the parity type of M(m, n), the order relations `t_{k+1} < t_k` (k < m), `0 < t_m`,
`t_0 < n + 1` and the residues of `t_0, ..., t_m` mod 2 (`paritySpec`, as in TYPES6.md and TYPES7.md; the potentials of
Theorems 7.6-7.8 have exactly these features); for the mixed type with MASK = 65 (m = 6), the same features with
residues mod 4, where only the residues of `t_0` and `t_6` count mod 4 and the others count mod 2 (`mixedPot`). The
weight `W` is an arbitrary function of the features. As in Definition 3.1, the potential has weight 0 on the empty
staircase (n+1, ..., n+1) and on the full one (0, ..., 0). Feasibility is the condition of the disjoint soundness
theorem (`CondDisjoint`: defect at most `den` on every incomparable pair with disjoint carried steps), and `phi` is Φ.

Fixed n (`fix_A6`, `fix_A6_mix`, `fix_A7`): a potential of the type that is feasible at n = 25 has `Φ_25 ≤ bound`.
All n (`all_A5_r0`, `all_A5_r1`, `all_A6_r0`, `all_A6_r1`, `all_A6_mix_r2`, `all_A7_r1`): a potential of the type that
is feasible at every n of the class and has slope `c` there (read off Φ at two sizes of the class; by Lemma 3.6 (ii),
`phi_step`, Φ is affine on the class from n = m on) has `Φ_n ≤ c n + bound` for every n ≥ m of the class.

Each certificate has its own module (`Barrier/FixA6.lean`, ...; collected in `Barrier/Fixed.lean` and
`Barrier/Classes.lean`), with its data generated from the supplement's files (`Barrier/DFixA6.lean`, ...). The module
checks the witness pairs (`wits_ok`) and the certificate identity on the features (`identity`), both by
`decide +kernel`, proves the bound and derives its corollary for `den > 0` (`cor_fix_A6`, ..., `cor_A7_r1`). At n = 25
the corollaries are `Φ_25 ≤ 60 den` for m = 6 (both types) and `Φ_25 ≤ 64 den` for m = 7, where C(6, 25) = 61 and
C(7, 25) = 65 (`C_six_25`, `C_seven_25`). For all n they are `Φ_n ≤ (C(m, n) - 1) den` for n ≥ m in the residue
classes mod 8 that Remark 7.9 names (m = 5: n ≡ 3 and n ≡ 2, 4; m = 6: n ≡ 1, 3, 5 and n ≡ 2, 4; m = 6 mixed: n ≡ 1,
5; m = 7: n ≡ 0, 2, 4, 6). A bound from the disjoint soundness theorem reaches C(m, n) only if Φ_n > (C(m, n) - 1) den.
So at these n no potential of the type that is feasible on the class with the slope of C(m, n) proves
M(m, n) = C(m, n), and no potential of the type that is feasible at n = 25 proves M(6, 25) = 61 or M(7, 25) = 65. A
potential with a smaller slope can still reach C(m, n) at single values of n, as in Theorem 7.8.
-/
