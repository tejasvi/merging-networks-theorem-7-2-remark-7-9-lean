# Lead-pattern potentials and exact values of merging networks: Theorem 7.2 and the certificate bounds of Remark 7.9, in Lean

This repository contains Lean 4 proofs, using only Lean's core library, of Theorem 7.2 and of the bounds from the nine
certificates of Remark 7.9 of the paper *Lead-pattern potentials and exact values of merging networks*, version 5
([doi:10.5281/zenodo.23756850](https://doi.org/10.5281/zenodo.23756850); concept DOI of all versions
[10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). Theorem 7.1 (its part on network size) and Theorem
7.3 of the paper are formalized in the companion repository
[tejasvi/merging-networks-theorems-7-1-7-3-lean](https://github.com/tejasvi/merging-networks-theorems-7-1-7-3-lean)
(Palomar entry PALOMAR-2026-12-03-000105), which uses the same definitions of merging networks as this repository.

A comparator network on the lines `0, …, a + b − 1` merges `(a, b)` if it sorts every input whose first `a` entries and
whose last `b` entries are each nondecreasing; `M(a, b)` is the least number of comparators of such a network, and
Batcher's odd-even merge has `C(a, b)` comparators. By the paper's account (its footnote 1), Aigner and Schwarzkopf
proved `M(3, n) = ⌈(7n + 3)/4⌉` for `n ≡ 0, 1, 3 (mod 4)` in 1995, and Amano and Maruoka proved the case `n ≡ 2` in
2003.

The paper's lower bounds come from lead-pattern potentials. For `M(m, n)`, the lines of a network carry staircases,
lists `t_0 ≥ t_1 ≥ … ≥ t_m` of numbers at most `n + 1`. A potential gives each staircase a weight, and `Φ_n` is the
total weight of the outputs of a merging network minus that of its inputs. The potential is feasible at `n`, with
denominator `den`, if its defect `w(pmin f g) + w(pmax f g) − w(f) − w(g)` is at most `den` on every incomparable pair
of staircases without a common carried step. If `den > 0`, a feasible potential gives `M(m, n) ≥ Φ_n/den` (the paper's
Theorem 3.2 with Lemma 3.3). This feasibility is the condition that Lemma 3.3 justifies, which Section 7 uses for
Theorems 7.4 and 7.6–7.8 and the odd case of Theorem 7.1 (the check of Theorem 7.2 covers all incomparable pairs); it is
weaker than the condition of Definition 3.1, on all incomparable pairs, so the bounds below also cover the potentials of
these types that satisfy Definition 3.1.

Remark 7.9 concerns the potentials of the parity type, whose weights depend only on the order relations `t_{k+1} < t_k`,
`0 < t_m`, `t_0 < n + 1` and the parities of `t_0, …, t_m`. The remark's certificates bound `Φ_n` for the potentials of
this type (for `m = 6` also for those of the mixed type, which records `t_0` and `t_6` mod 4) with weight 0 on the empty
and the full staircase, as in Definition 3.1: at `n = 25`, for `m = 6` and `m = 7`, for those feasible at `n = 25`; and
on classes of `n`, for `m = 5`, 6 and 7, for those that are feasible at every `n` of the class and whose `Φ` has the
slope `c_m · den` of `C(m, n) · den`. At the sizes `n ≥ m` named in the remark for these bounds, the bounds show that no
such potential proves `M(m, n) = C(m, n)`.

The compared theorems are:

- **Theorem 7.2** (`LTP.Closed.M3.M3_lower`). For every `n ≥ 8`, every standard network that merges `(3, n)` has at
  least `⌈(7n + 3)/4⌉` comparators (`⌈(7n + 3)/4⌉` is `(7n + 6)/4` in natural-number division). Since
  `C(3, n) = ⌈(7n + 3)/4⌉`, the paper derives the formula `M(3, n) = ⌈(7n + 3)/4⌉` for `n ≥ 8` from Theorem 7.2;
  `LTP.Closed.M3_value` states this formula for general networks; its proof combines `M3_lower` and Batcher's network
  with the reduction of Section 9 (`LTP.minMerge_iff_gen`, which is compared in the companion repository). The paper
  presents its proof of this formula as a new proof that treats all residues of `n` at once.
- **Remark 7.9, at `n = 25`** (`LTP.Closed.Barrier.fix_A6`, `fix_A6_mix`, `fix_A7` and their corollaries `cor_fix_A6`,
  `cor_fix_A6_mix`, `cor_fix_A7`). If a potential of the parity type, normalized as above, is feasible at `n = 25`, then
  `18 Φ_25 ≤ 1073 den` for `m = 6` and `38 Φ_25 ≤ 2409 den` for `m = 7`; for `m = 6` the certificate
  `dualfixmix_A6_m65_n25.tsv` gives the same bound for the mixed type, which records the residues of `t_0` and `t_6` mod
  4 instead of their parities (the remark says that its conclusion stays true for this type). So for `den > 0`,
  `Φ_25 ≤ 60 den` for `m = 6` and `Φ_25 ≤ 64 den` for `m = 7`, while `C(6, 25) = 61` and `C(7, 25) = 65` (not compared).
- **Remark 7.9, for all `n` of a class** (`LTP.Closed.Barrier.all_A5_r0`, …, `all_A7_r1` and their corollaries
  `cor_A5_r0`, …, `cor_A7_r1`). If a potential of the type in the table, normalized as above, is feasible at every `n`
  of the class (also below `m`) and satisfies `Φ_{n₂} − Φ_{n₁} = c_m (n₂ − n₁) den` for the first two sizes
  `m ≤ n₁ < n₂` of the class, where `c_m` is the slope of `C(m, n)`, then `Φ_n ≤ (c_m n + b) den` for every `n ≥ m` of
  the class; so for `den > 0`, `Φ_n ≤ (C(m, n) − 1) den` at the residues of `n` mod 8 in the last column:

  | theorems | `m` | type | class of `n` | `c_m` (`n₁`, `n₂`) | bound for `n ≥ m` in the class | `Φ_n ≤ (C(m, n) − 1) den` for `n ≥ m` with |
  |---|---|---|---|---|---|---|
  | `all_A5_r0`, `cor_A5_r0` | 5 | parity | odd | 17/8 (`n` = 5, 7) | `8 Φ_n ≤ (17n + 19) den` | `n ≡ 3 (mod 8)` |
  | `all_A5_r1`, `cor_A5_r1` | 5 | parity | even | 17/8 (`n` = 6, 8) | `8 Φ_n ≤ (17n + 20) den` | `n ≡ 2, 4` |
  | `all_A6_r0`, `cor_A6_r0` | 6 | parity | odd | 9/4 (`n` = 7, 9) | `36 Φ_n ≤ (81n + 121) den` | `n ≡ 1, 3, 5` |
  | `all_A6_r1`, `cor_A6_r1` | 6 | parity | even | 9/4 (`n` = 6, 8) | `20 Φ_n ≤ (45n + 66) den` | `n ≡ 2, 4` |
  | `all_A6_mix_r2`, `cor_A6_mix_r2` | 6 | mixed | `n ≡ 1 (mod 4)` | 9/4 (`n` = 9, 13) | `36 Φ_n ≤ (81n + 121) den` | `n ≡ 1, 5` |
  | `all_A7_r1`, `cor_A7_r1` | 7 | parity | even | 19/8 (`n` = 8, 10) | `8 Φ_n ≤ (19n + 32) den` | `n ≡ 0, 2, 4, 6` |

  The bounds in the table are the paper's bounds `b ≤ 19/8`, `5/2`, `121/36`, `33/10`, `121/36` and `4`. The remark's
  other statements are not formalized here, among them the statement that every feasible potential has slope at most
  `c_m` and the bound `b ≤ 35/8` for `m = 7` and odd `n`, which comes from `Φ_n ≤ C(7, n)` at `n ≡ 7 (mod 8)`.

The statements of Theorem 7.2 carry no hypotheses beyond the paper's. The statements of Remark 7.9 take the weight `W`
(a function of the features) and the denominator `den` as arbitrary integers; this covers potentials with rational
weights (the paper's Table 4 speaks of rational weights), while real weights are not covered. The statements state its
assumptions as hypotheses: weight 0 on the empty staircase `(n + 1, …, n + 1)` and on the full one `(0, …, 0)` (the
paper's Definition 3.1), at `n = 25` or at the first size `n ≥ m` of the class; feasibility at the sizes named above
(for the bounds on classes, at every `n` of the class, also at `n < m`, where the affine form of `Φ_n` does not apply);
and, for the bounds on classes, the growth of `Φ` by `c_m · den` per unit of `n` between the first two sizes `n ≥ m` of
the class (stated without division, so `den = 0` is allowed). The Lean record proves further results by the kernel
alone, among them Theorems 7.1 and 7.3 of the companion repository; the paper's other results are not compared here. The
repository contains, as auxiliary lemmas of the imported modules, versions of Lemmas 3.3 and 3.6 and of the inequality
in the proof of Theorem 3.2; they are not compared. Lean's kernel checks the proofs, which use only Lean's three
standard axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were written with the help of
generative AI tools (publicly available models). The author is responsible for the statements in `Challenge.lean` and
for their correspondence with the paper.

## Main statements

`Challenge.lean` copies verbatim the definitions that the statements use, and it states the twenty theorems with
`sorry`. `Solution.lean` imports their proofs, and `comparator.json` lists the theorems. The Remark 7.9 rows of the
table abbreviate the statements described above, with all their hypotheses; each `cor_*` theorem concludes, for
`den > 0`, `Φ_n ≤ (C(m, n) − 1) den` at the sizes given above (`60 den` and `64 den` at `n = 25`).

| Lean | paper | file |
|---|---|---|
| `LTP.Closed.M3.M3_lower` | Theorem 7.2: `M(3, n) ≥ ⌈(7n + 3)/4⌉` for `n ≥ 8`, standard networks | `LTP/Closed/M3.lean` |
| `LTP.Closed.M3_value` | the formula `M(3, n) = ⌈(7n + 3)/4⌉` for `n ≥ 8` derived from Theorem 7.2 and `C(3, n)`, for general networks through the reduction of Section 9 | `LTP/Closed/M3Value.lean` |
| `LTP.Closed.Barrier.fix_A6`, `cor_fix_A6` | Remark 7.9: feasible at `n = 25`, `m = 6`, parity type: `Φ_25 ≤ (1073/18) den`, hence `Φ_25 ≤ 60 den` for `den > 0` | `LTP/Closed/Barrier/FixA6.lean` |
| `LTP.Closed.Barrier.fix_A6_mix`, `cor_fix_A6_mix` | Remark 7.9: the same for the type that records `t_0` and `t_6` mod 4 | `LTP/Closed/Barrier/FixA6mix.lean` |
| `LTP.Closed.Barrier.fix_A7`, `cor_fix_A7` | Remark 7.9: feasible at `n = 25`, `m = 7`, parity type: `Φ_25 ≤ (2409/38) den`, hence `Φ_25 ≤ 64 den` for `den > 0` | `LTP/Closed/Barrier/FixA7.lean` |
| `LTP.Closed.Barrier.all_A5_r0`, `cor_A5_r0` | Remark 7.9: `m = 5`, odd `n`, `b ≤ 19/8` | `LTP/Closed/Barrier/A5r0.lean` |
| `LTP.Closed.Barrier.all_A5_r1`, `cor_A5_r1` | Remark 7.9: `m = 5`, even `n`, `b ≤ 5/2` | `LTP/Closed/Barrier/A5r1.lean` |
| `LTP.Closed.Barrier.all_A6_r0`, `cor_A6_r0` | Remark 7.9: `m = 6`, odd `n`, `b ≤ 121/36` | `LTP/Closed/Barrier/A6r0.lean` |
| `LTP.Closed.Barrier.all_A6_r1`, `cor_A6_r1` | Remark 7.9: `m = 6`, even `n`, `b ≤ 33/10` | `LTP/Closed/Barrier/A6r1.lean` |
| `LTP.Closed.Barrier.all_A6_mix_r2`, `cor_A6_mix_r2` | Remark 7.9: `m = 6`, `n ≡ 1 (mod 4)`, `t_0` and `t_6` mod 4, `b ≤ 121/36` | `LTP/Closed/Barrier/A6mix.lean` |
| `LTP.Closed.Barrier.all_A7_r1`, `cor_A7_r1` | Remark 7.9: `m = 7`, even `n`, `b ≤ 4` | `LTP/Closed/Barrier/A7r1.lean` |

The definitions (in `Challenge.lean`):

- from `LTP/Defs.lean`: `Comparator m`, a pair `lo < hi < m` of lines (the definitions' docstrings say "channels");
  `Network m`, a list of comparators (its size is its length); `Comparator.apply`, which puts the minimum of the two
  values on `lo` and the maximum on `hi`; `Network.eval`, which applies the comparators, in order, to a vector `ℕ → ℕ`;
  `Sorted` and `TwoChain`; and `Merges a b N`, which says that `N` sorts every input made of two nondecreasing chains of
  lengths `a` and `b`;
- from `LTP/General.lean`: permutations of the lines (`Perm`), general comparators and networks (`GComparator`,
  `GNetwork`), `GMerges a b σ ρ N` (the inputs on the lines given by `σ`, the sorted outputs on the lines given by
  `ρ`), and `MinMergeGen a b s`, which says that `s` is the least size of a general merging network;
- from `LTP/Zeros.lean`, `LTP/Grid.lean` and `LTP/Potential.lean`: the staircase of a line (`zcount`, `zeros`, `stair`),
  the grid inputs `u a b i j` of the merging set, `pmin`, `pmax`, `sle`, `comparable`, `validStair` (a list
  `t_0 ≥ … ≥ t_a` of `a + 1` numbers, each at most `b + 1`), the potential `pot` of a state, the output staircases
  `Tstair` of a sorting network on the grid, and `phi a b w`, which is `Φ`: the total weight of the outputs minus that
  of the staircases of the input lines;
- from `LTP/Disjoint.lean`: `commonStep` and `CondDisjoint a b den w`, which says that the defect of `w` is at most
  `den` on every pair of valid staircases that are incomparable and have no common carried step;
- from `LTP/Batcher.lean` and `LTP/Closed/BatcherC.lean`: Batcher's recursion `batcherC` for the number of comparators
  (its first argument is fuel) and `LTP.Closed.C a b = batcherC (a + b) a b`, which gives `batcherC` enough fuel;
- from `LTP/Closed/Typed.lean`: the points (`Pt`) and features (`Atom`) of a staircase, typed potentials (`Typed`,
  with residues mod `M`, features `spec`, weight `W` and denominator `den`), `feats` and the weight `Typed.w`;
- from `LTP/Closed/Barrier/Basic.lean`: `paritySpec m`, the features of the parity type; `parityPot m W den`, the
  potential of the parity type with weight `W`; `mixReduce` and `mixedPot m mask W den` (for `mask = 65`, the residues
  of `t_0` and `t_6` are taken mod 4 and the others mod 2); and `emptyStair` and `fullStair`.

## Proof outline

The proofs follow the paper. For Theorem 7.2 the potential is the paper's typed potential with 29 types and weights in
quarters (`LTP/Closed/M3/Pot.lean`). A check of all pairs at `n = 8` covers every `n` (Lemma 3.6(i); `condPlain_all` in
`LTP/Closed/Typed.lean`), and `Φ` is affine in `n` for `n ≥ 8` (Lemma 3.6(ii); `phi_step` in `LTP/Closed/Phi.lean`), so
its values `Φ_8 = 59/4` and `Φ_9 = 33/2` give `Φ_n = (7n + 3)/4`; the paper uses `Φ_8` and `Φ_14`. The check at `n = 8`
is split by the four entries of the first staircase `f` of a pair into 715 kernel checks (`LTP/Closed/ChunkP3.lean`,
`LTP/Closed/ChunkP4.lean`, `LTP/Closed/M3/K<x>_<y>.lean`). Each checks one `f` against every staircase `g` whose first
entry is at most that of `f`; this suffices because the pair condition is symmetric. `lower_bound_plain`
(`LTP/Potential.lean`) turns this plain condition (`CondPlain`, on all incomparable pairs) into the bound. For Remark
7.9 each bound comes from an exact dual certificate of the paper's supplement: witness pairs of staircases, with
nonnegative weights on the pairs (`LTP/Closed/Barrier/D*.lean`). The kernel verifies that each witness pair is valid,
incomparable and without a common carried step (`wits_ok`), and that the weighted sum of the pairs' defects equals the
stated combination of values of `Φ` as a linear form in the weights of the feature vectors, up to the features of the
empty and the full staircase (`identity`); since a feasible potential has every defect at most `den`, these checks bound
the combination (`fix_of_checks`, `all_key_of_checks` in `LTP/Closed/Barrier/Basic.lean`), and Lemma 3.6(ii) carries the
bound from the first size of a class to all sizes `n ≥ m` of the class (`bound_all`). Batcher's network and the
reduction of general networks to standard ones are as in the companion repository.

## Trust base

Lean's kernel in Lean 4 `v4.35.0-rc3` (see `lean-toolchain`; the project has no dependencies), and the statements in
`Challenge.lean` and the definitions that they use. The only `sorry` terms are the proofs of the twenty theorems in
`Challenge.lean`, and no Lean file of this repository declares an `axiom` or uses `native_decide` or `implemented_by`
outside comments and strings. `Axioms.lean` prints the axioms of the twenty theorems; each theorem depends on `propext`,
`Classical.choice` and `Quot.sound` only.

## Building

```sh
lake build             # a few minutes on 16 CPUs
lake env lean Axioms.lean
```

A clean build takes 2 min 55 s on 16 CPUs; the largest process used 6.6 GB, and all processes of the build together
peaked at about 15.2 GB (summed proportional set sizes, which count shared pages once and were sampled every 2 seconds;
memory figures here are in decimal GB). Of the modules measured alone, the largest are `LTP/Closed/Barrier/A6mix.lean`
and `LTP/Closed/Barrier/FixA6mix.lean`, which took about 6.0 and 6.6 GB when each was elaborated alone; `FixA6mix`
imports `A6mix` so that Lake builds the two modules one after the other (the GitHub-hosted runner of one run of
Palomar's preflight workflow had 4 CPUs and about 16.8 GB; Palomar's own runs use runners labelled
`palomar-namespace-16x32-v1`).

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks that the statements
and the definitions that the statements use are identical in both exports and that only the permitted axioms occur, and
it replays the Solution export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built,
it accepted the solution after 28 min 10 s, and its processes peaked at about 6.4 GB. After Lean's kernel and nanoda,
which are the mandatory checkers, Palomar's verification (pipeline commit `351a8fd`) also replays the export through a
third checker, con-ron, with 2 workers and a limit of 30 minutes. With con-ron (2 workers) as the external kernel,
`lake comparator` also accepted the solution, in a run on an earlier version of this repository whose Lean files
differed only in docstrings of `Challenge.lean`; that run took 47 min 34 s in all, including the replay through Lean's
kernel, and its process tree peaked at about 12.7 GB. Con-ron's own time was not measured, so this run does not show
that con-ron finishes within Palomar's 30 minutes; if con-ron does not, Palomar records a capacity decline, which is a
warning and does not fail the verification.

## Negative controls

`lake comparator` rejects a Solution in which the proof of `piece9_9`, one of the 715 kernel checks of Theorem 7.2 (in
`LTP/Closed/M3/K9_9.lean`), is replaced by `sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which
`M3_value` states `(7n + 7)/4` instead of `(7n + 6)/4` ("Challenge and solution theorem statement do not match:
'LTP.Closed.M3_value'"), and a Challenge whose copy of `paritySpec` reads the residues of `t_1, …, t_m` only ("Const
does not match between challenge and target 'LTP.Closed.Barrier.paritySpec'").

## Provenance

This repository is derived from the Lean sources in version 6 of the paper's Lean record
([doi:10.5281/zenodo.23822163](https://doi.org/10.5281/zenodo.23822163), directory `ltp_lean` of the archive
`ltp_lean_src.tar.gz` inside `ltp_lean_record.tar.gz`); the Lean sources of version 6 are those of version 5
([doi:10.5281/zenodo.23756852](https://doi.org/10.5281/zenodo.23756852)), the version cited by the paper. This
repository contains the record's modules that the compared theorems import, placed under their module names, except the
record's 27 modules `LTP/Closed/M3/C*.lean`, which hold the check of Theorem 7.2 in 27 kernel checks. The record's other
modules are left out.

For the Palomar registry:

- every source file taken from the record was ported to Lean's module system: each file starts with a `module` header,
  imports modules with `public import` (the build-order import below is a plain `import`) and opens an
  `@[expose] public section`;
- the check of Theorem 7.2 is split into 715 kernel checks: with the record's 27 checks, con-ron with one worker peaked
  at about 42 GB on an export of the record's `M2_lower`, `M3_lower`, `slope_lower`, `batcher_merges`, `batcher_length`
  and `upper` (from the record's unported sources), while with the 715 checks, the above run of `lake comparator` with
  con-ron (2 workers) peaked at about 12.7 GB for the run's whole process tree (different exports and settings, not a
  controlled comparison). The new modules `LTP/Closed/ChunkP3.lean` and `LTP/Closed/ChunkP4.lean` split a chunk of the
  check by the third and the fourth entry of `f`, and the 55 new modules `LTP/Closed/M3/K<x>_<y>.lean` hold the checks;
  in `LTP/Closed/M3.lean`, the imports of the chunk modules, the theorems `chunk0`, …, `chunk7`, the case arms of the
  record's `chunk8`, `chunk9` and `all_chunks`, and one sentence of the module docstring are new, and the rest of the
  file is the record's;
- `LTP/Closed/Barrier/FixA6mix.lean` imports `LTP.Closed.Barrier.A6mix`, for the build order only (above);
- a new module, `LTP/Closed/M3Value.lean`, holds `M3_value`, copied from the record's `LTP/Closed/Values.lean`, a file
  that also states `M(2, n)` and `M(4, n)` for odd `n ≥ 3` (the latter through compiled checks);
- nothing else in the proofs changed;
- `lakefile.toml` no longer sets `precompileModules` and gains the libraries `Challenge` and `Solution`;
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `Axioms.lean`, `formalization.yaml`, `CITATION.cff`,
  `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README were written for this repository, and
  `LICENSE` is the text of the Apache License 2.0.

## Citation and licence

Please cite the paper (T. S. Tomar, *Lead-pattern potentials and exact values of merging networks*, Zenodo,
[doi:10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). The repository is licensed under the Apache
License 2.0 (`LICENSE`), which is also the licence of the Lean record.
