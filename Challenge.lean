module

/-!
# Lead-pattern potentials and exact values of merging networks: Theorem 7.2 and Remark 7.9, the statements

A standard comparator network on `m` lines (`LTP.Network m`) is a list of comparators `(lo, hi)` with `lo < hi < m`;
`Network.eval` applies them in order to a vector of natural numbers. `Merges a b N` says that `N` sorts every input
whose first `a` entries and whose next `b` entries are each nondecreasing. A general network (`GNetwork`) may put the
minimum on either line of a comparator and take its inputs and outputs in any order (the permutations `σ`, `ρ` of
`GMerges`). `MinMergeGen a b s` says that `s` is the least size of a general network that merges `a` and `b` inputs.

A staircase of `M(m, n)` is a list `t_0 ≥ t_1 ≥ … ≥ t_m` of numbers `≤ n + 1` (`validStair`). A typed potential
(`LTP.Closed.Typed`) gives a staircase at size `n` the weight `W` of its feature vector (`feats`), and `phi m n w` is
`Φ_n`, the total weight of the output staircases of a merging network minus that of its input staircases.
`CondDisjoint m n den w` says that the potential is feasible at size `n` with denominator `den`: the defect
`w(pmin f g) + w(pmax f g) − w(f) − w(g)` is at most `den` on every incomparable pair `f`, `g` of staircases with
disjoint carried steps. A potential of the parity type (`parityPot m W den`) reads the order relations `t_{k+1} < t_k`,
`0 < t_m`, `t_0 < n + 1` and the parities of `t_0, …, t_m`; the mixed type (`mixedPot 6 65 W den`) reads the residues
of `t_0` and `t_6` mod 4 instead of their parities. As in the paper's Definition 3.1, the statements of Remark 7.9
assume weight 0 on the empty staircase `(n + 1, …, n + 1)` and on the full one `(0, …, 0)`, at `n = 25` or at the first
size `n ≥ m` of the class.

The statements below formalize results stated in the paper "Lead-pattern potentials and exact values of merging
networks" (version 5, doi:10.5281/zenodo.23756850):

* `LTP.Closed.M3.M3_lower` (Theorem 7.2): for `n ≥ 8`, every standard network that merges `3` and `n` inputs has at
  least `⌈(7n + 3)/4⌉ = (7n + 6)/4` comparators (natural-number division); `LTP.Closed.M3_value`: the formula
  `M(3, n) = ⌈(7n + 3)/4⌉` for `n ≥ 8`, which the paper derives from Theorem 7.2 and `C(3, n) = ⌈(7n + 3)/4⌉`, for
  general networks through the reduction of Section 9;
* the bounds of Remark 7.9 from three of its nine certificates, at `n = 25` (`fix_A6`, `fix_A6_mix`, `fix_A7`): a
  potential of the parity type (for `m = 6` also of the mixed type) with weight 0 on the empty and the full staircase
  that is feasible at `n = 25` has `Φ_25 ≤ (1073/18) den` for `m = 6` and `Φ_25 ≤ (2409/38) den` for `m = 7`; so for
  `den > 0`, `Φ_25 ≤ 60 den` and `Φ_25 ≤ 64 den` (`cor_fix_A6`, `cor_fix_A6_mix`, `cor_fix_A7`), where (not compared)
  `C(6, 25) = 61` and `C(7, 25) = 65`;
* the bounds of Remark 7.9 from its other six certificates, for all `n` of a class (`all_A5_r0`, …, `all_A7_r1`): a
  potential of the certificate's type (the parity type; the mixed type for `all_A6_mix_r2`) with weight 0 on the empty
  and the full staircase that is feasible at every `n` of the class and whose `Φ` grows by `c_m · den` per unit of `n`
  between the first two sizes `n ≥ m` of the class, where `c_m` is the slope of `C(m, n)`, has `Φ_n ≤ (c_m n + b) den`
  for every `n ≥ m` of the class, with the bound `b` of the remark; so for `den > 0`, `Φ_n ≤ (C(m, n) − 1) den` for the
  `n ≥ m` at the residues mod 8 that the remark names for these bounds (`cor_A5_r0`, …, `cor_A7_r1`).

The definitions are copied verbatim from `LTP/Defs.lean`, `LTP/General.lean`, `LTP/Zeros.lean`, `LTP/Grid.lean`,
`LTP/Potential.lean`, `LTP/Disjoint.lean`, `LTP/Batcher.lean`, `LTP/Closed/Typed.lean`, `LTP/Closed/BatcherC.lean` and
`LTP/Closed/Barrier/Basic.lean`, and the statements, with docstrings adapted for this file, from the modules that
`Solution.lean` names.
-/

@[expose] public section

namespace LTP

/-- A standard comparator on `m` channels: minimum to `lo`, maximum to `hi`. -/
structure Comparator (m : Nat) where
  lo : Nat
  hi : Nat
  lt : lo < hi
  bound : hi < m

/-- A comparator network on `m` channels. Its size is its length. -/
abbrev Network (m : Nat) := List (Comparator m)

/-- Apply one comparator. -/
def Comparator.apply (c : Comparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.lo then min (v c.lo) (v c.hi) else if k = c.hi then max (v c.lo) (v c.hi) else v k

/-- Evaluate a network, first comparator first. -/
def Network.eval (N : Network m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- Nondecreasing on the channels `0, …, m-1`. -/
def Sorted (m : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j < m → v i ≤ v j

/-- The first `a` entries are nondecreasing and so are the entries `a, …, a+b-1`. -/
def TwoChain (a b : Nat) (v : Nat → Nat) : Prop :=
  (∀ i j : Nat, i ≤ j → j < a → v i ≤ v j) ∧ (∀ i j : Nat, a ≤ i → i ≤ j → j < a + b → v i ≤ v j)

/-- `N` merges `(a, b)`: it sorts every input made of two sorted chains of lengths `a` and `b`. -/
def Merges (a b : Nat) (N : Network (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (N.eval v)

/-- A permutation of the channels `0, …, m-1`, with its inverse. -/
structure Perm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hf : ∀ k, k < m → f k < m
  hg : ∀ k, k < m → g k < m
  gf : ∀ k, k < m → g (f k) = k
  fg : ∀ k, k < m → f (g k) = k

/-- A generalized comparator: minimum to `p`, maximum to `q`, in either direction. -/
structure GComparator (m : Nat) where
  p : Nat
  q : Nat
  ne : p ≠ q
  hp : p < m
  hq : q < m

/-- A general comparator network on `m` channels. Its size is its length. -/
abbrev GNetwork (m : Nat) := List (GComparator m)

def GComparator.apply (c : GComparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.p then min (v c.p) (v c.q) else if k = c.q then max (v c.p) (v c.q) else v k

def GNetwork.eval (N : GNetwork m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- `N` merges `(a, b)` with the input layout `σ` (input `k` on channel `σ k`) and the output order `ρ` (the `k`-th
smallest output on channel `ρ k`). -/
def GMerges (a b : Nat) (σ ρ : Perm (a + b)) (N : GNetwork (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (fun k => N.eval (fun c => v (σ.g c)) (ρ.f k))

/-- `s` is the least size of a general `(a, b)`-merging network (any comparator directions, input layout and output
order). -/
def MinMergeGen (a b s : Nat) : Prop :=
  (∀ σ ρ : Perm (a + b), ∀ N : GNetwork (a + b), GMerges a b σ ρ N → s ≤ N.length) ∧
  ∃ σ ρ : Perm (a + b), ∃ N : GNetwork (a + b), GMerges a b σ ρ N ∧ N.length = s

def zcount (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => zcount f n + (if f n = 0 then 1 else 0)

/-- The grid input `u(i, j)` of the merging set `M(a, b)`. -/
def u (a b i j : Nat) : Nat → Nat :=
  fun k => if k < a then (if a ≤ k + i then 1 else 0)
    else if k < a + b then (if a + b ≤ k + j then 1 else 0) else 0

/-- Number of `j ∈ {0, …, b}` with `f j = 0`. -/
def zeros (b : Nat) (f : Nat → Nat) : Nat := zcount f (b + 1)

/-- The staircase of channel `k` in the state `S`. -/
def stair (a b : Nat) (S : Nat → Nat → Nat → Nat) (k : Nat) : List Nat :=
  (List.range (a + 1)).map (fun i => zeros b (fun j => S i j k))

/-- Pointwise min and max of staircases (union and intersection of up-sets). -/
def pmin (f g : List Nat) : List Nat := List.zipWith min f g
def pmax (f g : List Nat) : List Nat := List.zipWith max f g

/-- `f ≤ g` pointwise (same length). -/
def sle (f g : List Nat) : Bool := (List.zipWith (fun x y => decide (x ≤ y)) f g).all id

def comparable (f g : List Nat) : Bool := sle f g || sle g f

/-- A valid staircase of `M(a, b)`: length `a + 1`, entries `≤ b + 1`, nonincreasing. -/
def validStair (a b : Nat) (t : List Nat) : Prop :=
  t.length = a + 1 ∧ (∀ x ∈ t, x ≤ b + 1) ∧ ∀ i, i + 1 < t.length → t[i+1]! ≤ t[i]!

/-- The potential of a state on `m` channels. -/
def pot (a b m : Nat) (w : List Nat → Int) (S : Nat → Nat → Nat → Nat) : Int :=
  ((List.range m).map (fun k => w (stair a b S k))).sum

/-- The output staircases of a sorting network on the grid. -/
def Tstair (a b m k : Nat) : List Nat :=
  (List.range (a + 1)).map (fun i => zeros b (fun j => if m ≤ i + j + k then 1 else 0))

/-- `Φ = Σ_k w(T_k) - Σ_k w(X_k)`, with the input staircases computed from the grid inputs themselves. -/
def phi (a b : Nat) (w : List Nat → Int) : Int :=
  ((List.range (a + b)).map (fun k => w (Tstair a b (a + b) k))).sum - pot a b (a + b) w (fun i j => u a b i j)

/-- `f` and `g` carry a common up-step: a row with equal entries in `1..b` (common B-edge), or some `i < a` with
`max(f_{i+1}, g_{i+1}) < min(f_i, g_i, b+1)` (common A-edge). -/
def commonStep (a b : Nat) (f g : List Nat) : Bool :=
  (List.range (a + 1)).any (fun i => f[i]! == g[i]! && decide (1 ≤ f[i]!) && decide (f[i]! ≤ b)) ||
  (List.range a).any (fun i => decide (max f[i+1]! g[i+1]! < min (min f[i]! g[i]!) (b + 1)))

/-- The disjoint certificate condition. -/
def CondDisjoint (a b : Nat) (den : Int) (w : List Nat → Int) : Prop :=
  ∀ f g, validStair a b f → validStair a b g → comparable f g = false → commonStep a b f g = false →
    w (pmin f g) + w (pmax f g) - w f - w g ≤ den

/-- Batcher's comparator count `C(m, n)`. -/
def batcherC : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, m, n =>
    if m = 0 ∨ n = 0 then 0
    else if m = 1 ∧ n = 1 then 1
    else batcherC fuel ((m + 1) / 2) ((n + 1) / 2) + batcherC fuel (m / 2) (n / 2) + (m + n - 1) / 2

end LTP

namespace LTP.Closed

/-- The points of a staircase picture at size `n`: entry `k`, the value `0`, the value `n+1`. -/
inductive Pt where
  | ent (k : Nat)
  | zero
  | top

def Pt.val (n : Nat) (t : List Nat) : Pt → Nat
  | .ent k => t[k]!
  | .zero => 0
  | .top => n + 1

/-- A feature: an order relation between two points, or the residue of a point mod `M`. -/
inductive Atom where
  | lt (p q : Pt)
  | eq (p q : Pt)
  | res (p : Pt)

def Atom.eval (M n : Nat) (t : List Nat) : Atom → Nat
  | .lt p q => if p.val n t < q.val n t then 1 else 0
  | .eq p q => if p.val n t = q.val n t then 1 else 0
  | .res p => p.val n t % M

/-- A typed potential: residues mod `M`, the features `spec`, the weight `W` of a feature vector, the denominator. -/
structure Typed where
  M : Nat
  spec : List Atom
  W : List Nat → Int
  den : Int

def feats (M : Nat) (spec : List Atom) (n : Nat) (t : List Nat) : List Nat := spec.map (Atom.eval M n t)

/-- The potential at size `n`. -/
def Typed.w (T : Typed) (n : Nat) (t : List Nat) : Int := T.W (feats T.M T.spec n t)

/-- Batcher's comparator count `C(m, n)`. -/
def C (m n : Nat) : Nat := batcherC (m + n) m n

/-- `M(3, n) = ⌈(7n+3)/4⌉ = (7n + 6)/4` (natural-number division) for every `n ≥ 8`, for general merging networks:
the formula that the paper derives from Theorem 7.2 and `C(3, n) = ⌈(7n + 3)/4⌉`, through the reduction of
Section 9. -/
theorem M3_value (n : Nat) (hn : 8 ≤ n) : MinMergeGen 3 n ((7 * n + 6) / 4) := by
  sorry

end LTP.Closed

namespace LTP.Closed.M3

/-- Theorem 7.2: every standard network that merges `3` and `n ≥ 8` inputs has at least `⌈(7n+3)/4⌉ = (7n + 6)/4`
comparators (natural-number division). -/
theorem M3_lower (n : Nat) (hn : 8 ≤ n) : ∀ N : Network (3 + n), Merges 3 n N → (7 * n + 6) / 4 ≤ N.length := by
  sorry

end LTP.Closed.M3

namespace LTP.Closed.Barrier

open LTP LTP.Closed

/-- The features of the parity type of M(m, n). -/
def paritySpec (m : Nat) : List Atom :=
  (List.range m).map (fun k => Atom.lt (.ent (k + 1)) (.ent k)) ++ [Atom.lt .zero (.ent m), Atom.lt (.ent 0) .top] ++
    (List.range (m + 1)).map (fun k => Atom.res (.ent k))

/-- A potential of the parity type: residues mod 2, weight `W` of the feature vector, denominator `den`. -/
def parityPot (m : Nat) (W : List Nat → Int) (den : Int) : Typed := ⟨2, paritySpec m, W, den⟩

/-- The mixed type with mask `mask`: the residue of `t_k` (feature `m + 2 + k`) counts mod 4 if bit `k` of `mask` is
set and mod 2 otherwise. -/
def mixReduce (m mask : Nat) (v : List Nat) : List Nat :=
  v.mapIdx (fun i x => if m + 2 ≤ i ∧ mask.testBit (i - (m + 2)) = false then x % 2 else x)

/-- A potential of the mixed type: residues mod 4, reduced by `mixReduce`, then weighted by `W`. -/
def mixedPot (m mask : Nat) (W : List Nat → Int) (den : Int) : Typed :=
  ⟨4, paritySpec m, fun v => W (mixReduce m mask v), den⟩

/-- The empty staircase (no point of the grid) and the full one (every point). -/
def emptyStair (m n : Nat) : List Nat := List.replicate (m + 1) (n + 1)
def fullStair (m : Nat) : List Nat := List.replicate (m + 1) 0

/-- m = 6, parity type, n = 25, for a potential of the type that is feasible at `n = 25`: `Φ_25 ≤ (1073/18) den`
(`dualfix_A6_r0_n25.tsv`, 156 keys). -/
theorem fix_A6 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 6 W den).w 25 (emptyStair 6 25) = 0) (h1 : (parityPot 6 W den).w 25 (fullStair 6) = 0)
    (hw : CondDisjoint 6 25 den ((parityPot 6 W den).w 25)) :
    18 * phi 6 25 ((parityPot 6 W den).w 25) ≤ 1073 * den := by
  sorry

/-- With `den > 0`: `Φ_25 ≤ 60 den`, where C(6, 25) = 61 (`C_six_25`), so no potential of the type proves
M(6, 25) = 61. -/
theorem cor_fix_A6 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 6 W den).w 25 (emptyStair 6 25) = 0) (h1 : (parityPot 6 W den).w 25 (fullStair 6) = 0)
    (hw : CondDisjoint 6 25 den ((parityPot 6 W den).w 25)) :
    phi 6 25 ((parityPot 6 W den).w 25) ≤ 60 * den := by
  sorry

/-- m = 6, mixed type with MASK = 65, n = 25, for a potential of the type that is feasible at `n = 25`:
`Φ_25 ≤ (1073/18) den` (`dualfixmix_A6_m65_n25.tsv`, 379 keys). -/
theorem fix_A6_mix (W : List Nat → Int) (den : Int)
    (h0 : (mixedPot 6 65 W den).w 25 (emptyStair 6 25) = 0) (h1 : (mixedPot 6 65 W den).w 25 (fullStair 6) = 0)
    (hw : CondDisjoint 6 25 den ((mixedPot 6 65 W den).w 25)) :
    18 * phi 6 25 ((mixedPot 6 65 W den).w 25) ≤ 1073 * den := by
  sorry

/-- With `den > 0`: `Φ_25 ≤ 60 den`, where C(6, 25) = 61 (`C_six_25`), so no potential of the type proves
M(6, 25) = 61. -/
theorem cor_fix_A6_mix (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (mixedPot 6 65 W den).w 25 (emptyStair 6 25) = 0) (h1 : (mixedPot 6 65 W den).w 25 (fullStair 6) = 0)
    (hw : CondDisjoint 6 25 den ((mixedPot 6 65 W den).w 25)) :
    phi 6 25 ((mixedPot 6 65 W den).w 25) ≤ 60 * den := by
  sorry

/-- m = 7, parity type, n = 25, for a potential of the type that is feasible at `n = 25`: `Φ_25 ≤ (2409/38) den`
(`dualfix_A7_r0_n25.tsv`, 283 keys). -/
theorem fix_A7 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 7 W den).w 25 (emptyStair 7 25) = 0) (h1 : (parityPot 7 W den).w 25 (fullStair 7) = 0)
    (hw : CondDisjoint 7 25 den ((parityPot 7 W den).w 25)) :
    38 * phi 7 25 ((parityPot 7 W den).w 25) ≤ 2409 * den := by
  sorry

/-- With `den > 0`: `Φ_25 ≤ 64 den`, where C(7, 25) = 65 (`C_seven_25`), so no potential of the type proves
M(7, 25) = 65. -/
theorem cor_fix_A7 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 7 W den).w 25 (emptyStair 7 25) = 0) (h1 : (parityPot 7 W den).w 25 (fullStair 7) = 0)
    (hw : CondDisjoint 7 25 den ((parityPot 7 W den).w 25)) :
    phi 7 25 ((parityPot 7 W den).w 25) ≤ 64 * den := by
  sorry

/-- m = 5, parity type, odd n (n + 1 ≡ 0 mod 2): for a potential of the type that is feasible at every `n` of the class
and whose `Φ` grows by 17/8 · `den` per unit of `n` between the first two sizes `n ≥ m` of the class:
`Φ_n ≤ (17n/8 + 19/8) den` for every `n ≥ m` of the class (`dual_A5_m2_r0.tsv`, 13 keys, lam = -5). -/
theorem all_A5_r0 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 5 W den).w 5 (emptyStair 5 5) = 0) (h1 : (parityPot 5 W den).w 5 (fullStair 5) = 0)
    (hw : ∀ n, (n + 1) % 2 = 0 → CondDisjoint 5 n den ((parityPot 5 W den).w n))
    (hc : 8 * (phi 5 7 ((parityPot 5 W den).w 7) - phi 5 5 ((parityPot 5 W den).w 5)) = 17 * 2 * den) :
    ∀ n, 5 ≤ n → (n + 1) % 2 = 0 → 8 * phi 5 n ((parityPot 5 W den).w n) ≤ (17 * n + 19) * den := by
  sorry

/-- For n ≥ 5 with n ≡ 3 (mod 8) and `den > 0`: `Φ_n ≤ (C(5, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(5, n) proves M(5, n) = C(5, n) there. -/
theorem cor_A5_r0 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 5 W den).w 5 (emptyStair 5 5) = 0) (h1 : (parityPot 5 W den).w 5 (fullStair 5) = 0)
    (hw : ∀ n, (n + 1) % 2 = 0 → CondDisjoint 5 n den ((parityPot 5 W den).w n))
    (hc : 8 * (phi 5 7 ((parityPot 5 W den).w 7) - phi 5 5 ((parityPot 5 W den).w 5)) = 17 * 2 * den) :
    ∀ n, 5 ≤ n → n % 8 = 3 →
      phi 5 n ((parityPot 5 W den).w n) ≤ ((C 5 n : Nat) - 1 : Int) * den := by
  sorry

/-- m = 5, parity type, even n (n + 1 ≡ 1 mod 2): for a potential of the type that is feasible at every `n` of the class
and whose `Φ` grows by 17/8 · `den` per unit of `n` between the first two sizes `n ≥ m` of the class:
`Φ_n ≤ (17n/8 + 5/2) den` for every `n ≥ m` of the class (`dual_A5_m2_r1.tsv`, 53 keys, lam = -20). -/
theorem all_A5_r1 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 5 W den).w 6 (emptyStair 5 6) = 0) (h1 : (parityPot 5 W den).w 6 (fullStair 5) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 5 n den ((parityPot 5 W den).w n))
    (hc : 8 * (phi 5 8 ((parityPot 5 W den).w 8) - phi 5 6 ((parityPot 5 W den).w 6)) = 17 * 2 * den) :
    ∀ n, 5 ≤ n → (n + 1) % 2 = 1 → 8 * phi 5 n ((parityPot 5 W den).w n) ≤ (17 * n + 20) * den := by
  sorry

/-- For n ≥ 5 with n ≡ 2, 4 (mod 8) and `den > 0`: `Φ_n ≤ (C(5, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(5, n) proves M(5, n) = C(5, n) there. -/
theorem cor_A5_r1 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 5 W den).w 6 (emptyStair 5 6) = 0) (h1 : (parityPot 5 W den).w 6 (fullStair 5) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 5 n den ((parityPot 5 W den).w n))
    (hc : 8 * (phi 5 8 ((parityPot 5 W den).w 8) - phi 5 6 ((parityPot 5 W den).w 6)) = 17 * 2 * den) :
    ∀ n, 5 ≤ n → (n % 8 = 2 ∨ n % 8 = 4) →
      phi 5 n ((parityPot 5 W den).w n) ≤ ((C 5 n : Nat) - 1 : Int) * den := by
  sorry

/-- m = 6, parity type, odd n: for a potential of the type that is feasible at every `n` of the class and whose `Φ`
grows by 9/4 · `den` per unit of `n` between the first two sizes `n ≥ m` of the class: `Φ_n ≤ (9n/4 + 121/36) den` for
every `n ≥ m` of the class (`dual_A6_m2_r0.tsv`, 142 keys, lam = -173/9). -/
theorem all_A6_r0 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 6 W den).w 7 (emptyStair 6 7) = 0) (h1 : (parityPot 6 W den).w 7 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 2 = 0 → CondDisjoint 6 n den ((parityPot 6 W den).w n))
    (hc : 4 * (phi 6 9 ((parityPot 6 W den).w 9) - phi 6 7 ((parityPot 6 W den).w 7)) = 9 * 2 * den) :
    ∀ n, 6 ≤ n → (n + 1) % 2 = 0 → 36 * phi 6 n ((parityPot 6 W den).w n) ≤ (81 * n + 121) * den := by
  sorry

/-- For n ≥ 6 with n ≡ 1, 3, 5 (mod 8) and `den > 0`: `Φ_n ≤ (C(6, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(6, n) proves M(6, n) = C(6, n) there. -/
theorem cor_A6_r0 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 6 W den).w 7 (emptyStair 6 7) = 0) (h1 : (parityPot 6 W den).w 7 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 2 = 0 → CondDisjoint 6 n den ((parityPot 6 W den).w n))
    (hc : 4 * (phi 6 9 ((parityPot 6 W den).w 9) - phi 6 7 ((parityPot 6 W den).w 7)) = 9 * 2 * den) :
    ∀ n, 6 ≤ n → (n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5) →
      phi 6 n ((parityPot 6 W den).w n) ≤ ((C 6 n : Nat) - 1 : Int) * den := by
  sorry

/-- m = 6, parity type, even n: for a potential of the type that is feasible at every `n` of the class and whose `Φ`
grows by 9/4 · `den` per unit of `n` between the first two sizes `n ≥ m` of the class: `Φ_n ≤ (9n/4 + 33/10) den` for
every `n ≥ m` of the class (`dual_A6_m2_r1.tsv`, 133 keys, lam = -74/5). -/
theorem all_A6_r1 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 6 W den).w 6 (emptyStair 6 6) = 0) (h1 : (parityPot 6 W den).w 6 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 6 n den ((parityPot 6 W den).w n))
    (hc : 4 * (phi 6 8 ((parityPot 6 W den).w 8) - phi 6 6 ((parityPot 6 W den).w 6)) = 9 * 2 * den) :
    ∀ n, 6 ≤ n → (n + 1) % 2 = 1 → 20 * phi 6 n ((parityPot 6 W den).w n) ≤ (45 * n + 66) * den := by
  sorry

/-- For n ≥ 6 with n ≡ 2, 4 (mod 8) and `den > 0`: `Φ_n ≤ (C(6, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(6, n) proves M(6, n) = C(6, n) there. -/
theorem cor_A6_r1 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 6 W den).w 6 (emptyStair 6 6) = 0) (h1 : (parityPot 6 W den).w 6 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 6 n den ((parityPot 6 W den).w n))
    (hc : 4 * (phi 6 8 ((parityPot 6 W den).w 8) - phi 6 6 ((parityPot 6 W den).w 6)) = 9 * 2 * den) :
    ∀ n, 6 ≤ n → (n % 8 = 2 ∨ n % 8 = 4) →
      phi 6 n ((parityPot 6 W den).w n) ≤ ((C 6 n : Nat) - 1 : Int) * den := by
  sorry

/-- m = 6, mixed type with MASK = 65, n ≡ 1 (mod 4) (n + 1 ≡ 2 mod 4): for a potential of the type that is feasible at
every `n` of the class and whose `Φ` grows by 9/4 · `den` per unit of `n` between the first two sizes `n ≥ m` of the
class: `Φ_n ≤ (9n/4 + 121/36) den` for every `n ≥ m` of the class (`dual_A6_mask65_r2.tsv`, 342 keys, lam = -173/9). -/
theorem all_A6_mix_r2 (W : List Nat → Int) (den : Int)
    (h0 : (mixedPot 6 65 W den).w 9 (emptyStair 6 9) = 0) (h1 : (mixedPot 6 65 W den).w 9 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 4 = 2 → CondDisjoint 6 n den ((mixedPot 6 65 W den).w n))
    (hc : 4 * (phi 6 13 ((mixedPot 6 65 W den).w 13) - phi 6 9 ((mixedPot 6 65 W den).w 9)) = 9 * 4 * den) :
    ∀ n, 6 ≤ n → (n + 1) % 4 = 2 → 36 * phi 6 n ((mixedPot 6 65 W den).w n) ≤ (81 * n + 121) * den := by
  sorry

/-- For n ≥ 6 with n ≡ 1, 5 (mod 8) and `den > 0`: `Φ_n ≤ (C(6, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(6, n) proves M(6, n) = C(6, n) there. -/
theorem cor_A6_mix_r2 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (mixedPot 6 65 W den).w 9 (emptyStair 6 9) = 0) (h1 : (mixedPot 6 65 W den).w 9 (fullStair 6) = 0)
    (hw : ∀ n, (n + 1) % 4 = 2 → CondDisjoint 6 n den ((mixedPot 6 65 W den).w n))
    (hc : 4 * (phi 6 13 ((mixedPot 6 65 W den).w 13) - phi 6 9 ((mixedPot 6 65 W den).w 9)) = 9 * 4 * den) :
    ∀ n, 6 ≤ n → (n % 8 = 1 ∨ n % 8 = 5) →
      phi 6 n ((mixedPot 6 65 W den).w n) ≤ ((C 6 n : Nat) - 1 : Int) * den := by
  sorry

/-- m = 7, parity type, even n: for a potential of the type that is feasible at every `n` of the class and whose `Φ`
grows by 19/8 · `den` per unit of `n` between the first two sizes `n ≥ m` of the class: `Φ_n ≤ (19n/8 + 4) den` for
every `n ≥ m` of the class (`dual_A7_m2_r1.tsv`, 119 keys, lam = -35). -/
theorem all_A7_r1 (W : List Nat → Int) (den : Int)
    (h0 : (parityPot 7 W den).w 8 (emptyStair 7 8) = 0) (h1 : (parityPot 7 W den).w 8 (fullStair 7) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 7 n den ((parityPot 7 W den).w n))
    (hc : 8 * (phi 7 10 ((parityPot 7 W den).w 10) - phi 7 8 ((parityPot 7 W den).w 8)) = 19 * 2 * den) :
    ∀ n, 7 ≤ n → (n + 1) % 2 = 1 → 8 * phi 7 n ((parityPot 7 W den).w n) ≤ (19 * n + 32) * den := by
  sorry

/-- For n ≥ 7 with n ≡ 0, 2, 4, 6 (mod 8) and `den > 0`: `Φ_n ≤ (C(7, n) - 1) den`, so no potential of the type
that is feasible on the class with the slope of C(7, n) proves M(7, n) = C(7, n) there. -/
theorem cor_A7_r1 (W : List Nat → Int) (den : Int) (hden : 0 < den)
    (h0 : (parityPot 7 W den).w 8 (emptyStair 7 8) = 0) (h1 : (parityPot 7 W den).w 8 (fullStair 7) = 0)
    (hw : ∀ n, (n + 1) % 2 = 1 → CondDisjoint 7 n den ((parityPot 7 W den).w n))
    (hc : 8 * (phi 7 10 ((parityPot 7 W den).w 10) - phi 7 8 ((parityPot 7 W den).w 8)) = 19 * 2 * den) :
    ∀ n, 7 ≤ n → (n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6) →
      phi 7 n ((parityPot 7 W den).w n) ≤ ((C 7 n : Nat) - 1 : Int) * den := by
  sorry

end LTP.Closed.Barrier
