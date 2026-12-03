module

public import LTP.Closed.Phi
public import LTP.Disjoint

@[expose] public section

/-!
# The limits of the typed potentials (Remark 7.9): definitions and the generic part of the proofs

The parity type of M(m, n) reads a staircase through the order relations `t_{k+1} < t_k` (k < m), `0 < t_m`,
`t_0 < n + 1` and the residues of `t_0, ..., t_m` mod 2 (`paritySpec`, the features of the potentials of Theorems
7.6-7.8); a potential of the type is a typed potential with these features and an arbitrary weight `W` of the feature
vector (`parityPot`). The mixed type with mask `mask` reads the residues mod 4, of which only those of the entries in
`mask` count mod 4 and the others mod 2 (`mixedPot`).

A dual (barrier) certificate gives, for finitely many incomparable pairs with disjoint carried steps (its witnesses),
nonnegative weights `Y` such that the weighted sum of the defects of the witnesses is, as a linear form in the weights
of the feature vectors, a fixed combination of values of Φ (`sortCheck`, `evalLF_eq_of_sortCheck`: the difference of
the two forms, sorted by feature vector, has coefficient 0 at every feature vector outside `Z`). Since a feasible
potential has every defect at most `den` (`defect_le_of_witOK`), the combination of values of Φ is at most `den`
times the sum of the weights (`fix_of_checks`, `all_key_of_checks`). For a certificate on all n of a class, Lemma 3.6
(ii) (`phi_step`) carries the bound from the first size of the class to every size (`bound_all`).
-/

namespace LTP.Closed.Barrier

open LTP LTP.Closed

/-- A linear form: keys with integer coefficients. -/
abbrev LinForm (α : Type) := List (α × Int)

def evalLF {α : Type} (W : α → Int) (L : LinForm α) : Int := (L.map (fun e => e.2 * W e.1)).sum

theorem evalLF_cons {α : Type} (W : α → Int) (e : α × Int) (L : LinForm α) :
    evalLF W (e :: L) = e.2 * W e.1 + evalLF W L := by
  simp [evalLF]

theorem evalLF_append {α : Type} (W : α → Int) (L₁ L₂ : LinForm α) :
    evalLF W (L₁ ++ L₂) = evalLF W L₁ + evalLF W L₂ := by
  simp [evalLF, List.map_append, List.sum_append]

/-- Moving a form over staircases to the feature vectors that a typed weight reads. -/
def mapLF {α β : Type} (f : α → β) (L : LinForm α) : LinForm β := L.map (fun e => (f e.1, e.2))

theorem evalLF_mapLF {α β : Type} (W : β → Int) (f : α → β) (L : LinForm α) :
    evalLF W (mapLF f L) = evalLF (fun t => W (f t)) L := by
  simp [evalLF, mapLF, Function.comp_def]

/-- Scaling a form. -/
def scaleLF {α : Type} (c : Int) (L : LinForm α) : LinForm α := L.map (fun e => (e.1, c * e.2))

theorem evalLF_scaleLF {α : Type} (W : α → Int) (c : Int) (L : LinForm α) :
    evalLF W (scaleLF c L) = c * evalLF W L := by
  induction L with
  | nil => simp [evalLF, scaleLF]
  | cons e L ih =>
    simp only [scaleLF, List.map_cons, evalLF_cons] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

/-! ## Comparing two forms by sorting

Only the value of a form matters for the proofs: merging, sorting and adding up adjacent equal keys keep it for any
order `le` and any number of rounds (`evalLF_sortLF`, `evalLF_compressLF`). With the lexicographic order and enough
rounds the sort is complete, so that `sortCheck` succeeds exactly when the coefficients agree outside `Z`; this is a
matter of speed, not of soundness. -/

/-- Lexicographic order on feature vectors. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && lexLe as bs)

/-- Merging two forms by `le` on the keys, with fuel. -/
def mergeLF {α : Type} (le : α → α → Bool) : Nat → LinForm α → LinForm α → LinForm α
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, e :: l₁, [] => e :: l₁
  | f + 1, e₁ :: l₁, e₂ :: l₂ =>
    if le e₁.1 e₂.1 then e₁ :: mergeLF le f l₁ (e₂ :: l₂) else e₂ :: mergeLF le f (e₁ :: l₁) l₂

theorem evalLF_mergeLF {α : Type} (W : α → Int) (le : α → α → Bool) :
    ∀ (f : Nat) (l₁ l₂ : LinForm α), evalLF W (mergeLF le f l₁ l₂) = evalLF W l₁ + evalLF W l₂
  | 0, l₁, l₂ => by simp only [mergeLF, evalLF_append]
  | _ + 1, [], l₂ => by simp [mergeLF, evalLF]
  | _ + 1, e :: l₁, [] => by simp [mergeLF, evalLF]
  | f + 1, e₁ :: l₁, e₂ :: l₂ => by
    simp only [mergeLF]
    split
    · have ih := evalLF_mergeLF W le f l₁ (e₂ :: l₂)
      simp only [evalLF_cons] at ih ⊢
      omega
    · have ih := evalLF_mergeLF W le f (e₁ :: l₁) l₂
      simp only [evalLF_cons] at ih ⊢
      omega

/-- One round of the bottom-up merge sort: merging adjacent runs. -/
def pairsLF {α : Type} (le : α → α → Bool) : List (LinForm α) → List (LinForm α)
  | [] => []
  | [l] => [l]
  | l₁ :: l₂ :: ls => mergeLF le (l₁.length + l₂.length) l₁ l₂ :: pairsLF le ls

theorem sum_pairsLF {α : Type} (W : α → Int) (le : α → α → Bool) :
    ∀ ls : List (LinForm α), ((pairsLF le ls).map (evalLF W)).sum = (ls.map (evalLF W)).sum
  | [] => by simp [pairsLF]
  | [l] => by simp [pairsLF]
  | l₁ :: l₂ :: ls => by
    simp only [pairsLF, List.map_cons, List.sum_cons, evalLF_mergeLF, sum_pairsLF W le ls]
    omega

def iterLF {α : Type} (le : α → α → Bool) : Nat → List (LinForm α) → List (LinForm α)
  | 0, ls => ls
  | r + 1, ls => iterLF le r (pairsLF le ls)

theorem sum_iterLF {α : Type} (W : α → Int) (le : α → α → Bool) :
    ∀ (r : Nat) (ls : List (LinForm α)), ((iterLF le r ls).map (evalLF W)).sum = (ls.map (evalLF W)).sum
  | 0, ls => by simp only [iterLF]
  | r + 1, ls => by rw [iterLF, sum_iterLF W le r, sum_pairsLF]

/-- The bottom-up merge sort with `r` rounds. -/
def sortLF {α : Type} (le : α → α → Bool) (r : Nat) (L : LinForm α) : LinForm α :=
  (iterLF le r (L.map (fun e => [e]))).flatten

theorem evalLF_sortLF {α : Type} (W : α → Int) (le : α → α → Bool) (r : Nat) (L : LinForm α) :
    evalLF W (sortLF le r L) = evalLF W L := by
  have hf : ∀ ls : List (LinForm α), evalLF W ls.flatten = (ls.map (evalLF W)).sum := by
    intro ls
    induction ls with
    | nil => simp [evalLF]
    | cons l ls ih => rw [List.flatten_cons, evalLF_append, ih, List.map_cons, List.sum_cons]
  have hs : ∀ L : LinForm α, ((L.map (fun e => [e])).map (evalLF W)).sum = evalLF W L := by
    intro L
    induction L with
    | nil => simp [evalLF]
    | cons e L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, evalLF_cons, evalLF_cons]
      simp [evalLF]
  rw [sortLF, hf, sum_iterLF, hs]

/-- Putting a key in front, added to the first key if it is the same. -/
def consLF {α : Type} [BEq α] (e : α × Int) : LinForm α → LinForm α
  | [] => [e]
  | b :: rest => if e.1 == b.1 then (e.1, e.2 + b.2) :: rest else e :: b :: rest

theorem evalLF_consLF {α : Type} [BEq α] [LawfulBEq α] (W : α → Int) (e : α × Int) :
    ∀ L : LinForm α, evalLF W (consLF e L) = evalLF W (e :: L)
  | [] => by simp [consLF]
  | b :: rest => by
    simp only [consLF]
    split
    · rename_i h
      have h' : e.1 = b.1 := by simpa using h
      simp only [evalLF_cons]
      rw [h', Int.add_mul]
      omega
    · rfl

/-- Adding up the coefficients of adjacent equal keys. -/
def compressLF {α : Type} [BEq α] : LinForm α → LinForm α
  | [] => []
  | e :: L => consLF e (compressLF L)

theorem evalLF_compressLF {α : Type} [BEq α] [LawfulBEq α] (W : α → Int) :
    ∀ L : LinForm α, evalLF W (compressLF L) = evalLF W L
  | [] => by simp [compressLF]
  | e :: L => by rw [compressLF, evalLF_consLF, evalLF_cons, evalLF_cons, evalLF_compressLF W L]

/-- Every coefficient is 0, except at keys in `Z`. -/
def zeroCheck {α : Type} [BEq α] (Z : List α) (L : LinForm α) : Bool := L.all (fun e => e.2 == 0 || Z.contains e.1)

theorem evalLF_zero_of_check {α : Type} [BEq α] [LawfulBEq α] (W : α → Int) (Z : List α) (hZ : ∀ v ∈ Z, W v = 0) :
    ∀ L : LinForm α, zeroCheck Z L = true → evalLF W L = 0
  | [], _ => by simp [evalLF]
  | e :: L, h => by
    simp only [zeroCheck, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [evalLF_cons, evalLF_zero_of_check W Z hZ L h2]
    rcases h1 with h1 | h1
    · rw [h1]; simp
    · rw [hZ e.1 (List.contains_iff_mem.mp h1)]; simp

/-- The computable comparison of two forms over feature vectors: outside `Z`, the coefficients agree. -/
def sortCheck (Z : List (List Nat)) (L₁ L₂ : LinForm (List Nat)) : Bool :=
  zeroCheck Z (compressLF (sortLF lexLe 16 (L₁ ++ scaleLF (-1) L₂)))

theorem evalLF_eq_of_sortCheck (W : List Nat → Int) (Z : List (List Nat)) (hZ : ∀ v ∈ Z, W v = 0)
    (L₁ L₂ : LinForm (List Nat)) (h : sortCheck Z L₁ L₂ = true) : evalLF W L₁ = evalLF W L₂ := by
  have h0 := evalLF_zero_of_check W Z hZ _ h
  rw [evalLF_compressLF, evalLF_sortLF, evalLF_append, evalLF_scaleLF] at h0
  omega

/-! ## Φ and the defect as linear forms in the staircase weights -/

/-- Φ as a form over staircases: the output staircases with coefficient 1, the input ones with -1. -/
def phiLF (a b : Nat) : LinForm (List Nat) :=
  (List.range (a + b)).map (fun k => (Tstair a b (a + b) k, 1)) ++
    (List.range (a + b)).map (fun k => (stair a b (fun i j => u a b i j) k, -1))

theorem phi_eq_evalLF (a b : Nat) (w : List Nat → Int) : phi a b w = evalLF w (phiLF a b) := by
  unfold phi pot phiLF
  rw [evalLF_append]
  unfold evalLF
  simp only [List.map_map, Function.comp_def, Int.one_mul]
  have : ∀ (L : List Nat) (f : Nat → Int), (L.map (fun k => (-1) * f k)).sum = -(L.map f).sum := by
    intro L f; induction L with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [this]; omega

/-- The defect of the pair `(p, q)` as a form over staircases. -/
def defectLF (p q : List Nat) : LinForm (List Nat) := [(pmin p q, 1), (pmax p q, 1), (p, -1), (q, -1)]

theorem defect_eq_evalLF (w : List Nat → Int) (p q : List Nat) :
    w (pmin p q) + w (pmax p q) - w p - w q = evalLF w (defectLF p q) := by
  simp [evalLF, defectLF]; omega

/-- A witness: a pair of staircases of M(m, n) that are incomparable and carry no common step. -/
def witOK (m n : Nat) (p q : List Nat) : Bool :=
  decide (p.length = m + 1) && p.all (· ≤ n + 1) && (List.range m).all (fun i => p[i+1]! ≤ p[i]!) &&
  decide (q.length = m + 1) && q.all (· ≤ n + 1) && (List.range m).all (fun i => q[i+1]! ≤ q[i]!) &&
  !comparable p q && !commonStep m n p q

theorem defect_le_of_witOK {m n : Nat} {den : Int} {w : List Nat → Int} (hw : CondDisjoint m n den w)
    {p q : List Nat} (h : witOK m n p q = true) : w (pmin p q) + w (pmax p q) - w p - w q ≤ den := by
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, hpb⟩, hpm⟩, hql⟩, hqb⟩, hqm⟩, hc⟩, hs⟩ := h
  refine hw p q ⟨hpl, fun x hx => by simpa using hpb x hx, fun i hi => ?_⟩
    ⟨hql, fun x hx => by simpa using hqb x hx, fun i hi => ?_⟩ hc hs
  · simpa using hpm i (List.mem_range.mpr (by omega))
  · simpa using hqm i (List.mem_range.mpr (by omega))

/-! ## The types -/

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

/-! ## Certificates -/

/-- The weighted defect forms of the witnesses `(n, p, q, Y)`, each over the feature vectors of its size. -/
def keysLF (fe : Nat → List Nat → List Nat) : List (Nat × List Nat × List Nat × Nat) → LinForm (List Nat)
  | [] => []
  | x :: xs => scaleLF (x.2.2.2 : Int) (mapLF (fe x.1) (defectLF x.2.1 x.2.2.1)) ++ keysLF fe xs

/-- The weights of the witnesses. -/
def wsum : List (Nat × List Nat × List Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.2.2.2 + wsum xs

/-- If every witness is a valid pair at a size where the potential is feasible, the weighted sum of the defects is at
most `den` times the sum of the weights. -/
theorem keysLF_le (fe : Nat → List Nat → List Nat) (W : List Nat → Int) (m : Nat) (den : Int) (ok : Nat → Bool)
    (hw : ∀ n, ok n = true → CondDisjoint m n den (fun t => W (fe n t))) :
    ∀ (wits : List (Nat × List Nat × List Nat × Nat)),
      wits.all (fun x => ok x.1 && witOK m x.1 x.2.1 x.2.2.1) = true →
        evalLF W (keysLF fe wits) ≤ (wsum wits : Int) * den
  | [], _ => by simp [keysLF, wsum, evalLF]
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hd' := defect_le_of_witOK (hw x.1 h1) h2
    have hd : evalLF W (mapLF (fe x.1) (defectLF x.2.1 x.2.2.1)) ≤ den := by
      rw [evalLF_mapLF, ← defect_eq_evalLF]; exact hd'
    have ih := keysLF_le fe W m den ok hw xs h3
    simp only [keysLF, wsum, evalLF_append, evalLF_scaleLF, Int.natCast_add, Int.add_mul]
    have : (x.2.2.2 : Int) * evalLF W (mapLF (fe x.1) (defectLF x.2.1 x.2.2.1)) ≤ (x.2.2.2 : Int) * den :=
      Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)
    omega

/-- A fixed-n certificate: `D * Φ_N ≤ (sum of the weights) * den` for every potential that reads the features
`fe N`, vanishes on `Z` and is feasible at `N`. -/
theorem fix_of_checks (m N : Nat) (fe : Nat → List Nat → List Nat) (W : List Nat → Int) (den : Int)
    (wits : List (Nat × List Nat × List Nat × Nat)) (D : Nat) (Z : List (List Nat)) (hZ : ∀ v ∈ Z, W v = 0)
    (hw : CondDisjoint m N den (fun t => W (fe N t)))
    (hok : wits.all (fun x => decide (x.1 = N) && witOK m x.1 x.2.1 x.2.2.1) = true)
    (hid : sortCheck Z (keysLF fe wits) (scaleLF (D : Int) (mapLF (fe N) (phiLF m N))) = true) :
    (D : Int) * phi m N (fun t => W (fe N t)) ≤ (wsum wits : Int) * den := by
  have h1 := evalLF_eq_of_sortCheck W Z hZ _ _ hid
  rw [evalLF_scaleLF, evalLF_mapLF, ← phi_eq_evalLF] at h1
  rw [← h1]
  exact keysLF_le fe W m den (fun n => decide (n = N)) (fun n hn => by
    have : n = N := by simpa using hn
    subst this; exact hw) wits hok

/-- An all-n certificate: with `A`, `B` the values of Φ at `n0` and `n0 + Q` and `S` the weighted sum of the defects of
the witnesses, the identity gives `Q * S + LAMN * (B - A) = D * Q * A - D * n0 * (B - A)` (written with `-1 * A`), and
feasibility gives `S ≤ (sum of the weights) * den`. -/
theorem all_key_of_checks (m Q RS n0 : Nat) (fe : Nat → List Nat → List Nat) (W : List Nat → Int) (den : Int)
    (wits : List (Nat × List Nat × List Nat × Nat)) (D : Nat) (LAMN : Int) (Z : List (List Nat))
    (hZ : ∀ v ∈ Z, W v = 0)
    (hw : ∀ n, (n + 1) % Q = RS → CondDisjoint m n den (fun t => W (fe n t)))
    (hok : wits.all (fun x => decide ((x.1 + 1) % Q = RS) && witOK m x.1 x.2.1 x.2.2.1) = true)
    (hid : sortCheck Z
      (scaleLF (Q : Int) (keysLF fe wits) ++
        scaleLF LAMN (mapLF (fe (n0 + Q)) (phiLF m (n0 + Q)) ++ scaleLF (-1) (mapLF (fe n0) (phiLF m n0))))
      (scaleLF ((D : Int) * Q) (mapLF (fe n0) (phiLF m n0)) ++
        scaleLF (-((D : Int) * n0))
          (mapLF (fe (n0 + Q)) (phiLF m (n0 + Q)) ++ scaleLF (-1) (mapLF (fe n0) (phiLF m n0))))
      = true) :
    ∃ S : Int,
      (Q : Int) * S + LAMN * (phi m (n0 + Q) (fun t => W (fe (n0 + Q) t)) + -1 * phi m n0 (fun t => W (fe n0 t))) =
        (D : Int) * Q * phi m n0 (fun t => W (fe n0 t)) +
          -((D : Int) * n0) * (phi m (n0 + Q) (fun t => W (fe (n0 + Q) t)) + -1 * phi m n0 (fun t => W (fe n0 t))) ∧
      S ≤ (wsum wits : Int) * den := by
  refine ⟨evalLF W (keysLF fe wits), ?_, ?_⟩
  · have h1 := evalLF_eq_of_sortCheck W Z hZ _ _ hid
    simp only [evalLF_append, evalLF_scaleLF, evalLF_mapLF, ← phi_eq_evalLF] at h1
    exact h1
  · exact keysLF_le fe W m den (fun n => decide ((n + 1) % Q = RS)) (fun n hn => hw n (by simpa using hn)) wits hok

/-- Lemma 3.6 (ii) carries a bound with the slope of Φ from the first size `n0 ≥ m` of a class to every size
`n0 + M j` of the class. -/
theorem bound_all (T : Typed) (m n0 : Nat) (hn0 : m ≤ n0) (L A B : Int)
    (hslope : L * (phi m (n0 + T.M) (T.w (n0 + T.M)) - phi m n0 (T.w n0)) = A * T.M * T.den)
    (hbase : L * phi m n0 (T.w n0) ≤ (A * n0 + B) * T.den) :
    ∀ j : Nat, L * phi m (n0 + T.M * j) (T.w (n0 + T.M * j)) ≤ (A * ((n0 + T.M * j : Nat) : Int) + B) * T.den
  | 0 => by simpa using hbase
  | j + 1 => by
    have ih := bound_all T m n0 hn0 L A B hslope hbase j
    have hs := phi_step T m n0 (n0 + T.M * j) hn0 (by omega) (by simp [Nat.add_mul_mod_self_left])
    have e : n0 + T.M * (j + 1) = n0 + T.M * j + T.M := by rw [Nat.mul_succ]; omega
    rw [e]
    have hstep : L * phi m (n0 + T.M * j + T.M) (T.w (n0 + T.M * j + T.M)) =
        L * phi m (n0 + T.M * j) (T.w (n0 + T.M * j)) + A * T.M * T.den := by
      rw [← hslope, ← hs, Int.mul_sub]; omega
    rw [hstep]
    have e2 : (A * ((n0 + T.M * j + T.M : Nat) : Int) + B) * T.den =
        (A * ((n0 + T.M * j : Nat) : Int) + B) * T.den + A * T.M * T.den := by
      rw [show (A * ((n0 + T.M * j + T.M : Nat) : Int) + B) = (A * ((n0 + T.M * j : Nat) : Int) + B) + A * T.M by
        push_cast; rw [Int.mul_add]; omega, Int.add_mul]
    rw [e2]; omega

end LTP.Closed.Barrier
