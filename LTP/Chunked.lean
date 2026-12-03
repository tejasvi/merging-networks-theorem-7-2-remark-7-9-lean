module

public import LTP.Disjoint

@[expose] public section

/-!
# Chunked, unordered disjoint check

The pair condition is symmetric in `f` and `g`, so it suffices to test the pairs with `head g ≤ head f`. The test is
split by `head f = x` (`x = 0, …, b+1`), one `native_decide` theorem per chunk, so that large certificates can be
checked chunk by chunk (each chunk a separate module and job).
-/

namespace LTP

/-- The staircases with first entry `x`. -/
def chunkF (a x : Nat) : List (List Nat) := (stairsFrom a x).map (fun t => x :: t)

theorem mem_chunk_of_valid {a b : Nat} {f : List Nat} (hf : validStair a b f) :
    ∃ x r, x < b + 2 ∧ f = x :: r ∧ f ∈ chunkF a x := by
  have h := mem_allStairs hf
  unfold allStairs stairsFrom at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨x, hx, r, hr, rfl⟩ := h
  exact ⟨x, r, hx, rfl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩

theorem comparable_comm (f g : List Nat) : comparable f g = comparable g f := by
  unfold comparable; exact Bool.or_comm _ _

theorem commonStep_comm (a b : Nat) (f g : List Nat) : commonStep a b f g = commonStep a b g f := by
  unfold commonStep
  have h1 : (fun (i : Nat) => f[i]! == g[i]! && decide (1 ≤ f[i]!) && decide (f[i]! ≤ b)) =
      (fun (i : Nat) => g[i]! == f[i]! && decide (1 ≤ g[i]!) && decide (g[i]! ≤ b)) := by
    funext i
    by_cases h : f[i]! = g[i]!
    · simp [h]
    · have h' : g[i]! ≠ f[i]! := fun e => h e.symm
      rw [beq_false_of_ne h, beq_false_of_ne h']
      rfl
  have h2 : (fun (i : Nat) => decide (max f[i+1]! g[i+1]! < min (min f[i]! g[i]!) (b + 1))) =
      (fun (i : Nat) => decide (max g[i+1]! f[i+1]! < min (min g[i]! f[i]!) (b + 1))) := by
    funext i
    rw [Nat.max_comm, Nat.min_comm (f[i]!)]
  rw [h1, h2]

theorem condOKd_comm (a b : Nat) (den : Int) (w : List Nat → Int) (f g : List Nat) :
    condOKd a b den w f g = condOKd a b den w g f := by
  unfold condOKd
  rw [comparable_comm, commonStep_comm, pmin_comm, pmax_comm]
  have e : w (pmin g f) + w (pmax g f) - w f - w g = w (pmin g f) + w (pmax g f) - w g - w f := by omega
  rw [e]

/-- Chunk `x`: every `f` with first entry `x` against every `g` with first entry `≤ x`. -/
def checkChunkD (a b : Nat) (den : Int) (wt : Array Int) (x : Nat) : Bool :=
  (chunkF a x).all (fun f => (allStairs a b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOKd a b den (wfun b wt) f g))

theorem chunks_sound {a b : Nat} {den : Int} {wt : Array Int}
    (h : ∀ x, x < b + 2 → checkChunkD a b den wt x = true) : CondDisjoint a b den (wfun b wt) := by
  intro f g hf hg hc hs
  obtain ⟨x, r, hx, hfe, hfm⟩ := mem_chunk_of_valid hf
  obtain ⟨y, s, hy, hge, hgm⟩ := mem_chunk_of_valid hg
  have key : condOKd a b den (wfun b wt) f g = true := by
    by_cases hyx : y ≤ x
    · have h1 := List.all_eq_true.mp (h x hx) f hfm
      have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
      rw [hge] at h2 ⊢
      simpa [hyx] using h2
    · have h1 := List.all_eq_true.mp (h y hy) g hgm
      have h2 := List.all_eq_true.mp h1 f (mem_allStairs hf)
      have hxy : x ≤ y := by omega
      rw [hfe] at h2 ⊢
      rw [condOKd_comm]
      simpa [hxy] using h2
  unfold condOKd at key
  rw [hc, hs, Bool.false_or, Bool.false_or] at key
  exact of_decide_eq_true key

/-- The staircases with first entries `x, y` (for `M(a'+1, b)`). -/
def chunkF2 (a' x y : Nat) : List (List Nat) := (stairsFrom a' y).map (fun r => x :: y :: r)

theorem mem_chunk2_of_valid {a' b : Nat} {f : List Nat} (hf : validStair (a' + 1) b f) :
    ∃ x y r, x < b + 2 ∧ y < x + 1 ∧ f = x :: y :: r ∧ f ∈ chunkF2 a' x y := by
  have h := mem_allStairs hf
  unfold allStairs stairsFrom at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨x, hx, t, ht, rfl⟩ := h
  unfold stairsFrom at ht
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨y, hy, r, hr, rfl⟩ := ht
  exact ⟨x, y, r, hx, hy, rfl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩

/-- Chunk `(x, y)`: every `f` starting with `x, y` against every `g` with first entry `≤ x`. -/
def checkChunk2D (a' b : Nat) (den : Int) (wt : Array Int) (x y : Nat) : Bool :=
  (chunkF2 a' x y).all (fun f => (allStairs (a' + 1) b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOKd (a' + 1) b den (wfun b wt) f g))

theorem chunks2_sound {a' b : Nat} {den : Int} {wt : Array Int}
    (h : ∀ x y, x < b + 2 → y < x + 1 → checkChunk2D a' b den wt x y = true) :
    CondDisjoint (a' + 1) b den (wfun b wt) := by
  intro f g hf hg hc hs
  obtain ⟨x, y, r, hx, hy, hfe, hfm⟩ := mem_chunk2_of_valid hf
  obtain ⟨x', y', r', hx', hy', hge, hgm⟩ := mem_chunk2_of_valid hg
  have key : condOKd (a' + 1) b den (wfun b wt) f g = true := by
    by_cases hle : x' ≤ x
    · have h1 := List.all_eq_true.mp (h x y hx hy) f hfm
      have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
      rw [hge] at h2 ⊢
      simpa [hle] using h2
    · have h1 := List.all_eq_true.mp (h x' y' hx' hy') g hgm
      have h2 := List.all_eq_true.mp h1 f (mem_allStairs hf)
      have hxy : x ≤ x' := by omega
      rw [hfe] at h2 ⊢
      rw [condOKd_comm]
      simpa [hxy] using h2
  unfold condOKd at key
  rw [hc, hs, Bool.false_or, Bool.false_or] at key
  exact of_decide_eq_true key

end LTP
