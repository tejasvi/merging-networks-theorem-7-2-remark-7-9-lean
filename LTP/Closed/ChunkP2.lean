module

public import LTP.Closed.ChunkP

@[expose] public section

/-!
# Finer chunks of the plain check

Chunk `(x, y)` tests the staircases `f` that start with `x, y`; the chunks `(x, y)` with `y ≤ x` together give chunk
`x` of `checkChunkPW`. Used where one chunk `x` would be too long for a single kernel check.
-/

namespace LTP.Closed

/-- Chunk `(x, y)`: every `f` starting with `x, y` against every `g` with first entry `≤ x`. -/
def checkChunkPW2 (a' b : Nat) (den : Int) (w : List Nat → Int) (x y : Nat) : Bool :=
  (chunkF2 a' x y).all (fun f => (allStairs (a' + 1) b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOK den w f g))

/-- Chunk `x` follows from the chunks `(x, y)` with `y ≤ x`. -/
theorem checkChunkPW_of_2 {a' b : Nat} {den : Int} {w : List Nat → Int} {x : Nat}
    (h : ∀ y, y < x + 1 → checkChunkPW2 a' b den w x y = true) : checkChunkPW (a' + 1) b den w x = true := by
  unfold checkChunkPW chunkF
  apply List.all_eq_true.mpr
  intro f hf
  simp only [stairsFrom, List.mem_map, List.mem_flatMap, List.mem_range] at hf
  obtain ⟨t, ⟨y, hy, r, hr, rfl⟩, rfl⟩ := hf
  exact List.all_eq_true.mp (h y hy) (x :: y :: r) (List.mem_map.mpr ⟨r, hr, rfl⟩)

end LTP.Closed
