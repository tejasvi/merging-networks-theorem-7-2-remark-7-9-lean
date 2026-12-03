module

public import LTP.Closed.ChunkP2

@[expose] public section

/-!
# Chunks of the plain check split by the third entry

Chunk `(x, y, z)` tests the staircases `f` that start with `x, y, z`; the chunks `(x, y, z)` with `z ≤ y` together
give chunk `(x, y)` of `checkChunkPW2`. With these, every kernel check of Theorem 7.2 is short.
-/

namespace LTP.Closed

/-- The staircases with first entries `x, y, z` (for `M(a''+2, b)`). -/
def chunkF3 (a'' x y z : Nat) : List (List Nat) := (stairsFrom a'' z).map (fun r => x :: y :: z :: r)

/-- Chunk `(x, y, z)`: every `f` starting with `x, y, z` against every `g` with first entry `≤ x`. -/
def checkChunkPW3 (a'' b : Nat) (den : Int) (w : List Nat → Int) (x y z : Nat) : Bool :=
  (chunkF3 a'' x y z).all (fun f => (allStairs (a'' + 1 + 1) b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOK den w f g))

/-- Chunk `(x, y)` follows from the chunks `(x, y, z)` with `z ≤ y`. -/
theorem checkChunkPW2_of_3 {a'' b : Nat} {den : Int} {w : List Nat → Int} {x y : Nat}
    (h : ∀ z, z < y + 1 → checkChunkPW3 a'' b den w x y z = true) :
    checkChunkPW2 (a'' + 1) b den w x y = true := by
  unfold checkChunkPW2 chunkF2
  apply List.all_eq_true.mpr
  intro f hf
  simp only [stairsFrom, List.mem_map, List.mem_flatMap, List.mem_range] at hf
  obtain ⟨t, ⟨z, hz, r, hr, rfl⟩, rfl⟩ := hf
  exact List.all_eq_true.mp (h z hz) (x :: y :: z :: r) (List.mem_map.mpr ⟨r, hr, rfl⟩)

end LTP.Closed
