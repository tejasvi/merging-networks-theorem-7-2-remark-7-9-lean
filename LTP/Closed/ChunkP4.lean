module

public import LTP.Closed.ChunkP3

@[expose] public section

/-!
# Chunks of the plain check split by the fourth entry

Chunk `(x, y, z, v)` tests the staircases `f` that start with `x, y, z, v`; the chunks `(x, y, z, v)` with `v ≤ z`
together give chunk `(x, y, z)` of `checkChunkPW3`. For `M(3, n)` each of these chunks holds one staircase `f`.
-/

namespace LTP.Closed

/-- The staircases with first entries `x, y, z, v` (for `M(a'''+3, b)`). -/
def chunkF4 (a''' x y z v : Nat) : List (List Nat) := (stairsFrom a''' v).map (fun r => x :: y :: z :: v :: r)

/-- Chunk `(x, y, z, v)`: every `f` starting with `x, y, z, v` against every `g` with first entry `≤ x`. -/
def checkChunkPW4 (a''' b : Nat) (den : Int) (w : List Nat → Int) (x y z v : Nat) : Bool :=
  (chunkF4 a''' x y z v).all (fun f => (allStairs (a''' + 1 + 1 + 1) b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOK den w f g))

/-- Chunk `(x, y, z)` follows from the chunks `(x, y, z, v)` with `v ≤ z`. -/
theorem checkChunkPW3_of_4 {a''' b : Nat} {den : Int} {w : List Nat → Int} {x y z : Nat}
    (h : ∀ v, v < z + 1 → checkChunkPW4 a''' b den w x y z v = true) :
    checkChunkPW3 (a''' + 1) b den w x y z = true := by
  unfold checkChunkPW3 chunkF3
  apply List.all_eq_true.mpr
  intro f hf
  simp only [stairsFrom, List.mem_map, List.mem_flatMap, List.mem_range] at hf
  obtain ⟨t, ⟨v, hv, r, hr, rfl⟩, rfl⟩ := hf
  exact List.all_eq_true.mp (h v hv) (x :: y :: z :: v :: r) (List.mem_map.mpr ⟨r, hr, rfl⟩)

end LTP.Closed
