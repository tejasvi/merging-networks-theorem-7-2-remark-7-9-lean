module

public import LTP.Chunked
public import LTP.Checker

@[expose] public section

/-!
# The chunked plain check for an arbitrary weight function

The plain analogue of `checkChunk1W`: chunk `x` tests every staircase `f` with first entry `x` against every `g` with
first entry `≤ x`. The plain pair condition is symmetric in `f` and `g`, so the chunks together cover every pair.
-/

namespace LTP.Closed

theorem condOK_comm (den : Int) (w : List Nat → Int) (f g : List Nat) : condOK den w f g = condOK den w g f := by
  unfold condOK
  rw [comparable_comm, pmin_comm, pmax_comm]
  have e : w (pmin g f) + w (pmax g f) - w f - w g = w (pmin g f) + w (pmax g f) - w g - w f := by omega
  rw [e]

def checkChunkPW (a b : Nat) (den : Int) (w : List Nat → Int) (x : Nat) : Bool :=
  (chunkF a x).all (fun f => (allStairs a b).all (fun g =>
    !(decide (g.headD 0 ≤ x)) || condOK den w f g))

theorem chunksPW_sound {a b : Nat} {den : Int} {w : List Nat → Int}
    (h : ∀ x, x < b + 2 → checkChunkPW a b den w x = true) : CondPlain a b den w := by
  intro f g hf hg hc
  obtain ⟨x, r, hx, hfe, hfm⟩ := mem_chunk_of_valid hf
  obtain ⟨y, s, hy, hge, hgm⟩ := mem_chunk_of_valid hg
  have key : condOK den w f g = true := by
    by_cases hyx : y ≤ x
    · have h1 := List.all_eq_true.mp (h x hx) f hfm
      have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
      rw [hge] at h2 ⊢
      simpa [hyx] using h2
    · have h1 := List.all_eq_true.mp (h y hy) g hgm
      have h2 := List.all_eq_true.mp h1 f (mem_allStairs hf)
      have hxy : x ≤ y := by omega
      rw [hfe] at h2 ⊢
      rw [condOK_comm]
      simpa [hxy] using h2
  unfold condOK at key
  rw [hc, Bool.false_or] at key
  exact of_decide_eq_true key

end LTP.Closed
