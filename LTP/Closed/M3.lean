module

public import LTP.Closed.M3.K0_0
public import LTP.Closed.M3.K1_0
public import LTP.Closed.M3.K1_1
public import LTP.Closed.M3.K2_0
public import LTP.Closed.M3.K2_1
public import LTP.Closed.M3.K2_2
public import LTP.Closed.M3.K3_0
public import LTP.Closed.M3.K3_1
public import LTP.Closed.M3.K3_2
public import LTP.Closed.M3.K3_3
public import LTP.Closed.M3.K4_0
public import LTP.Closed.M3.K4_1
public import LTP.Closed.M3.K4_2
public import LTP.Closed.M3.K4_3
public import LTP.Closed.M3.K4_4
public import LTP.Closed.M3.K5_0
public import LTP.Closed.M3.K5_1
public import LTP.Closed.M3.K5_2
public import LTP.Closed.M3.K5_3
public import LTP.Closed.M3.K5_4
public import LTP.Closed.M3.K5_5
public import LTP.Closed.M3.K6_0
public import LTP.Closed.M3.K6_1
public import LTP.Closed.M3.K6_2
public import LTP.Closed.M3.K6_3
public import LTP.Closed.M3.K6_4
public import LTP.Closed.M3.K6_5
public import LTP.Closed.M3.K6_6
public import LTP.Closed.M3.K7_0
public import LTP.Closed.M3.K7_1
public import LTP.Closed.M3.K7_2
public import LTP.Closed.M3.K7_3
public import LTP.Closed.M3.K7_4
public import LTP.Closed.M3.K7_5
public import LTP.Closed.M3.K7_6
public import LTP.Closed.M3.K7_7
public import LTP.Closed.M3.K8_0
public import LTP.Closed.M3.K8_1
public import LTP.Closed.M3.K8_2
public import LTP.Closed.M3.K8_3
public import LTP.Closed.M3.K8_4
public import LTP.Closed.M3.K8_5
public import LTP.Closed.M3.K8_6
public import LTP.Closed.M3.K8_7
public import LTP.Closed.M3.K8_8
public import LTP.Closed.M3.K9_0
public import LTP.Closed.M3.K9_1
public import LTP.Closed.M3.K9_2
public import LTP.Closed.M3.K9_3
public import LTP.Closed.M3.K9_4
public import LTP.Closed.M3.K9_5
public import LTP.Closed.M3.K9_6
public import LTP.Closed.M3.K9_7
public import LTP.Closed.M3.K9_8
public import LTP.Closed.M3.K9_9
public import LTP.Closed.Phi

@[expose] public section

/-!
# Theorem 7.2 (three rows): `M(3, n) ≥ ⌈(7n+3)/4⌉` for every `n ≥ 8`

The potential is typed without residues (`M = 1`): for each kind it records whether the kind is active and, if so,
whether it touches the bottom and whether it touches the top (29 types, weights in quarters, `M3/Pot.lean`). The check
of all pairs at `n = 8 = 1·(2·3+3) - 1` covers every `n` (`condPlain_all`). It is split by the four entries
`x, y, z, v` of `f` (`LTP/Closed/M3/K<x>_<y>.lean`), so that each chunk is one short kernel check. `Phi_n = (7n+3)/4` for
`n ≥ 8` follows from `Phi_8 = 59/4`, `Phi_9 = 33/2` and `phi_step`.
-/

namespace LTP.Closed.M3

theorem chunk0 : checkChunkPW 3 8 4 (T.w 8) 0 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K0_0.chunk)

theorem chunk1 : checkChunkPW 3 8 4 (T.w 8) 1 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K1_0.chunk
  | 1, _ => exact K1_1.chunk)

theorem chunk2 : checkChunkPW 3 8 4 (T.w 8) 2 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K2_0.chunk
  | 1, _ => exact K2_1.chunk
  | 2, _ => exact K2_2.chunk)

theorem chunk3 : checkChunkPW 3 8 4 (T.w 8) 3 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K3_0.chunk
  | 1, _ => exact K3_1.chunk
  | 2, _ => exact K3_2.chunk
  | 3, _ => exact K3_3.chunk)

theorem chunk4 : checkChunkPW 3 8 4 (T.w 8) 4 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K4_0.chunk
  | 1, _ => exact K4_1.chunk
  | 2, _ => exact K4_2.chunk
  | 3, _ => exact K4_3.chunk
  | 4, _ => exact K4_4.chunk)

theorem chunk5 : checkChunkPW 3 8 4 (T.w 8) 5 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K5_0.chunk
  | 1, _ => exact K5_1.chunk
  | 2, _ => exact K5_2.chunk
  | 3, _ => exact K5_3.chunk
  | 4, _ => exact K5_4.chunk
  | 5, _ => exact K5_5.chunk)

theorem chunk6 : checkChunkPW 3 8 4 (T.w 8) 6 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K6_0.chunk
  | 1, _ => exact K6_1.chunk
  | 2, _ => exact K6_2.chunk
  | 3, _ => exact K6_3.chunk
  | 4, _ => exact K6_4.chunk
  | 5, _ => exact K6_5.chunk
  | 6, _ => exact K6_6.chunk)

theorem chunk7 : checkChunkPW 3 8 4 (T.w 8) 7 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K7_0.chunk
  | 1, _ => exact K7_1.chunk
  | 2, _ => exact K7_2.chunk
  | 3, _ => exact K7_3.chunk
  | 4, _ => exact K7_4.chunk
  | 5, _ => exact K7_5.chunk
  | 6, _ => exact K7_6.chunk
  | 7, _ => exact K7_7.chunk)

theorem chunk8 : checkChunkPW 3 8 4 (T.w 8) 8 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K8_0.chunk
  | 1, _ => exact K8_1.chunk
  | 2, _ => exact K8_2.chunk
  | 3, _ => exact K8_3.chunk
  | 4, _ => exact K8_4.chunk
  | 5, _ => exact K8_5.chunk
  | 6, _ => exact K8_6.chunk
  | 7, _ => exact K8_7.chunk
  | 8, _ => exact K8_8.chunk)

theorem chunk9 : checkChunkPW 3 8 4 (T.w 8) 9 = true := checkChunkPW_of_2 (fun y hy => by
  match y, hy with
  | 0, _ => exact K9_0.chunk
  | 1, _ => exact K9_1.chunk
  | 2, _ => exact K9_2.chunk
  | 3, _ => exact K9_3.chunk
  | 4, _ => exact K9_4.chunk
  | 5, _ => exact K9_5.chunk
  | 6, _ => exact K9_6.chunk
  | 7, _ => exact K9_7.chunk
  | 8, _ => exact K9_8.chunk
  | 9, _ => exact K9_9.chunk)

theorem all_chunks : ∀ x, x < 8 + 2 → checkChunkPW 3 8 4 (T.w 8) x = true := by
  intro x hx
  match x, hx with
  | 0, _ => exact chunk0
  | 1, _ => exact chunk1
  | 2, _ => exact chunk2
  | 3, _ => exact chunk3
  | 4, _ => exact chunk4
  | 5, _ => exact chunk5
  | 6, _ => exact chunk6
  | 7, _ => exact chunk7
  | 8, _ => exact chunk8
  | 9, _ => exact chunk9

theorem base : CondPlain 3 8 T.den (T.w 8) := chunksPW_sound all_chunks

theorem cond (n : Nat) : CondPlain 3 n T.den (T.w n) :=
  condPlain_all T 3 8 (by decide) (by decide) base n (by simp [T, Nat.mod_one])

theorem phi_8 : phi 3 8 (T.w 8) = 59 := by decide +kernel
theorem phi_9 : phi 3 9 (T.w 9) = 66 := by decide +kernel

theorem phi_ge : ∀ k, phi 3 (8 + k) (T.w (8 + k)) = 7 * (8 + k) + 3
  | 0 => phi_8
  | k + 1 => by
    have hs := phi_step T 3 8 (8 + k) (by decide) (by omega) (by simp [T, Nat.mod_one])
    have hM : T.M = 1 := rfl
    rw [hM, phi_9, phi_8, phi_ge k] at hs
    rw [show 8 + (k + 1) = 8 + k + 1 by omega]
    omega

/-- Theorem 7.2: every network that merges `3` and `n ≥ 8` inputs has at least `⌈(7n+3)/4⌉` comparators. -/
theorem M3_lower (n : Nat) (hn : 8 ≤ n) : ∀ N : Network (3 + n), Merges 3 n N → (7 * n + 6) / 4 ≤ N.length := by
  intro N hN
  have h := lower_bound_plain 3 n T.den (T.w n) (cond n) (by decide) N hN
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 + k := ⟨n - 8, by omega⟩
  rw [phi_ge k] at h
  have hd : T.den = 4 := rfl
  rw [hd] at h
  omega

end LTP.Closed.M3
