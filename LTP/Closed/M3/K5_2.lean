module

public import LTP.Closed.M3.Pot
public import LTP.Closed.ChunkP4

@[expose] public section

namespace LTP.Closed.M3.K5_2

theorem piece0_0 : checkChunkPW4 0 8 4 (T.w 8) 5 2 0 0 = true := by decide +kernel
theorem piece1_0 : checkChunkPW4 0 8 4 (T.w 8) 5 2 1 0 = true := by decide +kernel
theorem piece1_1 : checkChunkPW4 0 8 4 (T.w 8) 5 2 1 1 = true := by decide +kernel
theorem piece2_0 : checkChunkPW4 0 8 4 (T.w 8) 5 2 2 0 = true := by decide +kernel
theorem piece2_1 : checkChunkPW4 0 8 4 (T.w 8) 5 2 2 1 = true := by decide +kernel
theorem piece2_2 : checkChunkPW4 0 8 4 (T.w 8) 5 2 2 2 = true := by decide +kernel

theorem part0 : checkChunkPW3 1 8 4 (T.w 8) 5 2 0 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece0_0)

theorem part1 : checkChunkPW3 1 8 4 (T.w 8) 5 2 1 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece1_0
  | 1, _ => exact piece1_1)

theorem part2 : checkChunkPW3 1 8 4 (T.w 8) 5 2 2 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece2_0
  | 1, _ => exact piece2_1
  | 2, _ => exact piece2_2)

theorem chunk : checkChunkPW2 2 8 4 (T.w 8) 5 2 = true := checkChunkPW2_of_3 (fun z hz => by
  match z, hz with
  | 0, _ => exact part0
  | 1, _ => exact part1
  | 2, _ => exact part2)

end LTP.Closed.M3.K5_2
