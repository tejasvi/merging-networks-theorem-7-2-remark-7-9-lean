module

public import LTP.Closed.M3.Pot
public import LTP.Closed.ChunkP4

@[expose] public section

namespace LTP.Closed.M3.K6_1

theorem piece0_0 : checkChunkPW4 0 8 4 (T.w 8) 6 1 0 0 = true := by decide +kernel
theorem piece1_0 : checkChunkPW4 0 8 4 (T.w 8) 6 1 1 0 = true := by decide +kernel
theorem piece1_1 : checkChunkPW4 0 8 4 (T.w 8) 6 1 1 1 = true := by decide +kernel

theorem part0 : checkChunkPW3 1 8 4 (T.w 8) 6 1 0 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece0_0)

theorem part1 : checkChunkPW3 1 8 4 (T.w 8) 6 1 1 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece1_0
  | 1, _ => exact piece1_1)

theorem chunk : checkChunkPW2 2 8 4 (T.w 8) 6 1 = true := checkChunkPW2_of_3 (fun z hz => by
  match z, hz with
  | 0, _ => exact part0
  | 1, _ => exact part1)

end LTP.Closed.M3.K6_1
