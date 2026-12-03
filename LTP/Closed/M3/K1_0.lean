module

public import LTP.Closed.M3.Pot
public import LTP.Closed.ChunkP4

@[expose] public section

namespace LTP.Closed.M3.K1_0

theorem piece0_0 : checkChunkPW4 0 8 4 (T.w 8) 1 0 0 0 = true := by decide +kernel

theorem part0 : checkChunkPW3 1 8 4 (T.w 8) 1 0 0 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece0_0)

theorem chunk : checkChunkPW2 2 8 4 (T.w 8) 1 0 = true := checkChunkPW2_of_3 (fun z hz => by
  match z, hz with
  | 0, _ => exact part0)

end LTP.Closed.M3.K1_0
