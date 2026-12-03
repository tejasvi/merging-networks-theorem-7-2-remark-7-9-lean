module

public import LTP.Closed.M3.Pot
public import LTP.Closed.ChunkP4

@[expose] public section

namespace LTP.Closed.M3.K9_6

theorem piece0_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 0 0 = true := by decide +kernel
theorem piece1_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 1 0 = true := by decide +kernel
theorem piece1_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 1 1 = true := by decide +kernel
theorem piece2_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 2 0 = true := by decide +kernel
theorem piece2_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 2 1 = true := by decide +kernel
theorem piece2_2 : checkChunkPW4 0 8 4 (T.w 8) 9 6 2 2 = true := by decide +kernel
theorem piece3_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 3 0 = true := by decide +kernel
theorem piece3_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 3 1 = true := by decide +kernel
theorem piece3_2 : checkChunkPW4 0 8 4 (T.w 8) 9 6 3 2 = true := by decide +kernel
theorem piece3_3 : checkChunkPW4 0 8 4 (T.w 8) 9 6 3 3 = true := by decide +kernel
theorem piece4_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 4 0 = true := by decide +kernel
theorem piece4_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 4 1 = true := by decide +kernel
theorem piece4_2 : checkChunkPW4 0 8 4 (T.w 8) 9 6 4 2 = true := by decide +kernel
theorem piece4_3 : checkChunkPW4 0 8 4 (T.w 8) 9 6 4 3 = true := by decide +kernel
theorem piece4_4 : checkChunkPW4 0 8 4 (T.w 8) 9 6 4 4 = true := by decide +kernel
theorem piece5_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 0 = true := by decide +kernel
theorem piece5_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 1 = true := by decide +kernel
theorem piece5_2 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 2 = true := by decide +kernel
theorem piece5_3 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 3 = true := by decide +kernel
theorem piece5_4 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 4 = true := by decide +kernel
theorem piece5_5 : checkChunkPW4 0 8 4 (T.w 8) 9 6 5 5 = true := by decide +kernel
theorem piece6_0 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 0 = true := by decide +kernel
theorem piece6_1 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 1 = true := by decide +kernel
theorem piece6_2 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 2 = true := by decide +kernel
theorem piece6_3 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 3 = true := by decide +kernel
theorem piece6_4 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 4 = true := by decide +kernel
theorem piece6_5 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 5 = true := by decide +kernel
theorem piece6_6 : checkChunkPW4 0 8 4 (T.w 8) 9 6 6 6 = true := by decide +kernel

theorem part0 : checkChunkPW3 1 8 4 (T.w 8) 9 6 0 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece0_0)

theorem part1 : checkChunkPW3 1 8 4 (T.w 8) 9 6 1 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece1_0
  | 1, _ => exact piece1_1)

theorem part2 : checkChunkPW3 1 8 4 (T.w 8) 9 6 2 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece2_0
  | 1, _ => exact piece2_1
  | 2, _ => exact piece2_2)

theorem part3 : checkChunkPW3 1 8 4 (T.w 8) 9 6 3 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece3_0
  | 1, _ => exact piece3_1
  | 2, _ => exact piece3_2
  | 3, _ => exact piece3_3)

theorem part4 : checkChunkPW3 1 8 4 (T.w 8) 9 6 4 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece4_0
  | 1, _ => exact piece4_1
  | 2, _ => exact piece4_2
  | 3, _ => exact piece4_3
  | 4, _ => exact piece4_4)

theorem part5 : checkChunkPW3 1 8 4 (T.w 8) 9 6 5 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece5_0
  | 1, _ => exact piece5_1
  | 2, _ => exact piece5_2
  | 3, _ => exact piece5_3
  | 4, _ => exact piece5_4
  | 5, _ => exact piece5_5)

theorem part6 : checkChunkPW3 1 8 4 (T.w 8) 9 6 6 = true := checkChunkPW3_of_4 (fun v hv => by
  match v, hv with
  | 0, _ => exact piece6_0
  | 1, _ => exact piece6_1
  | 2, _ => exact piece6_2
  | 3, _ => exact piece6_3
  | 4, _ => exact piece6_4
  | 5, _ => exact piece6_5
  | 6, _ => exact piece6_6)

theorem chunk : checkChunkPW2 2 8 4 (T.w 8) 9 6 = true := checkChunkPW2_of_3 (fun z hz => by
  match z, hz with
  | 0, _ => exact part0
  | 1, _ => exact part1
  | 2, _ => exact part2
  | 3, _ => exact part3
  | 4, _ => exact part4
  | 5, _ => exact part5
  | 6, _ => exact part6)

end LTP.Closed.M3.K9_6
