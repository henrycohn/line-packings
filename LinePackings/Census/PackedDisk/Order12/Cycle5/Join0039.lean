module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0156
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0157
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0158
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0159
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0036
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0037
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0038

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a6240 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6240 ⟨trivial, a6239, trivial⟩

theorem a6241 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0156.g6241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6242 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0156.g6242 ⟨a6241, a6240, trivial, a6235, trivial, trivial⟩

theorem a6243 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6243 ⟨trivial, trivial, trivial, trivial⟩

theorem a6244 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0156.g6244 ⟨trivial, trivial, a6243, trivial⟩

theorem a6245 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6245 ⟨trivial, trivial, trivial, trivial⟩

theorem a6246 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0156.g6247 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6248 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6248 ⟨trivial, a6247, trivial⟩

theorem a6249 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0156.g6249 ⟨trivial, trivial, a6248, trivial⟩

theorem a6250 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6250 ⟨trivial, a6249, trivial⟩

theorem a6251 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0156.g6251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6252 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0156.g6252 ⟨a6251, a6250, trivial, a6246, trivial, trivial⟩

theorem a6253 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6253 ⟨trivial, a6252, trivial⟩

theorem a6254 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0156.g6254 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6255 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0156.g6255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6254, trivial⟩

theorem a6256 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0156.g6256 ⟨a6255, a6253, a6245, a6244, trivial, trivial, trivial, trivial, a6242, trivial⟩

theorem a6257 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0156.g6257 ⟨a6256, a6233, a6203, a6200, a6188, trivial, trivial, a6184, trivial⟩

theorem a6258 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0156.g6258 ⟨a6257, a6150, a6064, trivial, trivial⟩

theorem a6259 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6259 ⟨trivial, trivial, trivial, trivial⟩

theorem a6260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6260 ⟨trivial, trivial, trivial, trivial⟩

theorem a6261 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0156.g6261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6260, trivial⟩

theorem a6262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0156.g6262 ⟨a6261, trivial, trivial, trivial⟩

theorem a6263 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6263 ⟨trivial, a6262, trivial⟩

theorem a6264 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6265 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6266 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6266 ⟨trivial, a6265, trivial⟩

theorem a6267 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0156.g6267 ⟨trivial, a6266, trivial, trivial, trivial, trivial, trivial, a6264, trivial⟩

theorem a6268 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0156.g6268 ⟨a6267, a6263, a6259, trivial, trivial⟩

theorem a6269 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6269 ⟨trivial, a6268, trivial⟩

theorem a6270 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6270 ⟨a6269, a6258, trivial⟩

theorem a6271 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6271 ⟨trivial, trivial, trivial, trivial⟩

theorem a6272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0156.g6272 ⟨trivial, trivial, trivial, trivial, a6271, trivial⟩

theorem a6273 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6273 ⟨trivial, trivial, trivial, trivial⟩

theorem a6274 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6274 ⟨trivial, a6273, trivial⟩

theorem a6275 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0156.g6275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6276 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0156.g6276 ⟨a6275, a6274, trivial, a6272, trivial⟩

theorem a6277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6278 ⟨trivial, a6277, trivial⟩

theorem a6279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6279 ⟨trivial, a6278, trivial⟩

theorem a6280 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6280 ⟨trivial, a6279, trivial⟩

theorem a6281 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0157.g6281 ⟨trivial, trivial, trivial, trivial, a6280, trivial⟩

theorem a6282 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6283 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0157.g6283 ⟨a6282, a6281, trivial⟩

theorem a6284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0157.g6285 ⟨trivial, trivial, trivial, a6284, trivial⟩

theorem a6286 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6286 ⟨trivial, a6285, trivial⟩

theorem a6287 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0157.g6287 ⟨trivial, trivial, a6286, trivial⟩

theorem a6288 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6288 ⟨trivial, trivial, trivial⟩

theorem a6289 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6289 ⟨trivial, trivial, trivial⟩

theorem a6290 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6290 ⟨trivial, a6289, trivial⟩

theorem a6291 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0157.g6291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6292 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0157.g6292 ⟨a6291, a6290, trivial, a6288, trivial, trivial, a6287, trivial⟩

theorem a6293 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0157.g6293 ⟨a6292, a6283, trivial, trivial⟩

theorem a6294 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6294 ⟨trivial, a6293, trivial⟩

theorem a6295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6296 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6296 ⟨trivial, a6295, trivial⟩

theorem a6297 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0157.g6297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6298 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0157.g6298 ⟨a6297, trivial, a6296, trivial, trivial⟩

theorem a6299 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6300 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0157.g6300 ⟨trivial, trivial, trivial, a6299, trivial⟩

theorem a6301 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6301 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6303 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0157.g6303 ⟨trivial, trivial, a6302, trivial⟩

theorem a6304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0157.g6304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6305 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6305 ⟨trivial, a6304, trivial⟩

theorem a6306 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6306 ⟨trivial, a6305, trivial⟩

theorem a6307 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6307 ⟨trivial, a6306, trivial⟩

theorem a6308 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0157.g6308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6309 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0157.g6309 ⟨a6308, a6307, a6303, trivial, trivial⟩

theorem a6310 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6310 ⟨trivial, a6309, trivial⟩

theorem a6311 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0157.g6311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6312 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1022 Block0157.g6312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6311, trivial⟩

theorem a6313 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 78 Block0157.g6313 ⟨a6312, a6310, trivial, a6301, a6300, trivial, trivial, trivial, a6298, trivial⟩

theorem a6314 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0157.g6314 ⟨a6313, a6294, a6276, trivial, trivial⟩

theorem a6315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6316 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0157.g6316 ⟨a6315, trivial⟩

theorem a6317 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0157.g6317 ⟨a6316, trivial⟩

theorem a6318 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6319 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6320 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0158.g6320 ⟨a6319, trivial⟩

theorem a6321 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0158.g6321 ⟨trivial, a6320, a6318, trivial⟩

theorem a6322 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0158.g6322 ⟨a6321, a6317, trivial⟩

theorem a6323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6324 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0158.g6324 ⟨trivial, trivial, trivial, a6323, trivial⟩

theorem a6325 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6326 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0158.g6326 ⟨a6325, trivial, trivial, trivial⟩

theorem a6327 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6327 ⟨trivial, trivial, a6326, trivial⟩

theorem a6328 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0158.g6328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6329 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6330 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0158.g6330 ⟨a6329, trivial, a6328, trivial⟩

theorem a6331 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0158.g6332 ⟨trivial, trivial, trivial, trivial, a6331, trivial⟩

theorem a6333 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6333 ⟨trivial, a6332, trivial⟩

theorem a6334 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6334 ⟨trivial, trivial, a6333, trivial⟩

theorem a6335 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0158.g6335 ⟨trivial, trivial, trivial, trivial⟩

theorem a6336 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0158.g6336 ⟨trivial, trivial, trivial, trivial⟩

theorem a6337 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0158.g6337 ⟨trivial, trivial, trivial, trivial⟩

theorem a6338 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6338 ⟨trivial, a6337, trivial⟩

theorem a6339 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0158.g6339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6340 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 22 Block0158.g6340 ⟨a6339, a6338, a6336, trivial, a6335, trivial, trivial, a6334, trivial⟩

theorem a6341 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0158.g6341 ⟨a6340, trivial, a6330, trivial, trivial⟩

theorem a6342 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6342 ⟨trivial, a6341, trivial⟩

theorem a6343 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0158.g6343 ⟨trivial, trivial, trivial, trivial⟩

theorem a6344 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0158.g6344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6345 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0158.g6345 ⟨a6344, trivial, trivial, a6343, trivial, trivial⟩

theorem a6346 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6347 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6348 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6348 ⟨trivial, trivial, a6347, trivial⟩

theorem a6349 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6350 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0158.g6350 ⟨trivial, trivial, trivial⟩

theorem a6351 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6351 ⟨trivial, trivial, a6350, trivial⟩

theorem a6352 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6352 ⟨trivial, a6351, trivial⟩

theorem a6353 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0158.g6353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6354 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0158.g6354 ⟨a6353, a6352, trivial, a6349, trivial, trivial⟩

theorem a6355 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6355 ⟨trivial, a6354, trivial⟩

theorem a6356 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0158.g6356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6357 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0158.g6357 ⟨a6356, a6355, a6348, trivial, a6346, trivial, trivial, trivial, a6345, trivial⟩

theorem a6358 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0158.g6358 ⟨a6357, a6342, a6327, a6324, trivial, trivial⟩

theorem a6359 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0158.g6359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6360 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6360 ⟨trivial, a6359, trivial⟩

theorem a6361 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6361 ⟨a6360, a6358, trivial⟩

theorem a6362 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0159.g6362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6363 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0159.g6363 ⟨trivial, trivial, trivial, trivial⟩

theorem a6364 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0159.g6364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6365 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0159.g6365 ⟨a6364, trivial, a6363, trivial, trivial⟩

theorem a6366 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6366 ⟨trivial, a6365, trivial⟩

theorem a6367 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0159.g6367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6368 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0159.g6368 ⟨a6367, a6366, trivial, a6362, trivial, trivial⟩

theorem a6369 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0159.g6369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6370 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0159.g6370 ⟨a6369, trivial, trivial, trivial, trivial, trivial⟩

theorem a6371 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6371 ⟨trivial, a6370, trivial⟩

theorem a6372 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0159.g6372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6373 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0159.g6373 ⟨a6372, a6371, trivial, trivial, trivial, trivial, trivial⟩

theorem a6374 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6374 ⟨trivial, a6373, trivial⟩

theorem a6375 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6376 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0159.g6376 ⟨a6375, a6374, trivial, trivial, trivial, trivial, a6368, trivial⟩

theorem a6377 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0159.g6377 ⟨a6376, a6361, a6322, trivial, trivial, trivial, a6314, trivial⟩

theorem a6378 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0159.g6378 ⟨a6377, a6270, a6033, trivial, trivial, a6013, trivial⟩

theorem a6379 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0159.g6379 ⟨a6378, a5815, trivial, trivial⟩

theorem a6380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0159.g6380 ⟨trivial, trivial, trivial, trivial⟩

theorem a6381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6381 ⟨trivial, a6380, trivial⟩

theorem a6382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0159.g6382 ⟨a6381, trivial⟩

theorem a6383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0159.g6383 ⟨trivial, trivial, trivial, trivial⟩

theorem a6384 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0159.g6384 ⟨trivial, trivial, trivial, trivial⟩

theorem a6385 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6385 ⟨trivial, a6384, trivial⟩

theorem a6386 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0159.g6386 ⟨trivial, a6385, a6383, trivial⟩

theorem a6387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6387 ⟨a6386, a6382, trivial⟩

theorem a6388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0159.g6388 ⟨trivial, trivial, trivial⟩

theorem a6389 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0159.g6389 ⟨trivial, trivial, trivial⟩

theorem a6390 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6391 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0159.g6391 ⟨a6390, trivial, a6389, trivial⟩

theorem a6392 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0159.g6392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6393 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0159.g6393 ⟨trivial, trivial, trivial, trivial, trivial, a6392, trivial⟩

theorem a6394 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0159.g6394 ⟨a6393, trivial, trivial, trivial, trivial, a6391, trivial⟩

theorem a6395 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0159.g6395 ⟨a6394, a6388, trivial, trivial⟩

theorem a6396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6396 ⟨trivial, a6395, trivial⟩

theorem a6397 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0159.g6397 ⟨trivial, trivial, trivial, trivial⟩

theorem a6398 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6398 ⟨a6397, a6396, trivial⟩

theorem a6399 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0159.g6399 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
