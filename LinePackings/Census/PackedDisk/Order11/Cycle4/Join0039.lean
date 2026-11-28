module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0156
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0157
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0158
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0159
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0038

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a6240 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0156.g6240 ⟨a6239, trivial, trivial, trivial⟩

theorem a6241 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6241 ⟨trivial, a6240, trivial⟩

theorem a6242 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0156.g6242 ⟨trivial, a6241, trivial, trivial, trivial⟩

theorem a6243 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6243 ⟨trivial, a6242, trivial⟩

theorem a6244 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0156.g6244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6245 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0156.g6245 ⟨a6244, a6243, trivial, trivial, trivial, a6238, trivial⟩

theorem a6246 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0156.g6246 ⟨a6245, trivial, a6237, trivial⟩

theorem a6247 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6247 ⟨a6246, a6235, trivial⟩

theorem a6248 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6248 ⟨trivial, trivial, trivial, trivial⟩

theorem a6249 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6249 ⟨trivial, a6248, trivial⟩

theorem a6250 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0156.g6250 ⟨trivial, a6249, trivial, trivial, trivial⟩

theorem a6251 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0156.g6251 ⟨a6250, trivial, trivial⟩

theorem a6252 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6252 ⟨trivial, a6251, trivial⟩

theorem a6253 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0156.g6253 ⟨a6252, trivial⟩

theorem a6254 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6254 ⟨a6253, a6247, trivial⟩

theorem a6255 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6255 ⟨a6254, a6188, trivial⟩

theorem a6256 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6257 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0156.g6257 ⟨a6256, trivial, trivial, trivial⟩

theorem a6258 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6259 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6259 ⟨a6258, a6257, trivial⟩

theorem a6260 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6260 ⟨trivial, a6259, trivial⟩

theorem a6261 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0156.g6261 ⟨a6260, trivial⟩

theorem a6262 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6263 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0156.g6263 ⟨a6262, trivial, trivial, trivial⟩

theorem a6264 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0156.g6264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6265 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0156.g6265 ⟨a6264, trivial, trivial, trivial, trivial⟩

theorem a6266 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6266 ⟨a6265, a6263, trivial⟩

theorem a6267 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6267 ⟨trivial, a6266, trivial⟩

theorem a6268 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6268 ⟨trivial, trivial, trivial, trivial⟩

theorem a6269 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6269 ⟨a6268, a6267, trivial⟩

theorem a6270 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0156.g6270 ⟨a6269, a6261, trivial⟩

theorem a6271 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0156.g6271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6272 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0156.g6272 ⟨a6271, trivial, trivial, trivial⟩

theorem a6273 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0156.g6273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6274 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0156.g6274 ⟨a6273, trivial, a6272, trivial⟩

theorem a6275 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0156.g6275 ⟨trivial, trivial, a6274, trivial⟩

theorem a6276 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0156.g6276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6277 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0156.g6277 ⟨a6276, trivial, trivial⟩

theorem a6278 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0156.g6278 ⟨trivial, a6277, trivial⟩

theorem a6279 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0156.g6279 ⟨trivial, trivial, trivial, trivial⟩

theorem a6280 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6280 ⟨trivial, trivial, trivial⟩

theorem a6281 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0157.g6281 ⟨trivial, a6280, trivial, trivial, a6279, trivial⟩

theorem a6282 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0157.g6282 ⟨a6281, a6278, trivial, trivial⟩

theorem a6283 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6283 ⟨trivial, a6282, trivial⟩

theorem a6284 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0157.g6284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6285 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0157.g6285 ⟨a6284, a6283, a6275, trivial⟩

theorem a6286 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0157.g6286 ⟨trivial, trivial, trivial, trivial⟩

theorem a6287 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0157.g6287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6288 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0157.g6288 ⟨trivial, trivial, a6287, trivial⟩

theorem a6289 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6289 ⟨trivial, a6288, trivial⟩

theorem a6290 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6291 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0157.g6291 ⟨a6290, a6289, trivial, trivial, trivial, trivial⟩

theorem a6292 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0157.g6292 ⟨a6291, a6286, trivial, trivial⟩

theorem a6293 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0157.g6293 ⟨trivial, trivial, trivial, trivial⟩

theorem a6294 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0157.g6294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6295 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0157.g6295 ⟨a6294, trivial, trivial, a6293, trivial⟩

theorem a6296 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0157.g6296 ⟨a6295, a6292, trivial⟩

theorem a6297 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6298 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0157.g6298 ⟨a6297, trivial, trivial, trivial⟩

theorem a6299 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0157.g6299 ⟨a6298, trivial⟩

theorem a6300 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0157.g6300 ⟨a6299, trivial⟩

theorem a6301 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6301 ⟨trivial, trivial, trivial⟩

theorem a6302 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6302 ⟨trivial, trivial, trivial⟩

theorem a6303 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0157.g6303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6304 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0157.g6304 ⟨a6303, a6302, trivial, trivial⟩

theorem a6305 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0157.g6305 ⟨a6304, trivial⟩

theorem a6306 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0157.g6306 ⟨trivial, a6305, a6301, trivial⟩

theorem a6307 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0157.g6307 ⟨a6306, a6300, a6296, trivial⟩

theorem a6308 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0157.g6308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6309 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0157.g6309 ⟨a6308, trivial, trivial, trivial⟩

theorem a6310 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0157.g6310 ⟨trivial, trivial, trivial⟩

theorem a6311 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6311 ⟨trivial, a6310, trivial⟩

theorem a6312 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0157.g6312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6313 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6313 ⟨trivial, a6312, trivial⟩

theorem a6314 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6314 ⟨trivial, a6313, trivial⟩

theorem a6315 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0157.g6315 ⟨trivial, trivial, trivial, trivial, a6314, trivial⟩

theorem a6316 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0157.g6316 ⟨a6315, a6311, trivial, a6309, trivial⟩

theorem a6317 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0157.g6317 ⟨trivial, trivial, trivial, trivial⟩

theorem a6318 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0157.g6318 ⟨trivial, a6317, trivial⟩

theorem a6319 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0157.g6319 ⟨trivial, a6318, trivial, trivial⟩

theorem a6320 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0158.g6320 ⟨trivial, trivial, trivial, trivial⟩

theorem a6321 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6322 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0158.g6322 ⟨a6321, trivial, trivial, trivial, trivial, trivial⟩

theorem a6323 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6324 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0158.g6324 ⟨a6323, trivial, trivial, trivial, trivial, a6322, trivial⟩

theorem a6325 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6326 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6326 ⟨trivial, a6325, trivial⟩

theorem a6327 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6328 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0158.g6328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6327, trivial⟩

theorem a6329 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0158.g6329 ⟨a6328, a6326, trivial, a6324, trivial⟩

theorem a6330 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6330 ⟨trivial, a6329, trivial⟩

theorem a6331 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6332 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0158.g6332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6331, trivial⟩

theorem a6333 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0158.g6333 ⟨trivial, trivial, trivial, a6332, trivial⟩

theorem a6334 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6335 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0158.g6335 ⟨trivial, trivial, trivial, trivial, a6334, trivial⟩

theorem a6336 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6336 ⟨trivial, a6335, trivial⟩

theorem a6337 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6338 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0158.g6338 ⟨a6337, a6336, trivial, trivial, trivial, trivial, a6333, trivial⟩

theorem a6339 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 11 Block0158.g6339 ⟨a6338, a6330, trivial, a6320, trivial, trivial, trivial⟩

theorem a6340 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0158.g6340 ⟨a6339, a6319, a6316, trivial, trivial⟩

theorem a6341 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0158.g6341 ⟨trivial, trivial, trivial⟩

theorem a6342 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6343 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0158.g6343 ⟨a6342, a6341, trivial, trivial, trivial, trivial⟩

theorem a6344 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6345 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6345 ⟨trivial, trivial, a6344, trivial⟩

theorem a6346 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6347 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0158.g6347 ⟨trivial, trivial, trivial, a6346, trivial⟩

theorem a6348 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6348 ⟨trivial, a6347, trivial⟩

theorem a6349 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0158.g6349 ⟨trivial, a6348, trivial, trivial, trivial, trivial, trivial, a6345, trivial⟩

theorem a6350 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0158.g6350 ⟨a6349, trivial, a6343, trivial, trivial⟩

theorem a6351 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6352 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0158.g6352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6353 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6353 ⟨trivial, a6352, trivial⟩

theorem a6354 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0158.g6354 ⟨trivial, a6353, trivial, trivial⟩

theorem a6355 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0158.g6355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6356 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0158.g6356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6357 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0158.g6357 ⟨trivial, trivial, a6356, trivial⟩

theorem a6358 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0158.g6358 ⟨trivial, a6357, trivial⟩

theorem a6359 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0158.g6359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6360 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0159.g6360 ⟨a6359, a6358, trivial, a6355, trivial, trivial⟩

theorem a6361 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0159.g6361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6362 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0159.g6362 ⟨trivial, trivial, trivial, a6361, trivial⟩

theorem a6363 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6363 ⟨trivial, a6362, trivial⟩

theorem a6364 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0159.g6364 ⟨trivial, a6363, trivial, trivial, trivial, trivial, trivial⟩

theorem a6365 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6365 ⟨trivial, a6364, trivial⟩

theorem a6366 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0159.g6366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6367 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0159.g6367 ⟨a6366, a6365, trivial, trivial, trivial, trivial, trivial, a6360, trivial⟩

theorem a6368 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0159.g6368 ⟨a6367, a6354, a6351, trivial, a6350, trivial⟩

theorem a6369 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6369 ⟨a6368, a6340, trivial⟩

theorem a6370 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6371 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0159.g6371 ⟨a6370, trivial, trivial, trivial, trivial⟩

theorem a6372 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0159.g6372 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6373 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6373 ⟨a6372, a6371, trivial⟩

theorem a6374 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6374 ⟨trivial, a6373, trivial⟩

theorem a6375 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6375 ⟨a6374, a6369, trivial⟩

theorem a6376 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0159.g6376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6377 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0159.g6377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6378 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6378 ⟨trivial, a6377, trivial⟩

theorem a6379 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6379 ⟨trivial, a6378, trivial⟩

theorem a6380 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6380 ⟨trivial, a6379, trivial⟩

theorem a6381 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6382 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0159.g6382 ⟨a6381, a6380, trivial, trivial, a6376, trivial⟩

theorem a6383 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0159.g6383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6384 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0159.g6384 ⟨trivial, trivial, trivial, a6383, trivial⟩

theorem a6385 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6385 ⟨trivial, a6384, trivial⟩

theorem a6386 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0159.g6386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6387 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0159.g6387 ⟨a6386, a6385, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6388 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0159.g6388 ⟨a6387, trivial, a6382, trivial, trivial⟩

theorem a6389 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0159.g6389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6390 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0159.g6390 ⟨a6389, a6388, trivial⟩

theorem a6391 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6392 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0159.g6392 ⟨a6391, trivial, trivial, trivial, trivial⟩

theorem a6393 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0159.g6393 ⟨a6392, trivial⟩

theorem a6394 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6395 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0159.g6395 ⟨a6394, trivial, trivial, trivial, trivial⟩

theorem a6396 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0159.g6396 ⟨trivial, a6395, trivial⟩

theorem a6397 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0159.g6397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6398 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0159.g6398 ⟨a6397, a6396, trivial, trivial, trivial⟩

theorem a6399 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 1, 0, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0159.g6399 ⟨a6398, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
