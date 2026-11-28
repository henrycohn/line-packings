module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2156
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2157
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2158
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2159

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86240 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2156.g86240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86241 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86241 ⟨trivial, a86240, trivial⟩

theorem a86242 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86242 ⟨trivial, a86241, trivial⟩

theorem a86243 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2156.g86243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2156.g86244 ⟨a86243, a86242, trivial, trivial, trivial⟩

theorem a86245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86245 ⟨trivial, a86244, trivial⟩

theorem a86246 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2156.g86246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2156.g86247 ⟨a86246, a86245, trivial, trivial⟩

theorem a86248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86248 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2156.g86249 ⟨a86248, a86247, trivial⟩

theorem a86250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2156.g86250 ⟨a86249, trivial⟩

theorem a86251 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2156.g86251 ⟨trivial, trivial, trivial, trivial⟩

theorem a86252 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2156.g86252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86253 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2156.g86253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86252, trivial⟩

theorem a86254 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2156.g86254 ⟨a86253, trivial, trivial, trivial, trivial, trivial⟩

theorem a86255 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86255 ⟨trivial, a86254, trivial⟩

theorem a86256 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86256 ⟨trivial, a86255, trivial⟩

theorem a86257 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86258 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2156.g86258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86259 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 29 Block2156.g86259 ⟨a86258, trivial, trivial, trivial, a86257, trivial, trivial⟩

theorem a86260 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2156.g86260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86261 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86261 ⟨trivial, a86260, trivial⟩

theorem a86262 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86262 ⟨trivial, a86261, trivial⟩

theorem a86263 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86263 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86264 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86264 ⟨trivial, a86263, trivial⟩

theorem a86265 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2156.g86265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86266 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block2156.g86266 ⟨a86265, a86264, a86262, trivial, trivial, trivial, trivial, trivial, a86259, trivial⟩

theorem a86267 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2156.g86267 ⟨a86266, a86256, a86251, trivial, trivial, trivial⟩

theorem a86268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86268 ⟨trivial, a86267, trivial⟩

theorem a86269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86270 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86271 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86271 ⟨trivial, a86270, trivial⟩

theorem a86272 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2156.g86272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86273 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2156.g86273 ⟨a86272, a86271, trivial, trivial, trivial, trivial, trivial⟩

theorem a86274 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86274 ⟨trivial, a86273, trivial⟩

theorem a86275 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2156.g86275 ⟨trivial, a86274, trivial, trivial, trivial, trivial, trivial, a86269, trivial⟩

theorem a86276 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2156.g86276 ⟨a86275, a86268, trivial, trivial⟩

theorem a86277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2156.g86277 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86278 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2156.g86278 ⟨trivial, a86277, trivial⟩

theorem a86279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2156.g86279 ⟨trivial, a86278, trivial, trivial, trivial⟩

theorem a86280 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2157.g86280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86281 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86281 ⟨trivial, a86280, trivial⟩

theorem a86282 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2157.g86282 ⟨trivial, a86281, trivial, trivial, trivial⟩

theorem a86283 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86283 ⟨trivial, a86282, trivial⟩

theorem a86284 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2157.g86284 ⟨trivial, a86283, trivial, trivial, a86279, trivial⟩

theorem a86285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2157.g86285 ⟨a86284, a86276, trivial⟩

theorem a86286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2157.g86286 ⟨a86285, trivial⟩

theorem a86287 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2157.g86287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86288 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86288 ⟨trivial, a86287, trivial⟩

theorem a86289 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86289 ⟨trivial, a86288, trivial⟩

theorem a86290 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2157.g86290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2157.g86291 ⟨a86290, a86289, trivial, trivial, trivial, trivial⟩

theorem a86292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86292 ⟨trivial, a86291, trivial⟩

theorem a86293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2157.g86293 ⟨trivial, a86292, trivial, trivial⟩

theorem a86294 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86294 ⟨trivial, a86293, trivial⟩

theorem a86295 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2157.g86295 ⟨a86294, trivial⟩

theorem a86296 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2157.g86296 ⟨a86295, a86286, a86250, trivial⟩

theorem a86297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2157.g86297 ⟨a86296, trivial⟩

theorem a86298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2157.g86298 ⟨a86297, trivial⟩

theorem a86299 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2157.g86299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86300 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2157.g86300 ⟨a86299, trivial, trivial, trivial⟩

theorem a86301 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86301 ⟨trivial, a86300, trivial⟩

theorem a86302 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2157.g86302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86303 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86303 ⟨trivial, a86302, trivial⟩

theorem a86304 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2157.g86304 ⟨trivial, a86303, trivial, trivial, trivial, trivial, trivial⟩

theorem a86305 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2157.g86305 ⟨a86304, a86301, trivial, trivial, trivial⟩

theorem a86306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2157.g86306 ⟨a86305, trivial, trivial⟩

theorem a86307 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2157.g86307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86308 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2157.g86308 ⟨a86307, a86306, trivial⟩

theorem a86309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2157.g86309 ⟨trivial, trivial, trivial, trivial⟩

theorem a86310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2157.g86310 ⟨trivial, trivial, trivial, trivial⟩

theorem a86311 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86311 ⟨trivial, a86310, trivial⟩

theorem a86312 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2157.g86312 ⟨trivial, a86311, trivial, trivial⟩

theorem a86313 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86313 ⟨trivial, a86312, trivial⟩

theorem a86314 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2157.g86314 ⟨trivial, a86313, trivial⟩

theorem a86315 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2157.g86315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86316 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2157.g86316 ⟨a86315, a86314, trivial, trivial, a86309, trivial⟩

theorem a86317 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2157.g86317 ⟨a86316, a86308, trivial⟩

theorem a86318 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2157.g86318 ⟨trivial, trivial, trivial⟩

theorem a86319 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2157.g86319 ⟨a86318, trivial⟩

theorem a86320 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2158.g86320 ⟨a86319, trivial⟩

theorem a86321 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2158.g86321 ⟨trivial, trivial, trivial⟩

theorem a86322 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2158.g86322 ⟨trivial, trivial, trivial⟩

theorem a86323 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2158.g86323 ⟨a86322, trivial⟩

theorem a86324 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2158.g86324 ⟨trivial, a86323, a86321, trivial⟩

theorem a86325 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2158.g86325 ⟨a86324, a86320, a86317, trivial⟩

theorem a86326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86327 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2158.g86327 ⟨a86326, trivial⟩

theorem a86328 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2158.g86328 ⟨trivial, a86327, trivial, trivial⟩

theorem a86329 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2158.g86329 ⟨trivial, trivial, a86328, trivial⟩

theorem a86330 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2158.g86330 ⟨trivial, trivial, trivial⟩

theorem a86331 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2158.g86331 ⟨trivial, a86330, trivial⟩

theorem a86332 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2158.g86332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86333 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2158.g86333 ⟨a86332, a86331, trivial, trivial, trivial⟩

theorem a86334 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2158.g86334 ⟨trivial, a86333, trivial⟩

theorem a86335 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86336 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2158.g86336 ⟨a86335, a86334, trivial, trivial⟩

theorem a86337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2158.g86338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86339 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2158.g86339 ⟨a86338, trivial, trivial, a86337, trivial⟩

theorem a86340 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2158.g86340 ⟨trivial, trivial, trivial⟩

theorem a86341 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2158.g86341 ⟨trivial, a86340, trivial, trivial⟩

theorem a86342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2158.g86342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2158.g86343 ⟨trivial, trivial, trivial, trivial, trivial, a86342, trivial⟩

theorem a86344 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2158.g86344 ⟨trivial, trivial, a86343, trivial⟩

theorem a86345 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86346 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2158.g86346 ⟨trivial, trivial, a86345, a86344, trivial⟩

theorem a86347 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2158.g86347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86348 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2158.g86348 ⟨trivial, trivial, trivial, a86347, trivial⟩

theorem a86349 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2158.g86349 ⟨trivial, trivial, a86348, trivial⟩

theorem a86350 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2158.g86350 ⟨trivial, a86349, trivial⟩

theorem a86351 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86352 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2158.g86352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a86351, trivial⟩

theorem a86353 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2158.g86353 ⟨a86352, a86350, trivial, trivial, trivial, trivial, trivial, a86346, trivial⟩

theorem a86354 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2158.g86354 ⟨a86353, a86341, a86339, trivial, trivial⟩

theorem a86355 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2158.g86355 ⟨trivial, a86354, trivial⟩

theorem a86356 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2158.g86356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86357 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2158.g86357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86358 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2158.g86358 ⟨a86357, trivial, a86356, trivial, trivial⟩

theorem a86359 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2158.g86359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2159.g86360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86361 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2159.g86361 ⟨trivial, trivial, a86360, trivial⟩

theorem a86362 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86363 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2159.g86363 ⟨trivial, a86362, a86361, trivial⟩

theorem a86364 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86364 ⟨trivial, a86363, trivial⟩

theorem a86365 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2159.g86365 ⟨trivial, trivial, trivial, trivial⟩

theorem a86366 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2159.g86366 ⟨a86365, trivial⟩

theorem a86367 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2159.g86367 ⟨a86366, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86368 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2159.g86368 ⟨a86367, a86364, trivial, a86359, trivial, trivial⟩

theorem a86369 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86369 ⟨trivial, a86368, trivial⟩

theorem a86370 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86371 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2159.g86371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86372 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2159.g86372 ⟨a86371, trivial⟩

theorem a86373 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2159.g86373 ⟨a86372, trivial, trivial, trivial, trivial, a86370, trivial⟩

theorem a86374 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2159.g86374 ⟨a86373, a86369, trivial, trivial, trivial, trivial, a86358, trivial⟩

theorem a86375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2159.g86375 ⟨a86374, a86355, a86336, a86329, trivial, trivial⟩

theorem a86376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2159.g86376 ⟨a86375, trivial, trivial⟩

theorem a86377 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86378 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86378 ⟨trivial, a86377, trivial⟩

theorem a86379 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2159.g86379 ⟨trivial, a86378, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86380 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2159.g86380 ⟨a86379, trivial, trivial⟩

theorem a86381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86382 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86382 ⟨trivial, a86381, trivial⟩

theorem a86383 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2159.g86383 ⟨trivial, a86382, trivial, trivial⟩

theorem a86384 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2159.g86384 ⟨trivial, trivial, trivial, trivial⟩

theorem a86385 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2159.g86385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86386 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2159.g86386 ⟨a86385, trivial, trivial, trivial, trivial, trivial⟩

theorem a86387 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86387 ⟨trivial, a86386, trivial⟩

theorem a86388 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2159.g86388 ⟨trivial, a86387, trivial, trivial, trivial⟩

theorem a86389 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86389 ⟨trivial, a86388, trivial⟩

theorem a86390 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2159.g86390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2159.g86391 ⟨a86390, a86389, a86384, trivial, trivial, trivial, a86383, trivial⟩

theorem a86392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2159.g86392 ⟨a86391, trivial, trivial, a86380, trivial⟩

theorem a86393 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2159.g86393 ⟨a86392, a86376, trivial⟩

theorem a86394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86395 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2159.g86395 ⟨trivial, trivial, trivial, trivial⟩

theorem a86396 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2159.g86396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86397 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2159.g86397 ⟨a86396, trivial, trivial, trivial, trivial⟩

theorem a86398 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2159.g86398 ⟨trivial, a86397, trivial⟩

theorem a86399 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2159.g86399 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
