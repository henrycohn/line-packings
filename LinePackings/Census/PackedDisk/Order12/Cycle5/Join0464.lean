module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1856
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1857
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1858
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1859
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0463

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74240 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1856.g74240 ⟨a74239, a74237, trivial, trivial⟩

theorem a74241 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1856.g74241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1856.g74242 ⟨a74241, a74240, trivial⟩

theorem a74243 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1856.g74243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1856.g74244 ⟨a74243, trivial, a74242, trivial⟩

theorem a74245 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1856.g74245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74246 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74246 ⟨trivial, a74245, trivial⟩

theorem a74247 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1856.g74247 ⟨trivial, a74246, trivial, trivial, trivial, trivial⟩

theorem a74248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1856.g74248 ⟨a74247, trivial, trivial, trivial⟩

theorem a74249 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74249 ⟨trivial, a74248, trivial⟩

theorem a74250 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1856.g74250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74251 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74251 ⟨trivial, a74250, trivial⟩

theorem a74252 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74252 ⟨trivial, a74251, trivial⟩

theorem a74253 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1856.g74253 ⟨trivial, a74252, trivial, trivial, trivial, trivial⟩

theorem a74254 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1856.g74254 ⟨a74253, a74249, trivial⟩

theorem a74255 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74255 ⟨trivial, a74254, trivial⟩

theorem a74256 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1856.g74256 ⟨trivial, trivial, trivial, trivial⟩

theorem a74257 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1856.g74257 ⟨trivial, trivial, trivial, a74256, trivial⟩

theorem a74258 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1856.g74258 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74259 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1856.g74259 ⟨trivial, trivial, trivial, trivial⟩

theorem a74260 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74260 ⟨trivial, a74259, trivial⟩

theorem a74261 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1856.g74261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74262 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block1856.g74262 ⟨a74261, a74260, trivial, trivial, a74258, trivial, trivial, trivial, a74257, trivial⟩

theorem a74263 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1856.g74263 ⟨a74262, a74255, trivial, trivial, a74244, trivial⟩

theorem a74264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1856.g74264 ⟨a74263, a74232, trivial⟩

theorem a74265 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1856.g74265 ⟨trivial, trivial, trivial⟩

theorem a74266 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1856.g74266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74267 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1856.g74267 ⟨a74266, a74265, trivial⟩

theorem a74268 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1856.g74268 ⟨trivial, trivial, trivial, trivial⟩

theorem a74269 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1856.g74269 ⟨a74268, trivial, trivial⟩

theorem a74270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1856.g74270 ⟨trivial, trivial, trivial⟩

theorem a74271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1856.g74271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74272 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1856.g74272 ⟨a74271, trivial, trivial, trivial⟩

theorem a74273 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74273 ⟨trivial, a74272, trivial⟩

theorem a74274 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1856.g74274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74275 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1856.g74275 ⟨trivial, a74274, trivial⟩

theorem a74276 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1856.g74276 ⟨trivial, a74275, trivial, trivial, trivial, trivial, trivial⟩

theorem a74277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1856.g74277 ⟨a74276, a74273, trivial, trivial, trivial⟩

theorem a74278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1856.g74278 ⟨a74277, a74270, trivial⟩

theorem a74279 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1856.g74279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1857.g74280 ⟨a74279, trivial, trivial, trivial, trivial⟩

theorem a74281 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1857.g74281 ⟨a74280, a74278, trivial⟩

theorem a74282 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1857.g74282 ⟨trivial, trivial, trivial⟩

theorem a74283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1857.g74283 ⟨trivial, trivial, a74282, trivial⟩

theorem a74284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1857.g74284 ⟨trivial, trivial, trivial, trivial⟩

theorem a74285 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74285 ⟨trivial, a74284, trivial⟩

theorem a74286 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1857.g74286 ⟨trivial, a74285, trivial, trivial⟩

theorem a74287 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74287 ⟨trivial, a74286, trivial⟩

theorem a74288 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74288 ⟨trivial, a74287, trivial⟩

theorem a74289 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1857.g74289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74290 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1857.g74290 ⟨a74289, a74288, trivial, trivial, a74283, trivial⟩

theorem a74291 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1857.g74291 ⟨a74290, a74281, trivial⟩

theorem a74292 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74292 ⟨trivial, a74291, trivial⟩

theorem a74293 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1857.g74293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74294 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1857.g74294 ⟨a74293, a74292, a74269, a74267, trivial⟩

theorem a74295 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1857.g74295 ⟨trivial, trivial, trivial⟩

theorem a74296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74296 ⟨trivial, a74295, trivial⟩

theorem a74297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1857.g74297 ⟨a74296, trivial⟩

theorem a74298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1857.g74298 ⟨trivial, trivial, trivial⟩

theorem a74299 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74299 ⟨trivial, a74298, trivial⟩

theorem a74300 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74300 ⟨trivial, a74299, trivial⟩

theorem a74301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74301 ⟨trivial, a74300, trivial⟩

theorem a74302 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1857.g74302 ⟨a74301, trivial⟩

theorem a74303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1857.g74303 ⟨a74302, a74297, trivial, trivial⟩

theorem a74304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1857.g74304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74305 ⟨trivial, a74304, trivial⟩

theorem a74306 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74306 ⟨trivial, a74305, trivial⟩

theorem a74307 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1857.g74307 ⟨trivial, a74306, trivial⟩

theorem a74308 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1857.g74308 ⟨a74307, trivial⟩

theorem a74309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1857.g74309 ⟨trivial, a74308, trivial, trivial, trivial⟩

theorem a74310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1857.g74310 ⟨a74309, a74303, trivial⟩

theorem a74311 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1857.g74311 ⟨trivial, trivial, trivial⟩

theorem a74312 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1857.g74312 ⟨a74311, trivial⟩

theorem a74313 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1857.g74313 ⟨trivial, a74312, trivial, trivial⟩

theorem a74314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1857.g74314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1857.g74315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a74314, trivial⟩

theorem a74316 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1857.g74316 ⟨trivial, trivial, trivial, a74315, trivial⟩

theorem a74317 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1857.g74317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74318 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1857.g74318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74319 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block1857.g74319 ⟨a74318, trivial, a74317, a74316, trivial⟩

theorem a74320 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1858.g74320 ⟨a74319, trivial⟩

theorem a74321 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1858.g74321 ⟨trivial, a74320, trivial, trivial, trivial, trivial⟩

theorem a74322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1858.g74322 ⟨a74321, a74313, trivial, trivial⟩

theorem a74323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1858.g74323 ⟨a74322, a74310, trivial⟩

theorem a74324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1858.g74324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74325 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1858.g74325 ⟨a74324, trivial⟩

theorem a74326 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1858.g74326 ⟨trivial, a74325, trivial, trivial⟩

theorem a74327 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74327 ⟨trivial, a74326, trivial⟩

theorem a74328 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1858.g74328 ⟨trivial, trivial, trivial, trivial⟩

theorem a74329 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1858.g74329 ⟨trivial, a74328, trivial, trivial⟩

theorem a74330 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1858.g74330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74331 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1858.g74331 ⟨trivial, trivial, a74330, trivial⟩

theorem a74332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1858.g74332 ⟨trivial, trivial, trivial, a74331, trivial⟩

theorem a74333 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74333 ⟨trivial, a74332, trivial⟩

theorem a74334 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1858.g74334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74335 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1858.g74335 ⟨a74334, a74333, trivial, trivial, trivial⟩

theorem a74336 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74336 ⟨trivial, a74335, trivial⟩

theorem a74337 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1858.g74337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74338 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1858.g74338 ⟨a74337, trivial⟩

theorem a74339 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1858.g74339 ⟨a74338, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74340 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1858.g74340 ⟨a74339, a74336, trivial, trivial, trivial, a74329, trivial⟩

theorem a74341 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1858.g74341 ⟨a74340, a74327, trivial, trivial⟩

theorem a74342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1858.g74342 ⟨a74341, a74323, trivial⟩

theorem a74343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1858.g74343 ⟨trivial, trivial, trivial⟩

theorem a74344 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1858.g74344 ⟨trivial, trivial, trivial, trivial⟩

theorem a74345 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1858.g74345 ⟨trivial, trivial, trivial, trivial⟩

theorem a74346 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1858.g74346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1858.g74347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74348 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74348 ⟨trivial, a74347, trivial⟩

theorem a74349 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1858.g74349 ⟨trivial, a74348, a74346, trivial⟩

theorem a74350 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74350 ⟨trivial, a74349, trivial⟩

theorem a74351 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1858.g74351 ⟨trivial, trivial, trivial, trivial⟩

theorem a74352 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1858.g74352 ⟨a74351, trivial⟩

theorem a74353 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1858.g74353 ⟨a74352, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74354 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1858.g74354 ⟨a74353, a74350, a74345, trivial, trivial, a74344, trivial⟩

theorem a74355 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1858.g74355 ⟨a74354, trivial, trivial, a74343, trivial⟩

theorem a74356 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1858.g74356 ⟨a74355, a74342, trivial⟩

theorem a74357 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1858.g74357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1858.g74358 ⟨a74357, trivial, trivial, trivial⟩

theorem a74359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1858.g74359 ⟨trivial, a74358, trivial⟩

theorem a74360 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1859.g74360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74361 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1859.g74361 ⟨a74360, trivial, trivial, trivial, trivial⟩

theorem a74362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1859.g74362 ⟨a74361, a74359, trivial, trivial⟩

theorem a74363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1859.g74363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74364 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1859.g74364 ⟨a74363, a74362, trivial⟩

theorem a74365 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1859.g74365 ⟨trivial, trivial, trivial⟩

theorem a74366 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1859.g74366 ⟨trivial, a74365, trivial, trivial, trivial, trivial, trivial⟩

theorem a74367 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1859.g74367 ⟨a74366, trivial, a74364, trivial⟩

theorem a74368 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1859.g74368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74369 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74369 ⟨trivial, a74368, trivial⟩

theorem a74370 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1859.g74370 ⟨trivial, a74369, trivial, trivial, trivial, trivial⟩

theorem a74371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1859.g74371 ⟨a74370, trivial, trivial, trivial⟩

theorem a74372 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1859.g74372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74373 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74373 ⟨trivial, a74372, trivial⟩

theorem a74374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1859.g74374 ⟨trivial, a74373, trivial, trivial, trivial, trivial, trivial⟩

theorem a74375 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1859.g74375 ⟨a74374, a74371, trivial⟩

theorem a74376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1859.g74376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74377 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74377 ⟨trivial, a74376, trivial⟩

theorem a74378 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1859.g74378 ⟨trivial, a74377, trivial, trivial⟩

theorem a74379 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74379 ⟨trivial, a74378, trivial⟩

theorem a74380 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1859.g74380 ⟨trivial, a74379, trivial, trivial, trivial, trivial⟩

theorem a74381 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1859.g74381 ⟨a74380, a74375, trivial⟩

theorem a74382 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74382 ⟨trivial, a74381, trivial⟩

theorem a74383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1859.g74383 ⟨trivial, trivial, trivial, trivial⟩

theorem a74384 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74384 ⟨trivial, a74383, trivial⟩

theorem a74385 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1859.g74385 ⟨trivial, a74384, trivial, trivial⟩

theorem a74386 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1859.g74386 ⟨trivial, trivial, trivial, a74385, trivial⟩

theorem a74387 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1859.g74387 ⟨trivial, trivial, trivial, trivial⟩

theorem a74388 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1859.g74388 ⟨trivial, trivial, a74387, trivial⟩

theorem a74389 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74389 ⟨trivial, a74388, trivial⟩

theorem a74390 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1859.g74390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74391 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1859.g74391 ⟨a74390, a74389, trivial, trivial, trivial, trivial, trivial, a74386, trivial⟩

theorem a74392 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1859.g74392 ⟨a74391, a74382, trivial, trivial, a74367, trivial⟩

theorem a74393 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1859.g74393 ⟨a74392, a74356, trivial⟩

theorem a74394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1859.g74394 ⟨trivial, trivial, trivial⟩

theorem a74395 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74395 ⟨trivial, a74394, trivial⟩

theorem a74396 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74396 ⟨trivial, a74395, trivial⟩

theorem a74397 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1859.g74397 ⟨trivial, a74396, trivial⟩

theorem a74398 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1859.g74398 ⟨a74397, a74393, trivial⟩

theorem a74399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1859.g74399 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
