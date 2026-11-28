module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1432
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1433
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1434
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1435
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0356
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0357

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57280 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1432.g57280 ⟨a57279, a57278, trivial, trivial, trivial⟩

theorem a57281 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1432.g57281 ⟨trivial, a57280, trivial⟩

theorem a57282 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1432.g57282 ⟨trivial, a57281, a57275, trivial⟩

theorem a57283 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1432.g57283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57284 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1432.g57284 ⟨trivial, a57283, trivial⟩

theorem a57285 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1432.g57285 ⟨trivial, a57284, trivial, trivial, trivial, trivial⟩

theorem a57286 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1432.g57286 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57287 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1432.g57287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57288 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1432.g57288 ⟨trivial, a57287, trivial⟩

theorem a57289 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1432.g57289 ⟨trivial, a57288, a57286, trivial⟩

theorem a57290 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1432.g57290 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57291 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1432.g57291 ⟨trivial, a57290, trivial⟩

theorem a57292 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1432.g57292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57293 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1432.g57293 ⟨a57292, a57291, a57289, trivial, trivial, trivial, trivial, a57285, trivial⟩

theorem a57294 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1432.g57294 ⟨a57293, trivial, a57282, trivial, trivial, a57270, trivial⟩

theorem a57295 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1432.g57295 ⟨a57294, a57255, a57252, trivial⟩

theorem a57296 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1432.g57296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57297 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1432.g57297 ⟨a57296, trivial, trivial, trivial⟩

theorem a57298 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1432.g57298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57299 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1432.g57299 ⟨a57298, trivial, a57297, trivial⟩

theorem a57300 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1432.g57300 ⟨trivial, a57299, trivial⟩

theorem a57301 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1432.g57301 ⟨a57300, a57295, trivial⟩

theorem a57302 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1432.g57302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57303 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1432.g57303 ⟨trivial, trivial, a57302, trivial, trivial⟩

theorem a57304 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1432.g57304 ⟨trivial, trivial, trivial, trivial⟩

theorem a57305 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1432.g57305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57306 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 118 Block1432.g57306 ⟨trivial, trivial, trivial, a57305, trivial, trivial, a57304, trivial⟩

theorem a57307 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1432.g57307 ⟨a57306, a57303, trivial, trivial⟩

theorem a57308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1432.g57308 ⟨trivial, trivial, trivial, trivial⟩

theorem a57309 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1432.g57309 ⟨trivial, trivial, trivial, a57308, trivial⟩

theorem a57310 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1432.g57310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57311 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1432.g57311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57310, trivial⟩

theorem a57312 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 4 Block1432.g57312 ⟨a57311, trivial, a57309, a57307, trivial⟩

theorem a57313 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1432.g57313 ⟨trivial, trivial, trivial, trivial⟩

theorem a57314 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1432.g57314 ⟨a57313, trivial, trivial⟩

theorem a57315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1432.g57315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57316 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1432.g57316 ⟨trivial, trivial, trivial, trivial⟩

theorem a57317 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1432.g57317 ⟨trivial, trivial, trivial, trivial⟩

theorem a57318 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1432.g57318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57317, trivial⟩

theorem a57319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1432.g57319 ⟨a57318, a57316, trivial, trivial⟩

theorem a57320 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57320 ⟨trivial, a57319, trivial⟩

theorem a57321 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1433.g57321 ⟨trivial, trivial, trivial, trivial⟩

theorem a57322 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1433.g57322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57323 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57323 ⟨trivial, a57322, trivial⟩

theorem a57324 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1433.g57324 ⟨trivial, a57323, trivial, trivial, trivial, trivial, trivial, a57321, trivial⟩

theorem a57325 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1433.g57325 ⟨a57324, a57320, a57315, trivial, trivial⟩

theorem a57326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1433.g57326 ⟨trivial, trivial, trivial, trivial⟩

theorem a57327 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1433.g57327 ⟨trivial, trivial, a57326, trivial⟩

theorem a57328 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1433.g57328 ⟨trivial, trivial, trivial, trivial⟩

theorem a57329 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57329 ⟨trivial, a57328, trivial⟩

theorem a57330 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1433.g57330 ⟨trivial, a57329, trivial, trivial, trivial, trivial⟩

theorem a57331 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1433.g57331 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57332 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57332 ⟨trivial, a57331, trivial⟩

theorem a57333 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1433.g57333 ⟨trivial, a57332, trivial, trivial, trivial, trivial, a57330, trivial⟩

theorem a57334 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 4 Block1433.g57334 ⟨a57333, trivial, a57327, a57325, trivial⟩

theorem a57335 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1433.g57335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57336 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57336 ⟨trivial, a57335, trivial⟩

theorem a57337 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1433.g57337 ⟨a57336, a57334, trivial⟩

theorem a57338 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1433.g57338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57339 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1433.g57339 ⟨trivial, trivial, trivial, trivial, a57338, trivial⟩

theorem a57340 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1433.g57340 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57341 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1433.g57341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57342 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57342 ⟨trivial, a57341, trivial⟩

theorem a57343 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1433.g57343 ⟨trivial, a57342, trivial, trivial, a57340, trivial⟩

theorem a57344 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57344 ⟨trivial, a57343, trivial⟩

theorem a57345 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1433.g57345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57346 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block1433.g57346 ⟨a57345, a57344, trivial, trivial, trivial, trivial, trivial, trivial, a57339, trivial⟩

theorem a57347 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1433.g57347 ⟨a57346, a57337, a57314, trivial, trivial, trivial, a57312, trivial⟩

theorem a57348 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1433.g57348 ⟨a57347, a57301, a57190, trivial, trivial⟩

theorem a57349 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1433.g57349 ⟨a57348, trivial⟩

theorem a57350 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1433.g57350 ⟨trivial, trivial, trivial, trivial⟩

theorem a57351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1433.g57351 ⟨trivial, trivial, trivial⟩

theorem a57352 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57352 ⟨trivial, a57351, trivial⟩

theorem a57353 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1433.g57353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1433.g57354 ⟨a57353, a57352, trivial, trivial⟩

theorem a57355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1433.g57355 ⟨trivial, trivial, trivial⟩

theorem a57356 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57356 ⟨trivial, a57355, trivial⟩

theorem a57357 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1433.g57357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57358 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1433.g57358 ⟨a57357, a57356, trivial, trivial⟩

theorem a57359 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1433.g57359 ⟨trivial, a57358, trivial⟩

theorem a57360 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1434.g57360 ⟨trivial, a57359, a57354, trivial⟩

theorem a57361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1434.g57361 ⟨trivial, trivial, trivial, trivial⟩

theorem a57362 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1434.g57362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57363 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57363 ⟨trivial, a57362, trivial⟩

theorem a57364 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1434.g57364 ⟨trivial, a57363, trivial, trivial⟩

theorem a57365 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1434.g57365 ⟨trivial, trivial, a57364, trivial, trivial, trivial, a57361, trivial⟩

theorem a57366 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1434.g57366 ⟨a57365, a57360, trivial, trivial⟩

theorem a57367 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1434.g57367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57368 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1434.g57368 ⟨trivial, trivial, trivial, trivial⟩

theorem a57369 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 54 Block1434.g57369 ⟨trivial, trivial, a57368, trivial, trivial, a57367, trivial⟩

theorem a57370 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1434.g57370 ⟨a57369, trivial, a57366, trivial⟩

theorem a57371 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57371 ⟨trivial, a57370, trivial⟩

theorem a57372 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1434.g57372 ⟨trivial, trivial, trivial, trivial⟩

theorem a57373 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1434.g57373 ⟨trivial, trivial, trivial, a57372, trivial⟩

theorem a57374 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1434.g57374 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57375 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1434.g57375 ⟨trivial, trivial, trivial, a57374, trivial⟩

theorem a57376 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57376 ⟨trivial, a57375, trivial⟩

theorem a57377 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1434.g57377 ⟨trivial, a57376, trivial, trivial, trivial, trivial, a57373, trivial⟩

theorem a57378 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1434.g57378 ⟨a57377, a57371, a57350, trivial, trivial⟩

theorem a57379 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1434.g57379 ⟨a57378, trivial⟩

theorem a57380 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1434.g57380 ⟨a57379, a57349, trivial, a57182, trivial⟩

theorem a57381 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1434.g57381 ⟨a57380, trivial, a57133, trivial⟩

theorem a57382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1434.g57382 ⟨a57381, trivial, trivial⟩

theorem a57383 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1434.g57383 ⟨a57382, a57090, trivial⟩

theorem a57384 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1434.g57384 ⟨trivial, trivial, trivial, trivial⟩

theorem a57385 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57385 ⟨trivial, a57384, trivial⟩

theorem a57386 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57386 ⟨trivial, a57385, trivial⟩

theorem a57387 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1434.g57387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1434.g57388 ⟨a57387, a57386, trivial, trivial, trivial, trivial⟩

theorem a57389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1434.g57389 ⟨a57388, trivial, trivial⟩

theorem a57390 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1434.g57390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1434.g57391 ⟨a57390, a57389, trivial⟩

theorem a57392 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1434.g57392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1434.g57393 ⟨a57392, a57391, trivial⟩

theorem a57394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1434.g57394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1434.g57395 ⟨a57394, trivial, trivial⟩

theorem a57396 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1434.g57396 ⟨trivial, a57395, trivial⟩

theorem a57397 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1434.g57397 ⟨trivial, trivial, a57396, trivial⟩

theorem a57398 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1434.g57398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1434.g57399 ⟨a57398, trivial, trivial, trivial⟩

theorem a57400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57400 ⟨trivial, a57399, trivial⟩

theorem a57401 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1435.g57401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57402 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1435.g57402 ⟨a57401, a57400, trivial, trivial⟩

theorem a57403 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1435.g57403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57404 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1435.g57404 ⟨a57403, a57402, trivial⟩

theorem a57405 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57405 ⟨trivial, a57404, trivial⟩

theorem a57406 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1435.g57406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57407 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1435.g57407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57408 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1435.g57408 ⟨trivial, trivial, a57407, trivial⟩

theorem a57409 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57409 ⟨trivial, a57408, trivial⟩

theorem a57410 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1435.g57410 ⟨trivial, a57409, trivial, trivial, trivial, trivial, trivial, a57406, trivial⟩

theorem a57411 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1435.g57411 ⟨a57410, a57405, trivial, trivial, trivial, trivial, a57397, trivial⟩

theorem a57412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1435.g57412 ⟨a57411, trivial, trivial, a57393, trivial⟩

theorem a57413 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1435.g57413 ⟨a57412, trivial, trivial⟩

theorem a57414 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1435.g57414 ⟨trivial, trivial, trivial⟩

theorem a57415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57415 ⟨trivial, a57414, trivial⟩

theorem a57416 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57416 ⟨trivial, a57415, trivial⟩

theorem a57417 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1435.g57417 ⟨trivial, trivial, trivial, trivial⟩

theorem a57418 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57418 ⟨trivial, a57417, trivial⟩

theorem a57419 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1435.g57419 ⟨trivial, a57418, trivial, trivial, trivial, trivial⟩

theorem a57420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1435.g57420 ⟨a57419, a57416, trivial, trivial⟩

theorem a57421 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1435.g57421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57422 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1435.g57422 ⟨a57421, trivial, trivial⟩

theorem a57423 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57423 ⟨trivial, a57422, trivial⟩

theorem a57424 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1435.g57424 ⟨trivial, trivial, trivial, trivial⟩

theorem a57425 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57425 ⟨trivial, a57424, trivial⟩

theorem a57426 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1435.g57426 ⟨trivial, a57425, trivial, trivial, trivial⟩

theorem a57427 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1435.g57427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 62 Block1435.g57428 ⟨a57427, trivial, trivial, trivial, trivial, trivial, a57426, trivial⟩

theorem a57429 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1435.g57429 ⟨a57428, a57423, trivial, trivial, a57420, trivial⟩

theorem a57430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1435.g57430 ⟨a57429, a57413, trivial⟩

theorem a57431 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1435.g57431 ⟨trivial, trivial, trivial⟩

theorem a57432 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57432 ⟨trivial, a57431, trivial⟩

theorem a57433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1435.g57433 ⟨trivial, a57432, trivial, trivial, trivial, trivial, trivial⟩

theorem a57434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1435.g57434 ⟨a57433, trivial, trivial⟩

theorem a57435 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57435 ⟨trivial, a57434, trivial⟩

theorem a57436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57436 ⟨trivial, a57435, trivial⟩

theorem a57437 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1435.g57437 ⟨trivial, trivial, trivial⟩

theorem a57438 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57438 ⟨trivial, a57437, trivial⟩

theorem a57439 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1435.g57439 ⟨trivial, a57438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
