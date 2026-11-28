module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0532
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0533
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0534
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0535
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0132

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a21280 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0532.g21280 ⟨a21279, a21278, trivial, trivial⟩

theorem a21281 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0532.g21281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21282 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0532.g21282 ⟨a21281, a21280, trivial⟩

theorem a21283 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0532.g21283 ⟨trivial, trivial, trivial⟩

theorem a21284 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21284 ⟨trivial, a21283, trivial⟩

theorem a21285 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0532.g21285 ⟨trivial, trivial, trivial, trivial⟩

theorem a21286 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0532.g21286 ⟨trivial, trivial, trivial, trivial, trivial, a21285, trivial⟩

theorem a21287 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0532.g21287 ⟨a21286, a21284, a21282, trivial⟩

theorem a21288 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0532.g21288 ⟨trivial, trivial, trivial⟩

theorem a21289 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0532.g21289 ⟨trivial, trivial, trivial⟩

theorem a21290 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21290 ⟨trivial, a21289, trivial⟩

theorem a21291 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21291 ⟨trivial, a21290, trivial⟩

theorem a21292 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0532.g21292 ⟨trivial, trivial, trivial, trivial⟩

theorem a21293 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0532.g21293 ⟨trivial, trivial, trivial, a21292, trivial⟩

theorem a21294 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0532.g21294 ⟨trivial, trivial, trivial, trivial⟩

theorem a21295 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21295 ⟨trivial, a21294, trivial⟩

theorem a21296 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0532.g21296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21297 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0532.g21297 ⟨a21296, a21295, trivial, trivial, trivial, trivial, trivial, a21293, trivial⟩

theorem a21298 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0532.g21298 ⟨a21297, a21291, a21288, trivial, trivial, a21287, trivial⟩

theorem a21299 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0532.g21299 ⟨a21298, a21276, trivial⟩

theorem a21300 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21300 ⟨trivial, a21299, trivial⟩

theorem a21301 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0532.g21301 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21302 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0532.g21302 ⟨a21301, trivial, trivial⟩

theorem a21303 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0532.g21303 ⟨a21302, trivial⟩

theorem a21304 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21304 ⟨trivial, a21303, trivial⟩

theorem a21305 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0532.g21305 ⟨trivial, trivial, trivial, trivial⟩

theorem a21306 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0532.g21306 ⟨trivial, trivial, trivial, trivial, trivial, a21305, trivial⟩

theorem a21307 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0532.g21307 ⟨a21306, trivial, a21304, trivial⟩

theorem a21308 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0532.g21308 ⟨trivial, trivial, trivial, trivial⟩

theorem a21309 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21309 ⟨trivial, a21308, trivial⟩

theorem a21310 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0532.g21310 ⟨trivial, a21309, trivial, trivial⟩

theorem a21311 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21311 ⟨trivial, a21310, trivial⟩

theorem a21312 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0532.g21312 ⟨trivial, trivial, trivial⟩

theorem a21313 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21313 ⟨trivial, a21312, trivial⟩

theorem a21314 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0532.g21314 ⟨trivial, a21313, trivial, trivial⟩

theorem a21315 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0532.g21315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21316 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0532.g21316 ⟨a21315, trivial, trivial, trivial⟩

theorem a21317 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0532.g21317 ⟨trivial, a21316, trivial⟩

theorem a21318 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0532.g21318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21319 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0532.g21319 ⟨a21318, a21317, trivial⟩

theorem a21320 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21320 ⟨trivial, trivial, trivial, trivial⟩

theorem a21321 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21321 ⟨trivial, a21320, trivial⟩

theorem a21322 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0533.g21322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21323 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0533.g21323 ⟨a21322, a21321, trivial⟩

theorem a21324 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21324 ⟨trivial, a21323, trivial⟩

theorem a21325 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0533.g21325 ⟨trivial, trivial, trivial⟩

theorem a21326 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0533.g21326 ⟨trivial, trivial, a21325, trivial⟩

theorem a21327 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21327 ⟨trivial, trivial, trivial, trivial⟩

theorem a21328 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21328 ⟨trivial, a21327, trivial⟩

theorem a21329 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0533.g21329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21330 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0533.g21330 ⟨a21329, a21328, trivial, trivial, trivial, trivial, a21326, trivial⟩

theorem a21331 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0533.g21331 ⟨a21330, a21324, a21319, trivial⟩

theorem a21332 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21332 ⟨trivial, a21331, trivial⟩

theorem a21333 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21333 ⟨trivial, trivial, trivial, trivial⟩

theorem a21334 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0533.g21334 ⟨trivial, trivial, trivial, a21333, trivial⟩

theorem a21335 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21335 ⟨trivial, trivial, trivial, trivial⟩

theorem a21336 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21336 ⟨trivial, trivial, trivial, trivial⟩

theorem a21337 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21337 ⟨trivial, a21336, trivial⟩

theorem a21338 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0533.g21338 ⟨trivial, a21337, trivial, a21335, trivial⟩

theorem a21339 : GoodAt (mkPar 10 4) tab10 [6, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21339 ⟨trivial, a21338, trivial⟩

theorem a21340 : GoodAt (mkPar 10 4) tab10 [7, 7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0533.g21340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21341 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0533.g21341 ⟨a21340, a21339, trivial, trivial, trivial, trivial, trivial, a21334, trivial⟩

theorem a21342 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0533.g21342 ⟨a21341, a21332, trivial, a21314, a21311, trivial, trivial, a21307, trivial⟩

theorem a21343 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0533.g21343 ⟨a21342, a21300, trivial, trivial⟩

theorem a21344 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0533.g21344 ⟨trivial, trivial, trivial⟩

theorem a21345 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0533.g21345 ⟨trivial, trivial, trivial⟩

theorem a21346 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0533.g21346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21347 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0533.g21347 ⟨a21346, trivial, trivial, trivial, a21345, trivial⟩

theorem a21348 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0533.g21348 ⟨a21347, a21344, trivial⟩

theorem a21349 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0533.g21349 ⟨trivial, trivial, trivial⟩

theorem a21350 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0533.g21350 ⟨trivial, trivial, trivial⟩

theorem a21351 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21351 ⟨trivial, a21350, trivial⟩

theorem a21352 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0533.g21352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21353 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0533.g21353 ⟨a21352, a21351, a21349, trivial⟩

theorem a21354 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0533.g21354 ⟨trivial, trivial, trivial, trivial⟩

theorem a21355 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0533.g21355 ⟨trivial, a21354, trivial⟩

theorem a21356 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0533.g21356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21357 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0533.g21357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21356, trivial⟩

theorem a21358 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0533.g21358 ⟨a21357, a21355, trivial, trivial, trivial, a21353, trivial⟩

theorem a21359 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0533.g21359 ⟨a21358, a21348, trivial⟩

theorem a21360 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21360 ⟨trivial, a21359, trivial⟩

theorem a21361 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0534.g21361 ⟨trivial, trivial, trivial⟩

theorem a21362 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0534.g21362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21363 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0534.g21363 ⟨a21362, trivial, a21361, trivial⟩

theorem a21364 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0534.g21364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21365 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0534.g21365 ⟨a21364, trivial, trivial, trivial⟩

theorem a21366 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21366 ⟨trivial, trivial, trivial, trivial⟩

theorem a21367 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21367 ⟨trivial, a21366, trivial⟩

theorem a21368 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0534.g21368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21369 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0534.g21369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21368, trivial⟩

theorem a21370 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0534.g21370 ⟨a21369, a21367, a21365, trivial⟩

theorem a21371 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21371 ⟨trivial, a21370, trivial⟩

theorem a21372 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0534.g21372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21373 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0534.g21373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21374 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21374 ⟨trivial, a21373, trivial⟩

theorem a21375 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0534.g21375 ⟨trivial, a21374, trivial, trivial, trivial, trivial, a21372, trivial⟩

theorem a21376 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0534.g21376 ⟨a21375, a21371, trivial, trivial, trivial, trivial, a21363, trivial⟩

theorem a21377 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0534.g21377 ⟨a21376, a21360, trivial, trivial⟩

theorem a21378 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21378 ⟨trivial, trivial, trivial, trivial⟩

theorem a21379 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21379 ⟨trivial, a21378, trivial⟩

theorem a21380 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0534.g21380 ⟨a21379, a21377, trivial⟩

theorem a21381 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21381 ⟨trivial, trivial, trivial, trivial⟩

theorem a21382 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0534.g21382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21383 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0534.g21383 ⟨a21382, trivial, trivial, trivial⟩

theorem a21384 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21384 ⟨trivial, a21383, trivial⟩

theorem a21385 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0534.g21385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21386 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0534.g21386 ⟨a21385, a21384, trivial⟩

theorem a21387 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0534.g21387 ⟨trivial, trivial, trivial⟩

theorem a21388 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0534.g21388 ⟨trivial, trivial, a21387, trivial⟩

theorem a21389 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21389 ⟨trivial, trivial, trivial, trivial⟩

theorem a21390 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21390 ⟨trivial, a21389, trivial⟩

theorem a21391 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0534.g21391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21392 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0534.g21392 ⟨a21391, a21390, trivial, trivial, trivial, trivial, a21388, trivial⟩

theorem a21393 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0534.g21393 ⟨a21392, trivial, a21386, trivial⟩

theorem a21394 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21394 ⟨trivial, a21393, trivial⟩

theorem a21395 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0534.g21395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21396 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21396 ⟨trivial, trivial, trivial, trivial⟩

theorem a21397 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0534.g21397 ⟨trivial, trivial, trivial, trivial⟩

theorem a21398 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0534.g21398 ⟨trivial, a21397, trivial⟩

theorem a21399 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0534.g21399 ⟨trivial, a21398, trivial, a21396, trivial⟩

theorem a21400 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21400 ⟨trivial, a21399, trivial⟩

theorem a21401 : GoodAt (mkPar 10 4) tab10 [8, 3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0535.g21401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21402 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block0535.g21402 ⟨a21401, a21400, trivial, trivial, trivial, trivial, trivial, trivial, a21395, trivial⟩

theorem a21403 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0535.g21403 ⟨a21402, a21394, a21381, trivial, trivial⟩

theorem a21404 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0535.g21404 ⟨trivial, trivial, trivial, trivial⟩

theorem a21405 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0535.g21405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21406 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0535.g21406 ⟨a21405, trivial, trivial, a21404, trivial⟩

theorem a21407 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21407 ⟨trivial, a21406, trivial⟩

theorem a21408 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0535.g21408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21409 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21409 ⟨trivial, a21408, trivial⟩

theorem a21410 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0535.g21410 ⟨trivial, a21409, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21411 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0535.g21411 ⟨a21410, a21407, trivial, trivial, trivial⟩

theorem a21412 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21412 ⟨trivial, a21411, trivial⟩

theorem a21413 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21413 ⟨trivial, a21412, trivial⟩

theorem a21414 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0535.g21414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21415 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0535.g21415 ⟨a21414, trivial, trivial⟩

theorem a21416 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0535.g21416 ⟨trivial, trivial, trivial, trivial⟩

theorem a21417 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0535.g21417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21416, trivial⟩

theorem a21418 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0535.g21418 ⟨a21417, trivial, a21415, trivial⟩

theorem a21419 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21419 ⟨trivial, a21418, trivial⟩

theorem a21420 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0535.g21420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21421 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21421 ⟨trivial, a21420, trivial⟩

theorem a21422 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0535.g21422 ⟨trivial, a21421, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21423 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0535.g21423 ⟨a21422, a21419, trivial, trivial, trivial⟩

theorem a21424 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21424 ⟨trivial, a21423, trivial⟩

theorem a21425 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0535.g21425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21426 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21426 ⟨trivial, a21425, trivial⟩

theorem a21427 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0535.g21427 ⟨trivial, a21426, trivial, trivial, trivial, trivial⟩

theorem a21428 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0535.g21428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21429 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21429 ⟨trivial, a21428, trivial⟩

theorem a21430 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0535.g21430 ⟨trivial, a21429, trivial, trivial, trivial, trivial⟩

theorem a21431 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21431 ⟨trivial, a21430, trivial⟩

theorem a21432 : GoodAt (mkPar 10 4) tab10 [3, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21432 ⟨trivial, a21431, trivial⟩

theorem a21433 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0535.g21433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21434 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21434 ⟨trivial, a21433, trivial⟩

theorem a21435 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0535.g21435 ⟨trivial, a21434, trivial, trivial, trivial, trivial⟩

theorem a21436 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0535.g21436 ⟨trivial, a21435, trivial⟩

theorem a21437 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0535.g21437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21438 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0535.g21438 ⟨a21437, a21436, a21432, trivial, trivial, a21427, trivial⟩

theorem a21439 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0535.g21439 ⟨a21438, a21424, a21413, trivial, trivial, a21403, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
