module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0584
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0585
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0586
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0587
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0139
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0141
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0143
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0144
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0145

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a23360 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0584.g23360 ⟨trivial, trivial, trivial, trivial⟩

theorem a23361 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0584.g23361 ⟨trivial, trivial, trivial, trivial⟩

theorem a23362 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0584.g23362 ⟨a23361, trivial⟩

theorem a23363 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0584.g23363 ⟨trivial, a23362, a23360, trivial⟩

theorem a23364 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0584.g23364 ⟨a23363, a23359, trivial⟩

theorem a23365 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0584.g23365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23366 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0584.g23366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23367 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0584.g23367 ⟨a23366, trivial, trivial⟩

theorem a23368 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0584.g23368 ⟨trivial, trivial, a23367, trivial⟩

theorem a23369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0584.g23369 ⟨trivial, trivial, trivial⟩

theorem a23370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23370 ⟨trivial, a23369, trivial⟩

theorem a23371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0584.g23371 ⟨trivial, trivial, trivial, trivial⟩

theorem a23372 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23372 ⟨trivial, a23371, trivial⟩

theorem a23373 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0584.g23373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23374 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0584.g23374 ⟨a23373, a23372, trivial⟩

theorem a23375 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23375 ⟨trivial, a23374, trivial⟩

theorem a23376 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0584.g23376 ⟨trivial, a23375, a23370, trivial⟩

theorem a23377 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0584.g23377 ⟨trivial, trivial, trivial⟩

theorem a23378 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0584.g23378 ⟨trivial, trivial, a23377, trivial⟩

theorem a23379 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0584.g23379 ⟨trivial, trivial, trivial, trivial⟩

theorem a23380 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0584.g23380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23381 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 94 Block0584.g23381 ⟨a23380, trivial, a23379, trivial, trivial, trivial, trivial, a23378, trivial⟩

theorem a23382 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0584.g23382 ⟨a23381, a23376, trivial, trivial⟩

theorem a23383 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23383 ⟨trivial, a23382, trivial⟩

theorem a23384 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0584.g23384 ⟨trivial, trivial, trivial, trivial⟩

theorem a23385 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0584.g23385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23386 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23386 ⟨trivial, a23385, trivial⟩

theorem a23387 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0584.g23387 ⟨trivial, a23386, trivial, trivial, trivial, trivial, trivial, a23384, trivial⟩

theorem a23388 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0584.g23388 ⟨a23387, a23383, a23368, a23365, trivial, trivial⟩

theorem a23389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0584.g23389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23390 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0584.g23390 ⟨trivial, trivial, a23389, trivial⟩

theorem a23391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0584.g23391 ⟨trivial, trivial, trivial⟩

theorem a23392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23392 ⟨trivial, a23391, trivial⟩

theorem a23393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23393 ⟨trivial, a23392, trivial⟩

theorem a23394 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0584.g23394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23395 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0584.g23395 ⟨a23394, a23393, trivial, trivial⟩

theorem a23396 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23396 ⟨trivial, a23395, trivial⟩

theorem a23397 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0584.g23397 ⟨trivial, a23396, trivial, trivial⟩

theorem a23398 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0584.g23398 ⟨trivial, trivial, trivial⟩

theorem a23399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0584.g23399 ⟨trivial, a23398, trivial⟩

theorem a23400 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0585.g23400 ⟨trivial, trivial, trivial⟩

theorem a23401 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23401 ⟨trivial, a23400, trivial⟩

theorem a23402 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23402 ⟨trivial, a23401, trivial⟩

theorem a23403 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0585.g23403 ⟨trivial, a23402, a23399, trivial⟩

theorem a23404 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23404 ⟨trivial, trivial, trivial, trivial⟩

theorem a23405 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23405 ⟨trivial, trivial, trivial, trivial⟩

theorem a23406 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0585.g23406 ⟨trivial, trivial, a23405, trivial, trivial, trivial, trivial, a23404, trivial⟩

theorem a23407 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0585.g23407 ⟨a23406, a23403, trivial, trivial⟩

theorem a23408 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23408 ⟨trivial, a23407, trivial⟩

theorem a23409 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0585.g23409 ⟨trivial, trivial, trivial⟩

theorem a23410 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0585.g23410 ⟨trivial, a23409, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0585.g23411 ⟨a23410, a23408, a23397, trivial, trivial, trivial⟩

theorem a23412 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23412 ⟨trivial, a23411, trivial⟩

theorem a23413 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23413 ⟨trivial, trivial, trivial, trivial⟩

theorem a23414 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23414 ⟨trivial, a23413, trivial⟩

theorem a23415 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0585.g23415 ⟨trivial, a23414, trivial, trivial, trivial, trivial, trivial⟩

theorem a23416 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0585.g23416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23417 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23417 ⟨trivial, a23416, trivial⟩

theorem a23418 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0585.g23418 ⟨trivial, a23417, trivial, trivial, trivial, trivial, trivial⟩

theorem a23419 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23419 ⟨trivial, a23418, trivial⟩

theorem a23420 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0585.g23420 ⟨trivial, a23419, trivial, trivial, trivial, trivial, a23415, trivial⟩

theorem a23421 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0585.g23421 ⟨a23420, a23412, a23390, a23388, trivial⟩

theorem a23422 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0585.g23422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23423 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23423 ⟨trivial, a23422, trivial⟩

theorem a23424 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0585.g23424 ⟨a23423, a23421, trivial⟩

theorem a23425 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23425 ⟨trivial, trivial, trivial, trivial⟩

theorem a23426 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23426 ⟨trivial, a23425, trivial⟩

theorem a23427 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0585.g23427 ⟨trivial, a23426, trivial, trivial, trivial, trivial⟩

theorem a23428 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0585.g23428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23429 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23429 ⟨trivial, a23428, trivial⟩

theorem a23430 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0585.g23430 ⟨trivial, a23429, trivial, trivial, trivial, a23427, trivial⟩

theorem a23431 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23431 ⟨trivial, trivial, trivial, trivial⟩

theorem a23432 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0585.g23432 ⟨trivial, a23431, trivial, trivial, trivial⟩

theorem a23433 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23433 ⟨trivial, a23432, trivial⟩

theorem a23434 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0585.g23434 ⟨trivial, a23433, trivial, trivial, trivial, trivial, trivial⟩

theorem a23435 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0585.g23435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23436 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0585.g23436 ⟨trivial, a23435, trivial⟩

theorem a23437 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0585.g23437 ⟨trivial, a23436, trivial, trivial⟩

theorem a23438 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0585.g23438 ⟨trivial, trivial, trivial, trivial⟩

theorem a23439 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0585.g23439 ⟨trivial, a23438, trivial, trivial, trivial⟩

theorem a23440 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23440 ⟨trivial, a23439, trivial⟩

theorem a23441 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 39 Block0586.g23441 ⟨trivial, a23440, a23437, trivial, trivial, trivial, trivial⟩

theorem a23442 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23442 ⟨trivial, a23441, trivial⟩

theorem a23443 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0586.g23443 ⟨trivial, a23442, trivial, trivial, a23434, trivial⟩

theorem a23444 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23444 ⟨trivial, a23443, trivial⟩

theorem a23445 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0586.g23445 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23446 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0586.g23446 ⟨a23445, trivial⟩

theorem a23447 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0586.g23447 ⟨a23446, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23448 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0586.g23448 ⟨a23447, a23444, trivial, trivial, trivial, trivial, trivial, a23430, trivial⟩

theorem a23449 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0586.g23449 ⟨a23448, a23424, a23364, trivial, trivial, trivial, trivial, a23356, trivial⟩

theorem a23450 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0586.g23450 ⟨a23449, a23338, a23151, trivial, trivial, trivial, a23134, trivial⟩

theorem a23451 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0586.g23451 ⟨a23450, a23021, a22565, trivial, a22561, trivial⟩

theorem a23452 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0586.g23452 ⟨a23451, a22245, trivial⟩

theorem a23453 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0586.g23453 ⟨trivial, trivial, trivial, trivial⟩

theorem a23454 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23454 ⟨trivial, a23453, trivial⟩

theorem a23455 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0586.g23455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23456 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0586.g23456 ⟨a23455, a23454, trivial, trivial⟩

theorem a23457 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0586.g23457 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23458 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0586.g23458 ⟨a23457, a23456, trivial⟩

theorem a23459 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0586.g23459 ⟨a23458, trivial⟩

theorem a23460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0586.g23460 ⟨trivial, a23459, trivial, trivial⟩

theorem a23461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0586.g23461 ⟨a23460, trivial, trivial⟩

theorem a23462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0586.g23462 ⟨a23461, trivial⟩

theorem a23463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0586.g23463 ⟨trivial, trivial, trivial, trivial⟩

theorem a23464 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0586.g23464 ⟨trivial, trivial, trivial, trivial⟩

theorem a23465 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23465 ⟨trivial, a23464, trivial⟩

theorem a23466 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23466 ⟨trivial, a23465, trivial⟩

theorem a23467 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0586.g23467 ⟨trivial, trivial, trivial⟩

theorem a23468 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0586.g23468 ⟨trivial, a23467, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23469 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0586.g23469 ⟨a23468, a23466, trivial, trivial, trivial, a23463, trivial⟩

theorem a23470 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0586.g23470 ⟨a23469, trivial, trivial⟩

theorem a23471 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23471 ⟨trivial, a23470, trivial⟩

theorem a23472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0586.g23472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23473 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0586.g23473 ⟨a23472, trivial, trivial⟩

theorem a23474 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23474 ⟨trivial, a23473, trivial⟩

theorem a23475 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23475 ⟨trivial, a23474, trivial⟩

theorem a23476 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0586.g23476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23477 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0586.g23477 ⟨a23476, a23475, trivial, trivial⟩

theorem a23478 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0586.g23478 ⟨trivial, a23477, trivial⟩

theorem a23479 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0586.g23479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23480 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0587.g23480 ⟨a23479, a23478, trivial, trivial, trivial, trivial⟩

theorem a23481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0587.g23481 ⟨a23480, a23471, trivial, trivial⟩

theorem a23482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0587.g23482 ⟨a23481, a23462, trivial⟩

theorem a23483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0587.g23483 ⟨trivial, trivial, trivial⟩

theorem a23484 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0587.g23484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23485 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23485 ⟨trivial, a23484, trivial⟩

theorem a23486 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0587.g23486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23487 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0587.g23487 ⟨a23486, a23485, trivial, trivial, trivial, trivial⟩

theorem a23488 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0587.g23488 ⟨a23487, trivial, trivial, a23483, trivial⟩

theorem a23489 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0587.g23489 ⟨a23488, a23482, trivial⟩

theorem a23490 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0587.g23490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0587.g23491 ⟨a23490, trivial, trivial, trivial⟩

theorem a23492 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0587.g23492 ⟨a23491, trivial, trivial⟩

theorem a23493 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0587.g23493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0587.g23494 ⟨a23493, trivial, trivial⟩

theorem a23495 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0587.g23495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23496 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0587.g23496 ⟨a23495, trivial, trivial, trivial, trivial, a23494, trivial⟩

theorem a23497 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0587.g23497 ⟨a23496, a23492, trivial⟩

theorem a23498 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0587.g23498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0587.g23499 ⟨a23498, trivial, a23497, trivial⟩

theorem a23500 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0587.g23500 ⟨trivial, trivial, trivial⟩

theorem a23501 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23501 ⟨trivial, a23500, trivial⟩

theorem a23502 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0587.g23502 ⟨trivial, a23501, trivial, trivial, trivial⟩

theorem a23503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0587.g23503 ⟨a23502, trivial, trivial⟩

theorem a23504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0587.g23504 ⟨trivial, trivial, trivial, trivial⟩

theorem a23505 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0587.g23505 ⟨trivial, trivial, trivial⟩

theorem a23506 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23506 ⟨trivial, a23505, trivial⟩

theorem a23507 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0587.g23507 ⟨trivial, trivial, trivial⟩

theorem a23508 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23508 ⟨trivial, a23507, trivial⟩

theorem a23509 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0587.g23509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23510 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0587.g23510 ⟨a23509, a23508, a23506, trivial, trivial, a23504, trivial⟩

theorem a23511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0587.g23511 ⟨a23510, trivial, trivial⟩

theorem a23512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23512 ⟨trivial, a23511, trivial⟩

theorem a23513 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0587.g23513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23514 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0587.g23514 ⟨a23513, trivial, trivial⟩

theorem a23515 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0587.g23515 ⟨trivial, trivial, trivial, trivial⟩

theorem a23516 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0587.g23516 ⟨trivial, a23515, trivial⟩

theorem a23517 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0587.g23517 ⟨trivial, a23516, trivial, trivial, trivial, a23514, trivial⟩

theorem a23518 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0587.g23518 ⟨a23517, a23512, a23503, trivial⟩

theorem a23519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0587.g23519 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
