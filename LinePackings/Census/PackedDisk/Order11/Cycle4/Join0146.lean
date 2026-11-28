module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0584
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0585
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0586
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0587
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0145

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a23360 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23360 ⟨trivial, a23359, trivial⟩

theorem a23361 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0584.g23361 ⟨trivial, a23360, a23350, trivial⟩

theorem a23362 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0584.g23362 ⟨trivial, trivial, trivial, trivial⟩

theorem a23363 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23363 ⟨trivial, a23362, trivial⟩

theorem a23364 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23364 ⟨trivial, a23363, trivial⟩

theorem a23365 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0584.g23365 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23366 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0584.g23366 ⟨a23365, a23364, trivial, trivial⟩

theorem a23367 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0584.g23367 ⟨a23366, trivial⟩

theorem a23368 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0584.g23368 ⟨trivial, trivial, trivial⟩

theorem a23369 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0584.g23369 ⟨trivial, trivial, trivial⟩

theorem a23370 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0584.g23370 ⟨trivial, a23369, a23368, trivial⟩

theorem a23371 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23371 ⟨trivial, a23370, trivial⟩

theorem a23372 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0584.g23372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23373 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0584.g23373 ⟨a23372, a23371, trivial, trivial, trivial⟩

theorem a23374 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0584.g23374 ⟨a23373, a23367, trivial⟩

theorem a23375 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0584.g23375 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23376 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0584.g23376 ⟨a23375, trivial, trivial, trivial⟩

theorem a23377 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0584.g23377 ⟨a23376, trivial⟩

theorem a23378 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0584.g23378 ⟨trivial, trivial, trivial, trivial⟩

theorem a23379 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0584.g23379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23380 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0584.g23380 ⟨a23379, trivial, a23378, trivial, trivial⟩

theorem a23381 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0584.g23381 ⟨a23380, a23377, trivial⟩

theorem a23382 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0584.g23382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23383 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0584.g23383 ⟨a23382, trivial, trivial⟩

theorem a23384 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0584.g23384 ⟨trivial, trivial, trivial, trivial⟩

theorem a23385 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23385 ⟨trivial, a23384, trivial⟩

theorem a23386 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0584.g23386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23387 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0584.g23387 ⟨a23386, a23385, trivial, trivial, a23383, trivial⟩

theorem a23388 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0584.g23388 ⟨a23387, a23381, trivial⟩

theorem a23389 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23389 ⟨trivial, a23388, trivial⟩

theorem a23390 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0584.g23390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23391 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0584.g23391 ⟨a23390, trivial, trivial⟩

theorem a23392 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0584.g23392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23393 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0584.g23393 ⟨a23392, a23391, trivial⟩

theorem a23394 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0584.g23394 ⟨trivial, trivial, trivial⟩

theorem a23395 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0584.g23395 ⟨trivial, trivial, trivial⟩

theorem a23396 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23396 ⟨trivial, a23395, trivial⟩

theorem a23397 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0584.g23397 ⟨trivial, a23396, a23394, trivial⟩

theorem a23398 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0584.g23398 ⟨trivial, a23397, trivial⟩

theorem a23399 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0584.g23399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23400 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23400 ⟨trivial, a23399, trivial⟩

theorem a23401 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0585.g23401 ⟨trivial, a23400, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23402 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0585.g23402 ⟨a23401, a23398, trivial, trivial, trivial, a23393, trivial⟩

theorem a23403 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0585.g23403 ⟨a23402, a23389, trivial, a23374, trivial⟩

theorem a23404 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0585.g23404 ⟨trivial, trivial, trivial⟩

theorem a23405 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23405 ⟨trivial, a23404, trivial⟩

theorem a23406 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0585.g23406 ⟨trivial, a23405, trivial, trivial, trivial⟩

theorem a23407 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23407 ⟨trivial, a23406, trivial⟩

theorem a23408 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0585.g23408 ⟨a23407, trivial⟩

theorem a23409 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0585.g23409 ⟨trivial, trivial, trivial⟩

theorem a23410 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23410 ⟨trivial, a23409, trivial⟩

theorem a23411 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0585.g23411 ⟨trivial, a23410, trivial, trivial, trivial⟩

theorem a23412 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0585.g23412 ⟨trivial, trivial, trivial⟩

theorem a23413 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23413 ⟨trivial, a23412, trivial⟩

theorem a23414 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0585.g23414 ⟨trivial, a23413, trivial, trivial, trivial⟩

theorem a23415 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23415 ⟨trivial, a23414, trivial⟩

theorem a23416 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0585.g23416 ⟨trivial, a23415, a23411, trivial⟩

theorem a23417 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0585.g23417 ⟨a23416, a23408, a23403, trivial⟩

theorem a23418 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0585.g23418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23419 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0585.g23419 ⟨trivial, trivial, trivial, trivial, a23418, trivial⟩

theorem a23420 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23420 ⟨trivial, a23419, trivial⟩

theorem a23421 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0585.g23421 ⟨trivial, a23420, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23422 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0585.g23422 ⟨a23421, trivial, trivial, trivial, trivial⟩

theorem a23423 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0585.g23423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23424 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0585.g23424 ⟨a23423, a23422, trivial⟩

theorem a23425 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23425 ⟨trivial, a23424, trivial⟩

theorem a23426 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0585.g23426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23427 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0585.g23427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23428 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23428 ⟨trivial, a23427, trivial⟩

theorem a23429 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0585.g23429 ⟨trivial, a23428, a23426, trivial⟩

theorem a23430 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0585.g23430 ⟨trivial, a23429, trivial⟩

theorem a23431 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0585.g23431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23432 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0585.g23432 ⟨a23431, a23430, trivial, trivial, trivial, trivial, trivial⟩

theorem a23433 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0585.g23433 ⟨a23432, a23425, trivial, trivial⟩

theorem a23434 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0585.g23434 ⟨a23433, trivial⟩

theorem a23435 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0585.g23435 ⟨trivial, trivial, trivial⟩

theorem a23436 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0585.g23436 ⟨trivial, trivial, a23435, trivial⟩

theorem a23437 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0585.g23437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23438 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0585.g23438 ⟨a23437, trivial, trivial, trivial⟩

theorem a23439 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0585.g23439 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23440 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23440 ⟨trivial, a23439, trivial⟩

theorem a23441 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0586.g23441 ⟨trivial, a23440, trivial, trivial, trivial, trivial, trivial⟩

theorem a23442 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0586.g23442 ⟨a23441, a23438, trivial⟩

theorem a23443 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0586.g23443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23444 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0586.g23444 ⟨trivial, trivial, trivial, trivial⟩

theorem a23445 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0586.g23445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23446 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0586.g23446 ⟨a23445, a23444, a23443, trivial, trivial⟩

theorem a23447 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0586.g23447 ⟨trivial, trivial, trivial, trivial⟩

theorem a23448 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0586.g23448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23449 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0586.g23449 ⟨a23448, a23447, trivial, trivial, trivial, trivial, trivial⟩

theorem a23450 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0586.g23450 ⟨a23449, a23446, trivial⟩

theorem a23451 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23451 ⟨trivial, a23450, trivial⟩

theorem a23452 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0586.g23452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23453 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23453 ⟨trivial, a23452, trivial⟩

theorem a23454 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0586.g23454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23455 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0586.g23455 ⟨trivial, trivial, a23454, trivial⟩

theorem a23456 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23456 ⟨trivial, a23455, trivial⟩

theorem a23457 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0586.g23457 ⟨trivial, a23456, trivial, trivial, trivial, a23453, trivial⟩

theorem a23458 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0586.g23458 ⟨a23457, a23451, a23442, trivial⟩

theorem a23459 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0586.g23459 ⟨trivial, trivial, trivial⟩

theorem a23460 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0586.g23460 ⟨a23459, a23458, trivial⟩

theorem a23461 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0586.g23461 ⟨trivial, trivial, trivial⟩

theorem a23462 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0586.g23462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23463 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23463 ⟨trivial, a23462, trivial⟩

theorem a23464 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23464 ⟨trivial, a23463, trivial⟩

theorem a23465 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0586.g23465 ⟨trivial, a23464, a23461, trivial⟩

theorem a23466 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0586.g23466 ⟨trivial, trivial, trivial, trivial⟩

theorem a23467 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0586.g23467 ⟨trivial, trivial, trivial⟩

theorem a23468 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0586.g23468 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23469 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23469 ⟨trivial, a23468, trivial⟩

theorem a23470 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23470 ⟨trivial, a23469, trivial⟩

theorem a23471 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0586.g23471 ⟨trivial, a23470, trivial, a23467, trivial⟩

theorem a23472 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0586.g23472 ⟨trivial, a23471, trivial⟩

theorem a23473 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0586.g23473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23474 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0586.g23474 ⟨a23473, a23472, a23466, trivial, trivial, trivial, a23465, trivial⟩

theorem a23475 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0586.g23475 ⟨a23474, a23460, a23436, trivial, trivial⟩

theorem a23476 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0586.g23476 ⟨a23475, a23434, trivial⟩

theorem a23477 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0586.g23477 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23478 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0586.g23478 ⟨a23477, trivial, trivial⟩

theorem a23479 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0586.g23479 ⟨a23478, trivial⟩

theorem a23480 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0587.g23480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23481 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0587.g23481 ⟨a23480, trivial, trivial⟩

theorem a23482 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0587.g23482 ⟨a23481, a23479, trivial⟩

theorem a23483 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0587.g23483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23484 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0587.g23484 ⟨a23483, trivial, trivial, trivial, trivial⟩

theorem a23485 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0587.g23485 ⟨a23484, a23482, trivial⟩

theorem a23486 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0587.g23486 ⟨trivial, trivial, trivial, trivial⟩

theorem a23487 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0587.g23487 ⟨a23486, trivial, a23485, trivial⟩

theorem a23488 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0587.g23488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23489 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0587.g23489 ⟨trivial, trivial, trivial⟩

theorem a23490 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0587.g23490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23491 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0587.g23491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23492 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0587.g23492 ⟨a23491, trivial, a23490, trivial⟩

theorem a23493 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0587.g23493 ⟨trivial, a23492, trivial⟩

theorem a23494 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0587.g23494 ⟨trivial, a23493, trivial⟩

theorem a23495 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0587.g23495 ⟨trivial, trivial, trivial, trivial⟩

theorem a23496 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0587.g23496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23497 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0587.g23497 ⟨a23496, trivial⟩

theorem a23498 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0587.g23498 ⟨trivial, a23497, trivial, trivial⟩

theorem a23499 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0587.g23499 ⟨trivial, trivial, trivial, trivial⟩

theorem a23500 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0587.g23500 ⟨trivial, a23499, trivial⟩

theorem a23501 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0587.g23501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23502 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0587.g23502 ⟨a23501, a23500, a23498, trivial, trivial, a23495, trivial⟩

theorem a23503 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0587.g23503 ⟨a23502, a23494, a23489, a23488, trivial⟩

theorem a23504 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0587.g23504 ⟨a23503, trivial⟩

theorem a23505 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0587.g23505 ⟨trivial, trivial, trivial⟩

theorem a23506 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0587.g23506 ⟨trivial, trivial, trivial, trivial⟩

theorem a23507 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0587.g23507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23508 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0587.g23508 ⟨a23507, trivial, trivial, trivial⟩

theorem a23509 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0587.g23509 ⟨trivial, a23508, trivial⟩

theorem a23510 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0587.g23510 ⟨trivial, trivial, trivial⟩

theorem a23511 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0587.g23511 ⟨trivial, a23510, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23512 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0587.g23512 ⟨a23511, a23509, a23506, trivial⟩

theorem a23513 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0587.g23513 ⟨trivial, a23512, trivial⟩

theorem a23514 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0587.g23514 ⟨trivial, a23513, a23505, trivial⟩

theorem a23515 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0587.g23515 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23516 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0587.g23516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23517 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0587.g23517 ⟨a23516, trivial, a23515, trivial⟩

theorem a23518 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0587.g23518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23519 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 6, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0587.g23519 ⟨a23518, a23517, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
