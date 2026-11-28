module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2436
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2437
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2438
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2439
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0608

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97440 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97440 ⟨trivial, a97439, trivial⟩

theorem a97441 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2436.g97441 ⟨trivial, a97440, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97442 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2436.g97442 ⟨a97441, trivial, trivial⟩

theorem a97443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2436.g97443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97444 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2436.g97444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97445 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2436.g97445 ⟨a97444, trivial, a97443, trivial⟩

theorem a97446 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2436.g97446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2436.g97447 ⟨a97446, a97445, trivial⟩

theorem a97448 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97448 ⟨trivial, a97447, trivial⟩

theorem a97449 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2436.g97449 ⟨trivial, trivial, trivial, trivial⟩

theorem a97450 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97450 ⟨trivial, a97449, trivial⟩

theorem a97451 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2436.g97451 ⟨trivial, a97450, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97452 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2436.g97452 ⟨a97451, a97448, trivial, trivial⟩

theorem a97453 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97453 ⟨trivial, a97452, trivial⟩

theorem a97454 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2436.g97454 ⟨trivial, trivial, trivial, trivial⟩

theorem a97455 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2436.g97455 ⟨trivial, trivial, trivial, trivial⟩

theorem a97456 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97456 ⟨trivial, a97455, trivial⟩

theorem a97457 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2436.g97457 ⟨trivial, a97456, trivial, trivial, trivial⟩

theorem a97458 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97458 ⟨trivial, a97457, trivial⟩

theorem a97459 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2436.g97459 ⟨trivial, a97458, trivial, trivial, trivial, trivial, a97454, trivial⟩

theorem a97460 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2436.g97460 ⟨a97459, a97453, trivial, trivial, trivial, a97442, trivial⟩

theorem a97461 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2436.g97461 ⟨a97460, a97438, a97405, trivial⟩

theorem a97462 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2436.g97462 ⟨trivial, trivial, trivial⟩

theorem a97463 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2436.g97463 ⟨trivial, a97462, trivial, trivial, trivial, trivial⟩

theorem a97464 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2436.g97464 ⟨a97463, trivial, trivial⟩

theorem a97465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97465 ⟨trivial, a97464, trivial⟩

theorem a97466 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2436.g97466 ⟨trivial, trivial, a97465, trivial⟩

theorem a97467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2436.g97467 ⟨trivial, trivial, trivial, trivial⟩

theorem a97468 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2436.g97468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97469 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2436.g97469 ⟨a97468, trivial, trivial, trivial⟩

theorem a97470 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97470 ⟨trivial, a97469, trivial⟩

theorem a97471 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2436.g97471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97472 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2436.g97472 ⟨a97471, a97470, a97467, trivial⟩

theorem a97473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2436.g97473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97474 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2436.g97474 ⟨trivial, trivial, trivial, trivial⟩

theorem a97475 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2436.g97475 ⟨trivial, a97474, trivial⟩

theorem a97476 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2436.g97476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97477 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2436.g97477 ⟨a97476, a97475, trivial, trivial, trivial, a97473, trivial⟩

theorem a97478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2436.g97478 ⟨a97477, a97472, trivial⟩

theorem a97479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2436.g97479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97480 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97480 ⟨trivial, a97479, trivial⟩

theorem a97481 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97481 ⟨trivial, trivial, trivial, trivial⟩

theorem a97482 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97482 ⟨trivial, a97481, trivial⟩

theorem a97483 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2437.g97483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2437.g97484 ⟨a97483, a97482, trivial, trivial, trivial⟩

theorem a97485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2437.g97485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97486 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2437.g97486 ⟨trivial, trivial, trivial, trivial, trivial, a97485, trivial⟩

theorem a97487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2437.g97487 ⟨a97486, a97484, trivial⟩

theorem a97488 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97488 ⟨trivial, a97487, trivial⟩

theorem a97489 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2437.g97489 ⟨trivial, a97488, a97480, trivial⟩

theorem a97490 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2437.g97490 ⟨trivial, trivial, trivial⟩

theorem a97491 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97491 ⟨trivial, a97490, trivial⟩

theorem a97492 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2437.g97492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97493 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2437.g97493 ⟨a97492, a97491, a97489, trivial⟩

theorem a97494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97494 ⟨trivial, trivial, trivial, trivial⟩

theorem a97495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2437.g97495 ⟨trivial, trivial, trivial⟩

theorem a97496 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2437.g97496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97497 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2437.g97497 ⟨a97496, a97495, a97494, trivial⟩

theorem a97498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2437.g97498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97499 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2437.g97499 ⟨trivial, trivial, trivial, trivial, trivial, a97498, trivial⟩

theorem a97500 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2437.g97500 ⟨a97499, a97497, trivial⟩

theorem a97501 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97501 ⟨trivial, a97500, trivial⟩

theorem a97502 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97502 ⟨trivial, trivial, trivial, trivial⟩

theorem a97503 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2437.g97503 ⟨trivial, trivial, a97502, trivial⟩

theorem a97504 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97504 ⟨trivial, trivial, trivial, trivial⟩

theorem a97505 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97505 ⟨trivial, trivial, trivial, trivial⟩

theorem a97506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2437.g97506 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2437.g97507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97508 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97508 ⟨trivial, a97507, trivial⟩

theorem a97509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2437.g97509 ⟨trivial, a97508, a97506, trivial⟩

theorem a97510 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2437.g97510 ⟨a97509, trivial⟩

theorem a97511 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2437.g97511 ⟨trivial, a97510, a97505, trivial⟩

theorem a97512 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2437.g97512 ⟨trivial, trivial, a97511, trivial⟩

theorem a97513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2437.g97513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97514 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97514 ⟨trivial, a97513, trivial⟩

theorem a97515 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97515 ⟨trivial, a97514, trivial⟩

theorem a97516 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2437.g97516 ⟨trivial, a97515, trivial, trivial⟩

theorem a97517 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2437.g97517 ⟨trivial, trivial, trivial, trivial⟩

theorem a97518 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2437.g97518 ⟨trivial, trivial, a97517, trivial⟩

theorem a97519 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2437.g97519 ⟨trivial, a97518, trivial⟩

theorem a97520 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2438.g97520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97521 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2438.g97521 ⟨a97520, a97519, a97516, a97512, a97504, trivial, trivial, a97503, trivial⟩

theorem a97522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2438.g97522 ⟨a97521, a97501, a97493, trivial, trivial, a97478, trivial⟩

theorem a97523 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2438.g97523 ⟨a97522, trivial, trivial⟩

theorem a97524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2438.g97524 ⟨trivial, trivial, trivial, trivial⟩

theorem a97525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2438.g97525 ⟨trivial, trivial, a97524, trivial⟩

theorem a97526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2438.g97526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2438.g97527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2438.g97528 ⟨a97527, a97526, trivial⟩

theorem a97529 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97529 ⟨trivial, a97528, trivial⟩

theorem a97530 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97530 ⟨trivial, a97529, trivial⟩

theorem a97531 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97531 ⟨trivial, a97530, trivial⟩

theorem a97532 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2438.g97532 ⟨trivial, trivial, trivial, trivial⟩

theorem a97533 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2438.g97533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97534 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2438.g97534 ⟨a97533, a97532, trivial⟩

theorem a97535 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2438.g97535 ⟨a97534, trivial⟩

theorem a97536 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2438.g97536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2438.g97537 ⟨trivial, trivial, trivial, trivial⟩

theorem a97538 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97538 ⟨trivial, a97537, trivial⟩

theorem a97539 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97539 ⟨trivial, a97538, trivial⟩

theorem a97540 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97540 ⟨trivial, a97539, trivial⟩

theorem a97541 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 478 Block2438.g97541 ⟨trivial, trivial, trivial, a97540, trivial, trivial, trivial, trivial, a97536, trivial⟩

theorem a97542 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2438.g97542 ⟨a97541, a97535, a97531, trivial, trivial, a97525, trivial⟩

theorem a97543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2438.g97543 ⟨a97542, trivial, trivial⟩

theorem a97544 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97544 ⟨trivial, a97543, trivial⟩

theorem a97545 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2438.g97545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2438.g97546 ⟨a97545, trivial, trivial, trivial⟩

theorem a97547 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2438.g97547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2438.g97548 ⟨a97547, a97546, trivial⟩

theorem a97549 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97549 ⟨trivial, a97548, trivial⟩

theorem a97550 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2438.g97550 ⟨trivial, trivial, trivial, trivial⟩

theorem a97551 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2438.g97551 ⟨trivial, trivial, trivial, trivial⟩

theorem a97552 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2438.g97552 ⟨trivial, trivial, a97551, trivial⟩

theorem a97553 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97553 ⟨trivial, a97552, trivial⟩

theorem a97554 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2438.g97554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97555 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 55 Block2438.g97555 ⟨a97554, a97553, trivial, trivial, a97550, trivial, trivial, trivial, trivial⟩

theorem a97556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2438.g97556 ⟨a97555, a97549, trivial, trivial⟩

theorem a97557 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2438.g97557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97558 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2438.g97558 ⟨a97557, trivial, trivial⟩

theorem a97559 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2438.g97559 ⟨trivial, a97558, trivial⟩

theorem a97560 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2439.g97560 ⟨trivial, a97559, trivial, trivial⟩

theorem a97561 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97561 ⟨trivial, trivial, trivial, trivial⟩

theorem a97562 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2439.g97562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2439.g97563 ⟨a97562, a97561, trivial⟩

theorem a97564 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97564 ⟨trivial, a97563, trivial⟩

theorem a97565 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2439.g97565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97566 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2439.g97566 ⟨a97565, a97564, trivial, trivial⟩

theorem a97567 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97567 ⟨trivial, a97566, trivial⟩

theorem a97568 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97568 ⟨trivial, trivial, trivial, trivial⟩

theorem a97569 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97569 ⟨trivial, a97568, trivial⟩

theorem a97570 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2439.g97570 ⟨trivial, a97569, trivial, trivial, trivial⟩

theorem a97571 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2439.g97571 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97572 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97572 ⟨trivial, a97571, trivial⟩

theorem a97573 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2439.g97573 ⟨trivial, a97572, trivial, trivial⟩

theorem a97574 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2439.g97574 ⟨trivial, trivial, a97573, trivial⟩

theorem a97575 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97575 ⟨trivial, trivial, trivial, trivial⟩

theorem a97576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97576 ⟨trivial, trivial, trivial, trivial⟩

theorem a97577 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97577 ⟨trivial, a97576, trivial⟩

theorem a97578 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2439.g97578 ⟨trivial, a97577, trivial, trivial, trivial⟩

theorem a97579 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97579 ⟨trivial, a97578, trivial⟩

theorem a97580 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2439.g97580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97581 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2439.g97581 ⟨a97580, a97579, a97575, a97574, trivial, trivial, trivial, a97570, trivial⟩

theorem a97582 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2439.g97582 ⟨a97581, a97567, a97560, trivial, trivial, a97556, trivial⟩

theorem a97583 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2439.g97583 ⟨a97582, a97544, a97523, trivial⟩

theorem a97584 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2439.g97584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97585 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2439.g97585 ⟨a97584, trivial, trivial⟩

theorem a97586 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2439.g97586 ⟨trivial, trivial, a97585, trivial⟩

theorem a97587 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97587 ⟨trivial, a97586, trivial⟩

theorem a97588 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2439.g97588 ⟨a97587, a97583, trivial⟩

theorem a97589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97589 ⟨trivial, trivial, trivial, trivial⟩

theorem a97590 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97590 ⟨trivial, a97589, trivial⟩

theorem a97591 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2439.g97591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97592 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2439.g97592 ⟨trivial, trivial, trivial, trivial⟩

theorem a97593 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97593 ⟨trivial, a97592, trivial⟩

theorem a97594 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2439.g97594 ⟨trivial, a97593, trivial⟩

theorem a97595 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2439.g97595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2439.g97596 ⟨a97595, a97594, trivial, a97591, trivial, trivial, a97590, trivial⟩

theorem a97597 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2439.g97597 ⟨a97596, trivial, trivial⟩

theorem a97598 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2439.g97598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97599 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2439.g97599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
