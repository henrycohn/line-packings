module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2012
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2013
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2014
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2015
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0502

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2012.g80480 ⟨trivial, trivial, trivial⟩

theorem a80481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2012.g80481 ⟨trivial, trivial, trivial, trivial, a80480, trivial⟩

theorem a80482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2012.g80482 ⟨a80481, trivial, trivial⟩

theorem a80483 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2012.g80483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2012.g80484 ⟨a80483, trivial, trivial, trivial⟩

theorem a80485 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2012.g80485 ⟨a80484, a80482, trivial⟩

theorem a80486 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2012.g80486 ⟨trivial, trivial, trivial, trivial⟩

theorem a80487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80487 ⟨trivial, a80486, trivial⟩

theorem a80488 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2012.g80488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2012.g80489 ⟨a80488, trivial, trivial, a80487, trivial⟩

theorem a80490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2012.g80490 ⟨a80489, a80485, trivial⟩

theorem a80491 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2012.g80491 ⟨trivial, trivial, trivial⟩

theorem a80492 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2012.g80492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2012.g80493 ⟨a80492, trivial, a80491, trivial⟩

theorem a80494 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2012.g80494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80495 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2012.g80495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a80494, trivial⟩

theorem a80496 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2012.g80496 ⟨a80495, trivial, trivial, trivial, a80493, trivial⟩

theorem a80497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2012.g80497 ⟨a80496, a80490, trivial⟩

theorem a80498 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80498 ⟨trivial, a80497, trivial⟩

theorem a80499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2012.g80499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2012.g80500 ⟨a80499, trivial, trivial⟩

theorem a80501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80501 ⟨trivial, a80500, trivial⟩

theorem a80502 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2012.g80502 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80503 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2012.g80503 ⟨a80502, a80501, trivial⟩

theorem a80504 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2012.g80504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80505 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2012.g80505 ⟨a80504, trivial, a80503, trivial⟩

theorem a80506 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2012.g80506 ⟨trivial, trivial, trivial, trivial⟩

theorem a80507 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2012.g80507 ⟨trivial, trivial, trivial⟩

theorem a80508 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2012.g80508 ⟨trivial, a80507, a80506, trivial⟩

theorem a80509 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80509 ⟨trivial, a80508, trivial⟩

theorem a80510 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2012.g80510 ⟨trivial, trivial, trivial, trivial⟩

theorem a80511 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2012.g80511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2012.g80512 ⟨a80511, trivial, trivial, trivial⟩

theorem a80513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80513 ⟨trivial, a80512, trivial⟩

theorem a80514 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2012.g80514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80515 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2012.g80515 ⟨a80514, a80513, trivial⟩

theorem a80516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2012.g80516 ⟨trivial, trivial, trivial⟩

theorem a80517 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2012.g80517 ⟨trivial, a80516, trivial⟩

theorem a80518 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2012.g80518 ⟨trivial, trivial, trivial, trivial⟩

theorem a80519 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2012.g80519 ⟨trivial, trivial, trivial, trivial, trivial, a80518, trivial⟩

theorem a80520 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2013.g80520 ⟨a80519, a80517, a80515, trivial⟩

theorem a80521 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80521 ⟨trivial, a80520, trivial⟩

theorem a80522 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80522 ⟨trivial, trivial, trivial, trivial⟩

theorem a80523 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2013.g80523 ⟨trivial, trivial, trivial, a80522, trivial⟩

theorem a80524 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80524 ⟨trivial, trivial, trivial, trivial⟩

theorem a80525 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80525 ⟨trivial, a80524, trivial⟩

theorem a80526 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80526 ⟨trivial, trivial, trivial, trivial⟩

theorem a80527 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2013.g80527 ⟨trivial, trivial, trivial, a80526, trivial⟩

theorem a80528 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80528 ⟨trivial, a80527, trivial⟩

theorem a80529 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2013.g80529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80530 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2013.g80530 ⟨a80529, a80528, trivial, trivial, a80525, trivial, trivial, trivial, a80523, trivial⟩

theorem a80531 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2013.g80531 ⟨a80530, a80521, a80510, a80509, trivial, trivial, a80505, trivial⟩

theorem a80532 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2013.g80532 ⟨a80531, a80498, trivial, trivial⟩

theorem a80533 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80533 ⟨trivial, trivial, trivial, trivial⟩

theorem a80534 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80534 ⟨trivial, a80533, trivial⟩

theorem a80535 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2013.g80535 ⟨a80534, a80532, trivial⟩

theorem a80536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2013.g80536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2013.g80537 ⟨a80536, trivial, trivial⟩

theorem a80538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80538 ⟨trivial, a80537, trivial⟩

theorem a80539 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80539 ⟨trivial, a80538, trivial⟩

theorem a80540 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80540 ⟨trivial, a80539, trivial⟩

theorem a80541 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80541 ⟨trivial, a80540, trivial⟩

theorem a80542 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80542 ⟨trivial, trivial, trivial, trivial⟩

theorem a80543 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80543 ⟨trivial, a80542, trivial⟩

theorem a80544 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2013.g80544 ⟨trivial, a80543, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80545 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2013.g80545 ⟨a80544, a80541, trivial, trivial⟩

theorem a80546 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2013.g80546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80547 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2013.g80547 ⟨a80546, trivial, trivial, trivial⟩

theorem a80548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80548 ⟨trivial, a80547, trivial⟩

theorem a80549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2013.g80549 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80550 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2013.g80550 ⟨a80549, a80548, trivial⟩

theorem a80551 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80551 ⟨trivial, trivial, trivial, trivial⟩

theorem a80552 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2013.g80552 ⟨trivial, trivial, trivial, trivial, trivial, a80551, trivial⟩

theorem a80553 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2013.g80553 ⟨a80552, trivial, a80550, trivial⟩

theorem a80554 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80554 ⟨trivial, a80553, trivial⟩

theorem a80555 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2013.g80555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80556 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2013.g80556 ⟨trivial, trivial, trivial, trivial⟩

theorem a80557 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2013.g80557 ⟨trivial, trivial, trivial, a80556, trivial⟩

theorem a80558 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2013.g80558 ⟨trivial, a80557, trivial⟩

theorem a80559 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2013.g80559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80560 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2014.g80560 ⟨a80559, a80558, trivial, trivial, trivial, trivial, trivial, a80555, trivial⟩

theorem a80561 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2014.g80561 ⟨a80560, a80554, trivial, trivial, trivial⟩

theorem a80562 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80562 ⟨trivial, a80561, trivial⟩

theorem a80563 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2014.g80563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80564 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2014.g80564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80565 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80565 ⟨trivial, a80564, trivial⟩

theorem a80566 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2014.g80566 ⟨trivial, a80565, trivial, trivial, trivial, trivial⟩

theorem a80567 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80567 ⟨trivial, a80566, trivial⟩

theorem a80568 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2014.g80568 ⟨trivial, a80567, trivial, trivial, trivial, trivial, a80563, trivial⟩

theorem a80569 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2014.g80569 ⟨a80568, a80562, trivial, trivial, trivial, trivial, a80545, trivial⟩

theorem a80570 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2014.g80570 ⟨a80569, a80535, a80479, trivial, trivial, a80478, trivial⟩

theorem a80571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2014.g80571 ⟨a80570, a80436, trivial, trivial⟩

theorem a80572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2014.g80572 ⟨trivial, trivial, trivial, trivial⟩

theorem a80573 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2014.g80573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80574 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2014.g80574 ⟨a80573, trivial, trivial, trivial, trivial, a80572, trivial⟩

theorem a80575 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2014.g80575 ⟨a80574, trivial, trivial⟩

theorem a80576 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80576 ⟨trivial, a80575, trivial⟩

theorem a80577 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2014.g80577 ⟨trivial, a80576, trivial, trivial⟩

theorem a80578 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2014.g80578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2014.g80579 ⟨a80578, trivial, trivial⟩

theorem a80580 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80580 ⟨trivial, a80579, trivial⟩

theorem a80581 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80581 ⟨trivial, a80580, trivial⟩

theorem a80582 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2014.g80582 ⟨trivial, trivial, a80581, trivial⟩

theorem a80583 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2014.g80583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80584 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80584 ⟨trivial, a80583, trivial⟩

theorem a80585 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80585 ⟨trivial, a80584, trivial⟩

theorem a80586 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2014.g80586 ⟨trivial, trivial, trivial⟩

theorem a80587 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2014.g80587 ⟨trivial, trivial, trivial⟩

theorem a80588 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80588 ⟨trivial, a80587, trivial⟩

theorem a80589 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2014.g80589 ⟨trivial, a80588, trivial, a80586, trivial⟩

theorem a80590 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2014.g80590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2014.g80591 ⟨a80590, trivial, trivial⟩

theorem a80592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80592 ⟨trivial, a80591, trivial⟩

theorem a80593 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80593 ⟨trivial, a80592, trivial⟩

theorem a80594 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80594 ⟨trivial, a80593, trivial⟩

theorem a80595 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80595 ⟨trivial, a80594, trivial⟩

theorem a80596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2014.g80596 ⟨trivial, trivial, trivial, trivial⟩

theorem a80597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2014.g80597 ⟨trivial, a80596, trivial⟩

theorem a80598 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2014.g80598 ⟨trivial, trivial, a80597, trivial⟩

theorem a80599 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2014.g80599 ⟨trivial, trivial, trivial, a80598, trivial⟩

theorem a80600 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2015.g80600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80601 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2015.g80601 ⟨trivial, trivial, trivial, trivial⟩

theorem a80602 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80602 ⟨trivial, a80601, trivial⟩

theorem a80603 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2015.g80603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80604 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 190 Block2015.g80604 ⟨a80603, a80602, trivial, a80600, trivial, trivial, trivial, trivial, trivial, a80599, trivial⟩

theorem a80605 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2015.g80605 ⟨a80604, a80595, a80589, a80585, trivial, trivial, a80582, trivial⟩

theorem a80606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2015.g80606 ⟨a80605, trivial, trivial⟩

theorem a80607 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80607 ⟨trivial, a80606, trivial⟩

theorem a80608 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2015.g80608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80609 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2015.g80609 ⟨a80608, trivial, trivial, trivial⟩

theorem a80610 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2015.g80610 ⟨trivial, trivial, trivial, trivial⟩

theorem a80611 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80611 ⟨trivial, a80610, trivial⟩

theorem a80612 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2015.g80612 ⟨trivial, a80611, trivial, trivial⟩

theorem a80613 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2015.g80613 ⟨trivial, trivial, trivial⟩

theorem a80614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80614 ⟨trivial, a80613, trivial⟩

theorem a80615 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80615 ⟨trivial, a80614, trivial⟩

theorem a80616 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2015.g80616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80617 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2015.g80617 ⟨a80616, a80615, trivial, trivial⟩

theorem a80618 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80618 ⟨trivial, a80617, trivial⟩

theorem a80619 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2015.g80619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80620 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2015.g80620 ⟨a80619, a80618, trivial, a80612, trivial, trivial, trivial, a80609, trivial⟩

theorem a80621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2015.g80621 ⟨a80620, a80607, a80577, trivial, trivial⟩

theorem a80622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2015.g80622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2015.g80623 ⟨a80622, trivial, trivial⟩

theorem a80624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80624 ⟨trivial, a80623, trivial⟩

theorem a80625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2015.g80625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80626 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2015.g80626 ⟨a80625, a80624, trivial⟩

theorem a80627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2015.g80627 ⟨trivial, trivial, a80626, trivial⟩

theorem a80628 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2015.g80628 ⟨trivial, trivial, trivial, trivial⟩

theorem a80629 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80629 ⟨trivial, a80628, trivial⟩

theorem a80630 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80630 ⟨trivial, a80629, trivial⟩

theorem a80631 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2015.g80631 ⟨trivial, trivial, trivial⟩

theorem a80632 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80632 ⟨trivial, a80631, trivial⟩

theorem a80633 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2015.g80633 ⟨trivial, a80632, trivial, trivial⟩

theorem a80634 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2015.g80634 ⟨trivial, trivial, trivial⟩

theorem a80635 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2015.g80635 ⟨trivial, trivial, a80634, trivial⟩

theorem a80636 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2015.g80636 ⟨trivial, a80635, trivial⟩

theorem a80637 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2015.g80637 ⟨trivial, trivial, trivial, trivial⟩

theorem a80638 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2015.g80638 ⟨trivial, trivial, trivial, a80637, trivial⟩

theorem a80639 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2015.g80639 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
