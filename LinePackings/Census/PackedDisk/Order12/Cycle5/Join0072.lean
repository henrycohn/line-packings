module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0288
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0289
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0290
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0291
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0070
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0071

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a11520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0288.g11520 ⟨a11519, trivial, trivial⟩

theorem a11521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11521 ⟨trivial, a11520, trivial⟩

theorem a11522 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11522 ⟨trivial, a11521, trivial⟩

theorem a11523 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0288.g11523 ⟨trivial, trivial, trivial, trivial⟩

theorem a11524 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11524 ⟨trivial, a11523, trivial⟩

theorem a11525 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0288.g11525 ⟨trivial, a11524, trivial, trivial, trivial, trivial, trivial⟩

theorem a11526 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0288.g11526 ⟨a11525, a11522, a11518, trivial⟩

theorem a11527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0288.g11527 ⟨trivial, trivial, trivial⟩

theorem a11528 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0288.g11528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11529 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0288.g11529 ⟨trivial, trivial, a11528, trivial⟩

theorem a11530 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11530 ⟨trivial, a11529, trivial⟩

theorem a11531 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0288.g11531 ⟨trivial, a11530, trivial, trivial, trivial, trivial, trivial⟩

theorem a11532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0288.g11532 ⟨a11531, a11527, trivial, trivial⟩

theorem a11533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0288.g11533 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11534 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0288.g11534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0288.g11535 ⟨a11534, trivial, a11533, trivial⟩

theorem a11536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11536 ⟨trivial, a11535, trivial⟩

theorem a11537 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11537 ⟨trivial, a11536, trivial⟩

theorem a11538 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0288.g11538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11539 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0288.g11539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11540 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11540 ⟨trivial, a11539, trivial⟩

theorem a11541 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11541 ⟨trivial, a11540, trivial⟩

theorem a11542 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0288.g11542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11543 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0288.g11543 ⟨trivial, trivial, a11542, trivial⟩

theorem a11544 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11544 ⟨trivial, a11543, trivial⟩

theorem a11545 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0288.g11545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11546 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0288.g11546 ⟨a11545, a11544, a11541, trivial, trivial, trivial, a11538, trivial⟩

theorem a11547 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0288.g11547 ⟨a11546, a11537, trivial, trivial⟩

theorem a11548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11548 ⟨trivial, a11547, trivial⟩

theorem a11549 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0288.g11549 ⟨trivial, trivial, trivial, trivial⟩

theorem a11550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0288.g11550 ⟨trivial, a11549, trivial, trivial⟩

theorem a11551 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0288.g11551 ⟨trivial, trivial, trivial, trivial⟩

theorem a11552 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11552 ⟨trivial, a11551, trivial⟩

theorem a11553 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0288.g11553 ⟨trivial, a11552, trivial, trivial, trivial⟩

theorem a11554 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11554 ⟨trivial, a11553, trivial⟩

theorem a11555 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0288.g11555 ⟨trivial, a11554, trivial, trivial, trivial, a11550, trivial⟩

theorem a11556 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0288.g11556 ⟨a11555, a11548, a11532, trivial⟩

theorem a11557 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0288.g11557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11558 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0288.g11558 ⟨a11557, trivial, trivial, trivial⟩

theorem a11559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0288.g11559 ⟨trivial, a11558, trivial⟩

theorem a11560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11560 ⟨trivial, a11559, trivial⟩

theorem a11561 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0289.g11561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11562 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11562 ⟨trivial, a11561, trivial⟩

theorem a11563 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11563 ⟨trivial, a11562, trivial⟩

theorem a11564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0289.g11564 ⟨trivial, trivial, a11563, trivial, trivial, trivial, trivial⟩

theorem a11565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0289.g11565 ⟨a11564, a11560, trivial, trivial⟩

theorem a11566 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0289.g11566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0289.g11567 ⟨a11566, trivial, trivial, trivial⟩

theorem a11568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11568 ⟨trivial, a11567, trivial⟩

theorem a11569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11569 ⟨trivial, a11568, trivial⟩

theorem a11570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0289.g11570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11571 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0289.g11571 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11572 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11572 ⟨trivial, a11571, trivial⟩

theorem a11573 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11573 ⟨trivial, a11572, trivial⟩

theorem a11574 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0289.g11574 ⟨trivial, trivial, a11573, trivial, trivial, trivial, a11570, trivial⟩

theorem a11575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0289.g11575 ⟨a11574, a11569, trivial, trivial⟩

theorem a11576 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11576 ⟨trivial, a11575, trivial⟩

theorem a11577 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0289.g11577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11578 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11578 ⟨trivial, a11577, trivial⟩

theorem a11579 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0289.g11579 ⟨trivial, a11578, trivial, trivial, trivial, trivial⟩

theorem a11580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0289.g11580 ⟨a11579, a11576, a11565, trivial⟩

theorem a11581 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11581 ⟨trivial, a11580, trivial⟩

theorem a11582 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0289.g11582 ⟨trivial, trivial, trivial, trivial⟩

theorem a11583 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11583 ⟨trivial, a11582, trivial⟩

theorem a11584 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0289.g11584 ⟨trivial, a11583, trivial, trivial, trivial⟩

theorem a11585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0289.g11585 ⟨trivial, trivial, trivial, trivial⟩

theorem a11586 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11586 ⟨trivial, a11585, trivial⟩

theorem a11587 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0289.g11587 ⟨trivial, a11586, trivial, trivial, trivial⟩

theorem a11588 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0289.g11588 ⟨trivial, trivial, trivial⟩

theorem a11589 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0289.g11589 ⟨trivial, a11588, trivial, trivial, trivial⟩

theorem a11590 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11590 ⟨trivial, a11589, trivial⟩

theorem a11591 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0289.g11591 ⟨trivial, a11590, trivial, a11587, trivial⟩

theorem a11592 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11592 ⟨trivial, a11591, trivial⟩

theorem a11593 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0289.g11593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11594 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0289.g11594 ⟨a11593, a11592, trivial, trivial, trivial, a11584, trivial⟩

theorem a11595 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0289.g11595 ⟨a11594, a11581, a11556, trivial⟩

theorem a11596 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0289.g11596 ⟨a11595, trivial⟩

theorem a11597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0289.g11597 ⟨trivial, trivial, trivial, trivial⟩

theorem a11598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11598 ⟨trivial, a11597, trivial⟩

theorem a11599 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0289.g11599 ⟨trivial, a11598, trivial⟩

theorem a11600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0290.g11600 ⟨trivial, a11599, trivial, trivial⟩

theorem a11601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11601 ⟨trivial, a11600, trivial⟩

theorem a11602 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0290.g11602 ⟨trivial, a11601, trivial, trivial⟩

theorem a11603 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0290.g11603 ⟨trivial, trivial, trivial, trivial⟩

theorem a11604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0290.g11604 ⟨trivial, trivial, a11603, trivial⟩

theorem a11605 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11605 ⟨trivial, a11604, trivial⟩

theorem a11606 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0290.g11606 ⟨trivial, a11605, trivial, a11602, trivial⟩

theorem a11607 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0290.g11607 ⟨a11606, trivial⟩

theorem a11608 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0290.g11608 ⟨a11607, a11596, trivial, trivial, trivial, a11526, trivial⟩

theorem a11609 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0290.g11609 ⟨a11608, a11511, a11402, trivial, a11353, trivial⟩

theorem a11610 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0290.g11610 ⟨a11609, trivial, trivial⟩

theorem a11611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0290.g11611 ⟨a11610, trivial, trivial⟩

theorem a11612 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0290.g11612 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11613 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0290.g11613 ⟨a11612, trivial⟩

theorem a11614 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11614 ⟨trivial, a11613, trivial⟩

theorem a11615 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0290.g11615 ⟨trivial, a11614, trivial, trivial, trivial, trivial, trivial⟩

theorem a11616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0290.g11616 ⟨a11615, trivial, trivial⟩

theorem a11617 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0290.g11617 ⟨a11616, trivial, trivial⟩

theorem a11618 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0290.g11618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11619 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0290.g11619 ⟨a11618, a11617, trivial⟩

theorem a11620 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0290.g11620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0290.g11621 ⟨a11620, trivial, a11619, trivial⟩

theorem a11622 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0290.g11622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11623 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11623 ⟨trivial, a11622, trivial⟩

theorem a11624 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11624 ⟨trivial, a11623, trivial⟩

theorem a11625 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0290.g11625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11626 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0290.g11626 ⟨a11625, a11624, trivial, trivial, trivial⟩

theorem a11627 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0290.g11627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11628 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0290.g11628 ⟨a11627, a11626, trivial⟩

theorem a11629 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11629 ⟨trivial, a11628, trivial⟩

theorem a11630 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0290.g11630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11631 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0290.g11631 ⟨trivial, trivial, a11630, trivial⟩

theorem a11632 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11632 ⟨trivial, a11631, trivial⟩

theorem a11633 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0290.g11633 ⟨trivial, a11632, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0290.g11634 ⟨a11633, a11629, trivial, trivial, trivial⟩

theorem a11635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0290.g11635 ⟨a11634, trivial, trivial⟩

theorem a11636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0290.g11636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11637 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0290.g11637 ⟨a11636, a11635, trivial⟩

theorem a11638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0290.g11638 ⟨trivial, trivial, trivial⟩

theorem a11639 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0290.g11639 ⟨trivial, a11638, trivial⟩

theorem a11640 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0291.g11640 ⟨trivial, a11639, trivial, trivial⟩

theorem a11641 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11641 ⟨trivial, a11640, trivial⟩

theorem a11642 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11642 ⟨trivial, a11641, trivial⟩

theorem a11643 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0291.g11643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11644 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0291.g11644 ⟨a11643, a11642, trivial, trivial, trivial, trivial⟩

theorem a11645 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0291.g11645 ⟨a11644, a11637, trivial⟩

theorem a11646 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11646 ⟨trivial, a11645, trivial⟩

theorem a11647 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0291.g11647 ⟨trivial, trivial, trivial, trivial⟩

theorem a11648 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0291.g11648 ⟨trivial, trivial, trivial, a11647, trivial⟩

theorem a11649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0291.g11649 ⟨trivial, trivial, trivial, trivial⟩

theorem a11650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11650 ⟨trivial, a11649, trivial⟩

theorem a11651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0291.g11651 ⟨a11650, trivial⟩

theorem a11652 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0291.g11652 ⟨trivial, a11651, trivial, trivial⟩

theorem a11653 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11653 ⟨trivial, a11652, trivial⟩

theorem a11654 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0291.g11654 ⟨trivial, trivial, a11653, trivial⟩

theorem a11655 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0291.g11655 ⟨trivial, trivial, trivial⟩

theorem a11656 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11656 ⟨trivial, a11655, trivial⟩

theorem a11657 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0291.g11657 ⟨trivial, a11656, trivial, trivial⟩

theorem a11658 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0291.g11658 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11659 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11659 ⟨trivial, a11658, trivial⟩

theorem a11660 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11660 ⟨trivial, a11659, trivial⟩

theorem a11661 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0291.g11661 ⟨trivial, a11660, trivial, trivial, trivial, trivial⟩

theorem a11662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0291.g11662 ⟨a11661, trivial, trivial⟩

theorem a11663 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11663 ⟨trivial, a11662, trivial⟩

theorem a11664 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0291.g11664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11665 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0291.g11665 ⟨a11664, trivial, a11663, trivial⟩

theorem a11666 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11666 ⟨trivial, a11665, trivial⟩

theorem a11667 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0291.g11667 ⟨trivial, trivial, trivial, trivial⟩

theorem a11668 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11668 ⟨trivial, a11667, trivial⟩

theorem a11669 : GoodAt (mkPar 12 5) tab12 [6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0291.g11669 ⟨trivial, a11668, trivial, trivial⟩

theorem a11670 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0291.g11670 ⟨trivial, trivial, trivial, trivial⟩

theorem a11671 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0291.g11671 ⟨trivial, trivial, trivial, a11670, trivial⟩

theorem a11672 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0291.g11672 ⟨trivial, a11671, trivial⟩

theorem a11673 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 703 Block0291.g11673 ⟨trivial, a11672, trivial, a11669, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11674 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0291.g11674 ⟨a11673, a11666, trivial, a11657, a11654, trivial, trivial, trivial, a11648, trivial⟩

theorem a11675 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0291.g11675 ⟨a11674, a11646, trivial, trivial, a11621, trivial⟩

theorem a11676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0291.g11676 ⟨a11675, trivial, trivial⟩

theorem a11677 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0291.g11677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11678 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0291.g11678 ⟨a11677, trivial, trivial⟩

theorem a11679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0291.g11679 ⟨a11678, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
