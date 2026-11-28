module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0288
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0289
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0290
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0291
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0071

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a11520 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11520 ⟨trivial, a11519, trivial⟩

theorem a11521 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0288.g11521 ⟨trivial, a11520, trivial, trivial, trivial, a11518, trivial⟩

theorem a11522 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0288.g11522 ⟨a11521, trivial, a11517, trivial⟩

theorem a11523 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0288.g11523 ⟨trivial, trivial, trivial, trivial⟩

theorem a11524 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11524 ⟨trivial, a11523, trivial⟩

theorem a11525 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11525 ⟨trivial, a11524, trivial⟩

theorem a11526 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11527 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0288.g11527 ⟨a11526, a11525, trivial, trivial, trivial⟩

theorem a11528 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0288.g11528 ⟨trivial, trivial, trivial⟩

theorem a11529 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11530 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0288.g11530 ⟨a11529, a11528, trivial, trivial, trivial⟩

theorem a11531 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11531 ⟨trivial, a11530, trivial⟩

theorem a11532 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0288.g11532 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11533 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0288.g11533 ⟨trivial, trivial, trivial⟩

theorem a11534 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0288.g11534 ⟨trivial, a11533, trivial, trivial, trivial, trivial, a11532, trivial⟩

theorem a11535 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0288.g11535 ⟨a11534, a11531, a11527, trivial⟩

theorem a11536 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11536 ⟨trivial, a11535, trivial⟩

theorem a11537 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0288.g11537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11538 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0288.g11538 ⟨trivial, trivial, trivial, a11537, trivial⟩

theorem a11539 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0288.g11539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11540 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0288.g11540 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11541 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11541 ⟨trivial, a11540, trivial⟩

theorem a11542 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0288.g11542 ⟨trivial, a11541, trivial, a11539, trivial⟩

theorem a11543 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11543 ⟨trivial, a11542, trivial⟩

theorem a11544 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0288.g11544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11545 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0288.g11545 ⟨a11544, a11543, trivial, trivial, trivial, trivial, a11538, trivial⟩

theorem a11546 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0288.g11546 ⟨a11545, a11536, trivial, trivial, trivial, a11522, trivial⟩

theorem a11547 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0288.g11547 ⟨a11546, a11515, a11489, trivial⟩

theorem a11548 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0288.g11548 ⟨trivial, trivial, trivial⟩

theorem a11549 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11549 ⟨trivial, a11548, trivial⟩

theorem a11550 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0288.g11550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11551 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0288.g11551 ⟨a11550, a11549, trivial, trivial⟩

theorem a11552 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11552 ⟨trivial, a11551, trivial⟩

theorem a11553 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0288.g11553 ⟨a11552, a11547, trivial⟩

theorem a11554 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0288.g11554 ⟨trivial, trivial, trivial, trivial⟩

theorem a11555 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11555 ⟨trivial, a11554, trivial⟩

theorem a11556 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0288.g11556 ⟨trivial, a11555, trivial, trivial, trivial, trivial⟩

theorem a11557 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0288.g11557 ⟨a11556, trivial, trivial⟩

theorem a11558 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0288.g11558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11559 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0288.g11559 ⟨a11558, a11557, trivial⟩

theorem a11560 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11561 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0289.g11561 ⟨trivial, trivial, a11560, trivial⟩

theorem a11562 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0289.g11562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11561, trivial⟩

theorem a11563 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0289.g11563 ⟨a11562, trivial, trivial, trivial⟩

theorem a11564 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0289.g11564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11565 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0289.g11565 ⟨a11564, a11563, trivial⟩

theorem a11566 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11566 ⟨trivial, a11565, trivial⟩

theorem a11567 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11567 ⟨trivial, trivial, trivial, trivial⟩

theorem a11568 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0289.g11568 ⟨trivial, trivial, a11567, trivial⟩

theorem a11569 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0289.g11569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11570 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0289.g11570 ⟨trivial, trivial, a11569, trivial⟩

theorem a11571 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11571 ⟨trivial, a11570, trivial⟩

theorem a11572 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0289.g11572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11573 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0289.g11573 ⟨a11572, a11571, trivial, trivial, trivial, trivial, a11568, trivial⟩

theorem a11574 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0289.g11574 ⟨a11573, a11566, a11559, trivial⟩

theorem a11575 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11575 ⟨trivial, trivial, trivial, trivial⟩

theorem a11576 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0289.g11576 ⟨trivial, trivial, a11575, trivial⟩

theorem a11577 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11577 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11578 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0289.g11578 ⟨a11577, trivial, trivial, trivial⟩

theorem a11579 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11580 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11580 ⟨trivial, a11579, trivial⟩

theorem a11581 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0289.g11581 ⟨trivial, a11580, trivial, trivial, trivial, trivial⟩

theorem a11582 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0289.g11582 ⟨a11581, trivial, a11578, trivial⟩

theorem a11583 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11583 ⟨trivial, trivial, trivial, trivial⟩

theorem a11584 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11584 ⟨trivial, trivial, trivial, trivial⟩

theorem a11585 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0289.g11585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11586 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0289.g11586 ⟨a11585, a11584, trivial, trivial, trivial⟩

theorem a11587 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11588 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11588 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11589 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11589 ⟨trivial, a11588, trivial⟩

theorem a11590 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0289.g11590 ⟨trivial, a11589, trivial, trivial, trivial, trivial, a11587, trivial⟩

theorem a11591 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0289.g11591 ⟨a11590, trivial, a11586, trivial⟩

theorem a11592 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11592 ⟨trivial, a11591, trivial⟩

theorem a11593 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0289.g11593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11594 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0289.g11594 ⟨trivial, trivial, trivial, a11593, trivial⟩

theorem a11595 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11596 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11597 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11597 ⟨trivial, a11596, trivial⟩

theorem a11598 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0289.g11598 ⟨trivial, a11597, trivial, a11595, trivial⟩

theorem a11599 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11599 ⟨trivial, a11598, trivial⟩

theorem a11600 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0290.g11600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11601 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0290.g11601 ⟨a11600, a11599, trivial, trivial, trivial, trivial, a11594, trivial⟩

theorem a11602 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0290.g11602 ⟨a11601, a11592, a11583, a11582, trivial⟩

theorem a11603 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11604 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11604 ⟨trivial, a11603, trivial⟩

theorem a11605 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0290.g11605 ⟨a11604, a11602, trivial⟩

theorem a11606 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11607 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0290.g11607 ⟨trivial, trivial, a11606, trivial⟩

theorem a11608 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11608 ⟨trivial, a11607, trivial⟩

theorem a11609 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0290.g11609 ⟨trivial, a11608, trivial, trivial, trivial⟩

theorem a11610 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11611 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0290.g11611 ⟨trivial, trivial, a11610, trivial⟩

theorem a11612 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11612 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11613 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11614 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0290.g11614 ⟨trivial, trivial, trivial, trivial⟩

theorem a11615 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 12 Block0290.g11615 ⟨trivial, trivial, a11614, a11613, trivial⟩

theorem a11616 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11616 ⟨trivial, a11615, trivial⟩

theorem a11617 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0290.g11617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11618 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0290.g11618 ⟨a11617, a11616, trivial, trivial, a11612, trivial⟩

theorem a11619 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11619 ⟨trivial, a11618, trivial⟩

theorem a11620 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11621 : GoodAt (mkPar 10 4) tab10 [3, 4, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0290.g11621 ⟨a11620, trivial⟩

theorem a11622 : GoodAt (mkPar 10 4) tab10 [4, 4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0290.g11622 ⟨a11621, trivial, trivial, trivial, trivial⟩

theorem a11623 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0290.g11623 ⟨a11622, a11619, a11611, trivial, a11609, trivial⟩

theorem a11624 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0290.g11624 ⟨a11623, a11605, a11576, trivial, a11574, trivial⟩

theorem a11625 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0290.g11625 ⟨a11624, a11553, trivial, a11472, trivial⟩

theorem a11626 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0290.g11626 ⟨a11625, a11409, trivial⟩

theorem a11627 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11628 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0290.g11628 ⟨a11627, trivial, trivial, trivial⟩

theorem a11629 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11629 ⟨trivial, a11628, trivial⟩

theorem a11630 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11630 ⟨trivial, a11629, trivial⟩

theorem a11631 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11632 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11633 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11633 ⟨trivial, a11632, trivial⟩

theorem a11634 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0290.g11634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11635 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0290.g11635 ⟨a11634, a11633, a11631, trivial⟩

theorem a11636 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11637 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0290.g11637 ⟨a11636, a11635, trivial⟩

theorem a11638 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11639 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0290.g11639 ⟨a11638, trivial⟩

theorem a11640 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11640 ⟨trivial, a11639, trivial⟩

theorem a11641 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11642 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11643 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11643 ⟨trivial, a11642, trivial⟩

theorem a11644 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11645 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0291.g11645 ⟨a11644, a11643, a11641, trivial⟩

theorem a11646 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11646 ⟨trivial, a11645, trivial⟩

theorem a11647 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11648 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0291.g11648 ⟨trivial, trivial, a11647, trivial⟩

theorem a11649 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11650 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0291.g11650 ⟨a11649, trivial⟩

theorem a11651 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0291.g11651 ⟨trivial, a11650, trivial, a11648, trivial⟩

theorem a11652 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0291.g11652 ⟨a11651, a11646, a11640, a11637, trivial⟩

theorem a11653 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11653 ⟨a11652, a11630, trivial⟩

theorem a11654 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0291.g11654 ⟨a11653, trivial⟩

theorem a11655 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11655 ⟨trivial, trivial, trivial, trivial⟩

theorem a11656 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0291.g11656 ⟨a11655, trivial, trivial⟩

theorem a11657 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11657 ⟨trivial, trivial, trivial, trivial⟩

theorem a11658 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11658 ⟨trivial, a11657, trivial⟩

theorem a11659 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0291.g11659 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11660 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0291.g11660 ⟨a11659, a11658, trivial, trivial, trivial⟩

theorem a11661 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11661 ⟨a11660, a11656, trivial⟩

theorem a11662 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11663 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0291.g11663 ⟨a11662, trivial, trivial, trivial⟩

theorem a11664 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11664 ⟨a11663, a11661, trivial⟩

theorem a11665 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0291.g11665 ⟨trivial, trivial, trivial⟩

theorem a11666 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11667 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11667 ⟨a11666, a11665, trivial⟩

theorem a11668 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0291.g11668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11669 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0291.g11669 ⟨a11668, trivial, a11667, trivial⟩

theorem a11670 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11670 ⟨trivial, trivial, trivial, trivial⟩

theorem a11671 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11671 ⟨trivial, trivial, trivial, trivial⟩

theorem a11672 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11672 ⟨trivial, a11671, trivial⟩

theorem a11673 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11674 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0291.g11674 ⟨a11673, a11672, a11670, trivial⟩

theorem a11675 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0291.g11675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11676 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11676 ⟨a11675, a11674, trivial⟩

theorem a11677 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11677 ⟨trivial, a11676, trivial⟩

theorem a11678 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11678 ⟨trivial, trivial, trivial, trivial⟩

theorem a11679 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0291.g11679 ⟨trivial, trivial, trivial, a11678, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
