module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0288
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0289
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0290
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0291
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0071

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a11520 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0288.g11520 ⟨a11519, a11518, trivial, trivial, trivial, trivial, trivial⟩

theorem a11521 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11522 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11522 ⟨trivial, a11521, trivial⟩

theorem a11523 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0288.g11523 ⟨trivial, a11522, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11524 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0288.g11524 ⟨a11523, trivial, trivial, a11520, trivial⟩

theorem a11525 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0288.g11525 ⟨trivial, trivial, trivial⟩

theorem a11526 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11526 ⟨trivial, a11525, trivial⟩

theorem a11527 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11528 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0288.g11528 ⟨a11527, a11526, trivial, trivial, trivial, trivial, trivial⟩

theorem a11529 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11530 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0288.g11530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a11529, trivial⟩

theorem a11531 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0288.g11531 ⟨a11530, trivial, a11528, trivial⟩

theorem a11532 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11532 ⟨trivial, a11531, trivial⟩

theorem a11533 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11534 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0288.g11534 ⟨trivial, trivial, trivial, a11533, trivial⟩

theorem a11535 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11536 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0288.g11536 ⟨trivial, trivial, trivial⟩

theorem a11537 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0288.g11537 ⟨trivial, a11536, trivial, trivial, a11535, trivial⟩

theorem a11538 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11538 ⟨trivial, a11537, trivial⟩

theorem a11539 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0288.g11539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11540 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0288.g11540 ⟨a11539, a11538, trivial, trivial, trivial, trivial, a11534, trivial⟩

theorem a11541 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0288.g11541 ⟨a11540, a11532, a11524, trivial⟩

theorem a11542 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0288.g11542 ⟨trivial, trivial, trivial, trivial⟩

theorem a11543 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0288.g11543 ⟨a11542, trivial⟩

theorem a11544 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0288.g11544 ⟨a11543, a11541, trivial⟩

theorem a11545 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11546 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0288.g11546 ⟨trivial, trivial, trivial, a11545, trivial⟩

theorem a11547 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0288.g11547 ⟨trivial, trivial, trivial, trivial⟩

theorem a11548 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11548 ⟨trivial, a11547, trivial⟩

theorem a11549 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0288.g11549 ⟨trivial, a11548, a11546, trivial⟩

theorem a11550 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11551 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0288.g11551 ⟨trivial, trivial, trivial, trivial, a11550, trivial⟩

theorem a11552 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11553 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0288.g11553 ⟨trivial, trivial, trivial, trivial, a11552, trivial⟩

theorem a11554 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0288.g11554 ⟨trivial, a11553, trivial⟩

theorem a11555 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0288.g11555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11556 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0288.g11556 ⟨a11555, a11554, trivial, a11551, trivial⟩

theorem a11557 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0288.g11557 ⟨a11556, trivial⟩

theorem a11558 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0288.g11558 ⟨trivial, a11557, trivial, trivial, a11549, trivial⟩

theorem a11559 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block0288.g11559 ⟨a11558, a11544, trivial, a11515, a11512, trivial⟩

theorem a11560 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0289.g11560 ⟨a11559, a11498, a11443, a11436, trivial⟩

theorem a11561 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0289.g11561 ⟨a11560, trivial⟩

theorem a11562 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11562 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11563 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0289.g11563 ⟨a11562, trivial, trivial, trivial, trivial, trivial⟩

theorem a11564 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0289.g11564 ⟨a11563, trivial, trivial, trivial⟩

theorem a11565 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0289.g11565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11566 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0289.g11566 ⟨a11565, trivial, trivial, trivial, trivial, trivial⟩

theorem a11567 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0289.g11567 ⟨a11566, trivial, a11564, trivial⟩

theorem a11568 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0289.g11568 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11569 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0289.g11569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11570 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0289.g11570 ⟨a11569, trivial, a11568, trivial⟩

theorem a11571 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0289.g11571 ⟨trivial, trivial, trivial⟩

theorem a11572 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0289.g11572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11573 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0289.g11573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11572, trivial⟩

theorem a11574 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0289.g11574 ⟨a11573, a11571, trivial, trivial, a11570, trivial⟩

theorem a11575 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0289.g11575 ⟨a11574, a11567, trivial⟩

theorem a11576 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11576 ⟨trivial, a11575, trivial⟩

theorem a11577 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0289.g11577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11578 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0289.g11578 ⟨a11577, trivial, trivial, trivial⟩

theorem a11579 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0289.g11579 ⟨trivial, trivial, a11578, trivial⟩

theorem a11580 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11580 ⟨trivial, trivial, trivial, trivial⟩

theorem a11581 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11581 ⟨trivial, a11580, trivial⟩

theorem a11582 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0289.g11582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11583 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0289.g11583 ⟨a11582, a11581, a11579, trivial⟩

theorem a11584 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11584 ⟨trivial, a11583, trivial⟩

theorem a11585 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0289.g11585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11586 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11586 ⟨trivial, a11585, trivial⟩

theorem a11587 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0289.g11587 ⟨trivial, a11586, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11588 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0289.g11588 ⟨a11587, a11584, trivial, trivial, trivial, trivial, trivial⟩

theorem a11589 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0289.g11589 ⟨a11588, a11576, trivial, trivial⟩

theorem a11590 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0289.g11590 ⟨trivial, trivial, trivial, trivial⟩

theorem a11591 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11591 ⟨trivial, a11590, trivial⟩

theorem a11592 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0289.g11592 ⟨a11591, a11589, trivial⟩

theorem a11593 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0289.g11593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11594 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0289.g11594 ⟨a11593, trivial, trivial, trivial, trivial, trivial⟩

theorem a11595 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0289.g11595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11596 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0289.g11596 ⟨a11595, trivial, a11594, trivial⟩

theorem a11597 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0289.g11597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11598 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0289.g11598 ⟨a11597, a11596, trivial⟩

theorem a11599 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0289.g11599 ⟨trivial, a11598, trivial⟩

theorem a11600 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0290.g11600 ⟨trivial, trivial, trivial, trivial⟩

theorem a11601 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11601 ⟨trivial, a11600, trivial⟩

theorem a11602 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0290.g11602 ⟨trivial, a11601, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11603 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0290.g11603 ⟨a11602, a11599, trivial, trivial⟩

theorem a11604 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0290.g11604 ⟨trivial, trivial, trivial, trivial⟩

theorem a11605 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0290.g11605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11606 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0290.g11606 ⟨a11605, trivial, trivial, trivial, trivial, trivial⟩

theorem a11607 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0290.g11607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11608 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0290.g11608 ⟨a11607, trivial, trivial, a11606, trivial⟩

theorem a11609 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11610 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11611 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11611 ⟨trivial, a11610, trivial⟩

theorem a11612 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0290.g11612 ⟨trivial, a11611, trivial, trivial, trivial, trivial, a11609, trivial⟩

theorem a11613 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0290.g11613 ⟨a11612, a11608, trivial⟩

theorem a11614 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11614 ⟨trivial, a11613, trivial⟩

theorem a11615 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0290.g11615 ⟨trivial, trivial, trivial, trivial⟩

theorem a11616 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11616 ⟨trivial, a11615, trivial⟩

theorem a11617 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0290.g11617 ⟨trivial, a11616, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11618 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0290.g11618 ⟨a11617, a11614, trivial, trivial, trivial⟩

theorem a11619 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11619 ⟨trivial, a11618, trivial⟩

theorem a11620 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0290.g11620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11621 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11621 ⟨trivial, a11620, trivial⟩

theorem a11622 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11622 ⟨trivial, a11621, trivial⟩

theorem a11623 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0290.g11623 ⟨trivial, a11622, trivial, trivial, trivial⟩

theorem a11624 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11625 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0290.g11625 ⟨trivial, trivial, a11624, trivial⟩

theorem a11626 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11626 ⟨trivial, a11625, trivial⟩

theorem a11627 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0290.g11627 ⟨trivial, a11626, trivial, trivial, trivial, trivial⟩

theorem a11628 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11628 ⟨trivial, a11627, trivial⟩

theorem a11629 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11630 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0290.g11630 ⟨a11629, a11628, trivial, trivial, trivial, a11623, trivial⟩

theorem a11631 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block0290.g11631 ⟨a11630, a11619, trivial, a11604, trivial, a11603, trivial⟩

theorem a11632 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0290.g11632 ⟨a11631, a11592, trivial, trivial⟩

theorem a11633 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0290.g11633 ⟨a11632, a11561, trivial⟩

theorem a11634 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0290.g11634 ⟨trivial, trivial, trivial, trivial⟩

theorem a11635 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0290.g11635 ⟨a11634, trivial⟩

theorem a11636 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11637 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0290.g11637 ⟨a11636, trivial, trivial⟩

theorem a11638 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0290.g11638 ⟨trivial, a11637, trivial⟩

theorem a11639 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0290.g11639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11640 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0291.g11640 ⟨a11639, trivial, trivial⟩

theorem a11641 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0291.g11641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11642 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11642 ⟨a11641, a11640, trivial⟩

theorem a11643 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11643 ⟨trivial, a11642, trivial⟩

theorem a11644 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11644 ⟨trivial, trivial, trivial, trivial⟩

theorem a11645 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11645 ⟨trivial, a11644, trivial⟩

theorem a11646 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11646 ⟨trivial, trivial, trivial, trivial⟩

theorem a11647 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11647 ⟨trivial, a11646, trivial⟩

theorem a11648 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0291.g11648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11649 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0291.g11649 ⟨a11648, a11647, trivial, trivial, trivial, a11645, trivial⟩

theorem a11650 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0291.g11650 ⟨a11649, a11643, a11638, trivial⟩

theorem a11651 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11651 ⟨trivial, a11650, trivial⟩

theorem a11652 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11652 ⟨trivial, a11651, trivial⟩

theorem a11653 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0291.g11653 ⟨trivial, trivial, trivial⟩

theorem a11654 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11654 ⟨trivial, a11653, trivial⟩

theorem a11655 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11655 ⟨trivial, trivial, trivial, trivial⟩

theorem a11656 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11656 ⟨trivial, a11655, trivial⟩

theorem a11657 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11657 ⟨trivial, trivial, trivial, trivial⟩

theorem a11658 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11658 ⟨trivial, a11657, trivial⟩

theorem a11659 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11660 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0291.g11660 ⟨a11659, a11658, trivial, trivial, trivial, a11656, trivial⟩

theorem a11661 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0291.g11661 ⟨a11660, a11654, trivial, trivial⟩

theorem a11662 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11663 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11663 ⟨a11662, a11661, trivial⟩

theorem a11664 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0291.g11664 ⟨trivial, trivial, trivial⟩

theorem a11665 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11665 ⟨trivial, a11664, trivial⟩

theorem a11666 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0291.g11666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11667 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0291.g11667 ⟨a11666, a11665, trivial, trivial, trivial⟩

theorem a11668 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11668 ⟨trivial, a11667, trivial⟩

theorem a11669 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0291.g11669 ⟨trivial, trivial, trivial, trivial⟩

theorem a11670 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0291.g11670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11671 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11671 ⟨trivial, a11670, trivial⟩

theorem a11672 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0291.g11672 ⟨trivial, a11671, trivial, trivial, trivial, trivial, trivial, a11669, trivial⟩

theorem a11673 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0291.g11673 ⟨a11672, trivial, trivial, trivial, a11668, trivial⟩

theorem a11674 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0291.g11674 ⟨a11673, a11663, trivial⟩

theorem a11675 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0291.g11675 ⟨trivial, a11674, trivial⟩

theorem a11676 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0291.g11676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11677 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0291.g11677 ⟨a11676, trivial, trivial, trivial⟩

theorem a11678 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0291.g11678 ⟨a11677, trivial⟩

theorem a11679 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0291.g11679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
