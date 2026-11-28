module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2588
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2589
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2590
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2591
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0646

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103520 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2588.g103520 ⟨a103519, trivial, trivial, trivial, trivial⟩

theorem a103521 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2588.g103521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103522 ⟨trivial, a103521, trivial⟩

theorem a103523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103523 ⟨trivial, a103522, trivial⟩

theorem a103524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2588.g103524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103525 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2588.g103525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a103524, trivial⟩

theorem a103526 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2588.g103526 ⟨a103525, a103523, a103520, trivial⟩

theorem a103527 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103527 ⟨trivial, a103526, trivial⟩

theorem a103528 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103528 ⟨trivial, a103527, trivial⟩

theorem a103529 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2588.g103529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2588.g103530 ⟨a103529, trivial, trivial, trivial, trivial⟩

theorem a103531 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2588.g103531 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103532 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103532 ⟨trivial, a103531, trivial⟩

theorem a103533 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103533 ⟨trivial, a103532, trivial⟩

theorem a103534 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2588.g103534 ⟨trivial, trivial, trivial, trivial⟩

theorem a103535 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2588.g103535 ⟨a103534, trivial⟩

theorem a103536 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2588.g103536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103537 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2588.g103537 ⟨a103536, a103535, a103533, trivial, trivial, trivial, a103530, trivial⟩

theorem a103538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2588.g103538 ⟨a103537, a103528, trivial, trivial⟩

theorem a103539 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2588.g103539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103540 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103540 ⟨trivial, a103539, trivial⟩

theorem a103541 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2588.g103541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103542 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2588.g103542 ⟨a103541, a103540, trivial, trivial, trivial, trivial⟩

theorem a103543 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2588.g103543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103544 ⟨trivial, a103543, trivial⟩

theorem a103545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103545 ⟨trivial, a103544, trivial⟩

theorem a103546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2588.g103546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103547 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2588.g103547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103548 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103548 ⟨trivial, a103547, trivial⟩

theorem a103549 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2588.g103549 ⟨trivial, a103548, trivial, trivial, trivial, trivial, a103546, trivial⟩

theorem a103550 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2588.g103550 ⟨a103549, a103545, a103542, trivial⟩

theorem a103551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103551 ⟨trivial, a103550, trivial⟩

theorem a103552 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2588.g103552 ⟨trivial, trivial, trivial, trivial⟩

theorem a103553 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2588.g103553 ⟨a103552, a103551, trivial⟩

theorem a103554 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2588.g103554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103555 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2588.g103555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2588.g103556 ⟨a103555, trivial, trivial, a103554, trivial⟩

theorem a103557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2588.g103557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103558 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2588.g103558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103559 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2588.g103559 ⟨trivial, a103558, trivial⟩

theorem a103560 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2589.g103560 ⟨trivial, a103559, trivial, a103557, trivial⟩

theorem a103561 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103561 ⟨trivial, a103560, trivial⟩

theorem a103562 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103562 ⟨trivial, a103561, trivial⟩

theorem a103563 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2589.g103563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103564 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2589.g103564 ⟨trivial, trivial, a103563, trivial⟩

theorem a103565 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103565 ⟨trivial, a103564, trivial⟩

theorem a103566 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2589.g103566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103567 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2589.g103567 ⟨a103566, a103565, a103562, trivial, trivial, trivial, a103556, trivial⟩

theorem a103568 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2589.g103568 ⟨a103567, a103553, trivial, trivial⟩

theorem a103569 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103569 ⟨trivial, trivial, trivial, trivial⟩

theorem a103570 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103570 ⟨trivial, a103569, trivial⟩

theorem a103571 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2589.g103571 ⟨a103570, a103568, trivial⟩

theorem a103572 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103572 ⟨trivial, trivial, trivial, trivial⟩

theorem a103573 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103573 ⟨trivial, trivial, trivial, trivial⟩

theorem a103574 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103574 ⟨trivial, a103573, trivial⟩

theorem a103575 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2589.g103575 ⟨trivial, a103574, a103572, trivial⟩

theorem a103576 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2589.g103576 ⟨a103575, a103571, a103538, trivial⟩

theorem a103577 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2589.g103577 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103578 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2589.g103578 ⟨trivial, trivial, trivial, a103577, trivial⟩

theorem a103579 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2589.g103579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103580 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2589.g103580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103581 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2589.g103581 ⟨a103580, trivial, a103579, trivial⟩

theorem a103582 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103582 ⟨trivial, a103581, trivial⟩

theorem a103583 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103583 ⟨trivial, trivial, trivial, trivial⟩

theorem a103584 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2589.g103584 ⟨a103583, trivial⟩

theorem a103585 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2589.g103585 ⟨a103584, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103586 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2589.g103586 ⟨a103585, a103582, a103578, trivial, trivial⟩

theorem a103587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2589.g103587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103588 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103588 ⟨trivial, a103587, trivial⟩

theorem a103589 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2589.g103589 ⟨trivial, a103588, trivial, trivial, trivial⟩

theorem a103590 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2589.g103590 ⟨trivial, trivial, a103589, trivial⟩

theorem a103591 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2589.g103591 ⟨trivial, trivial, a103590, trivial, trivial⟩

theorem a103592 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103592 ⟨trivial, trivial, trivial, trivial⟩

theorem a103593 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103593 ⟨trivial, a103592, trivial⟩

theorem a103594 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2589.g103594 ⟨trivial, a103593, trivial, trivial, trivial⟩

theorem a103595 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2589.g103595 ⟨trivial, trivial, trivial, trivial⟩

theorem a103596 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2589.g103596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103597 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2589.g103597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103598 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2589.g103598 ⟨a103597, trivial, a103596, trivial⟩

theorem a103599 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2589.g103599 ⟨trivial, a103598, trivial⟩

theorem a103600 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2590.g103600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103601 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2590.g103601 ⟨a103600, a103599, a103595, trivial, trivial⟩

theorem a103602 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103602 ⟨trivial, a103601, trivial⟩

theorem a103603 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2590.g103603 ⟨trivial, a103602, a103594, trivial⟩

theorem a103604 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2590.g103604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103605 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2590.g103605 ⟨trivial, trivial, a103604, trivial⟩

theorem a103606 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2590.g103606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103607 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2590.g103607 ⟨a103606, a103605, trivial, trivial⟩

theorem a103608 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103608 ⟨trivial, a103607, trivial⟩

theorem a103609 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2590.g103609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103610 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2590.g103610 ⟨trivial, trivial, trivial⟩

theorem a103611 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2590.g103611 ⟨trivial, a103610, trivial, trivial, trivial, trivial, trivial, a103609, trivial⟩

theorem a103612 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2590.g103612 ⟨a103611, a103608, a103603, a103591, trivial, trivial, a103586, trivial⟩

theorem a103613 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2590.g103613 ⟨a103612, a103576, a103518, trivial⟩

theorem a103614 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103614 ⟨trivial, trivial, trivial, trivial⟩

theorem a103615 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103615 ⟨trivial, trivial, trivial, trivial⟩

theorem a103616 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103616 ⟨trivial, a103615, trivial⟩

theorem a103617 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2590.g103617 ⟨trivial, a103616, trivial, trivial⟩

theorem a103618 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2590.g103618 ⟨trivial, a103617, a103614, trivial⟩

theorem a103619 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103619 ⟨trivial, a103618, trivial⟩

theorem a103620 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2590.g103620 ⟨a103619, a103613, trivial⟩

theorem a103621 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2590.g103621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2590.g103622 ⟨trivial, a103621, trivial, trivial⟩

theorem a103623 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2590.g103623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103624 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2590.g103624 ⟨a103623, a103622, trivial, trivial⟩

theorem a103625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103625 ⟨trivial, trivial, trivial, trivial⟩

theorem a103626 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103626 ⟨trivial, trivial, trivial, trivial⟩

theorem a103627 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103627 ⟨trivial, trivial, trivial, trivial⟩

theorem a103628 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103628 ⟨trivial, a103627, trivial⟩

theorem a103629 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2590.g103629 ⟨trivial, a103628, trivial, a103626, trivial⟩

theorem a103630 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103630 ⟨trivial, trivial, trivial, trivial⟩

theorem a103631 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103631 ⟨trivial, a103630, trivial⟩

theorem a103632 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2590.g103632 ⟨trivial, a103631, a103629, a103625, trivial⟩

theorem a103633 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2590.g103633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103634 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2590.g103634 ⟨a103633, a103632, a103624, trivial⟩

theorem a103635 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103635 ⟨trivial, trivial, trivial, trivial⟩

theorem a103636 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2590.g103636 ⟨trivial, trivial, a103635, trivial⟩

theorem a103637 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2590.g103637 ⟨trivial, trivial, trivial, trivial⟩

theorem a103638 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2590.g103638 ⟨trivial, a103637, trivial⟩

theorem a103639 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2590.g103639 ⟨trivial, a103638, a103636, trivial, trivial⟩

theorem a103640 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103640 ⟨trivial, trivial, trivial, trivial⟩

theorem a103641 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2591.g103641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2591.g103642 ⟨trivial, trivial, a103641, trivial, trivial⟩

theorem a103643 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2591.g103643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103644 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2591.g103644 ⟨a103643, a103642, trivial, trivial⟩

theorem a103645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103645 ⟨trivial, trivial, trivial, trivial⟩

theorem a103646 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103646 ⟨trivial, trivial, trivial, trivial⟩

theorem a103647 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2591.g103647 ⟨trivial, trivial, a103646, trivial⟩

theorem a103648 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103648 ⟨trivial, trivial, trivial, trivial⟩

theorem a103649 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103649 ⟨trivial, a103648, trivial⟩

theorem a103650 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2591.g103650 ⟨trivial, a103649, a103647, a103645, trivial⟩

theorem a103651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2591.g103651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2591.g103652 ⟨trivial, trivial, a103651, trivial⟩

theorem a103653 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2591.g103653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103654 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2591.g103654 ⟨a103653, a103652, trivial, trivial⟩

theorem a103655 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103655 ⟨trivial, a103654, trivial⟩

theorem a103656 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2591.g103656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103657 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2591.g103657 ⟨a103656, a103655, a103650, a103644, trivial⟩

theorem a103658 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103658 ⟨trivial, a103657, trivial⟩

theorem a103659 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103659 ⟨trivial, trivial, trivial, trivial⟩

theorem a103660 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2591.g103660 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103661 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2591.g103661 ⟨a103660, trivial⟩

theorem a103662 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2591.g103662 ⟨a103661, trivial, trivial, trivial, trivial, trivial, trivial, a103659, trivial⟩

theorem a103663 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2591.g103663 ⟨a103662, a103658, a103640, a103639, trivial, trivial, trivial, a103634, trivial⟩

theorem a103664 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2591.g103664 ⟨a103663, a103620, a103477, a103458, a103453, trivial⟩

theorem a103665 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2591.g103665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103666 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103666 ⟨trivial, trivial, trivial, trivial⟩

theorem a103667 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2591.g103667 ⟨trivial, trivial, a103666, trivial⟩

theorem a103668 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2591.g103668 ⟨trivial, trivial, trivial, trivial⟩

theorem a103669 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103669 ⟨trivial, a103668, trivial⟩

theorem a103670 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2591.g103670 ⟨trivial, a103669, a103667, trivial, trivial⟩

theorem a103671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2591.g103671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2591.g103672 ⟨a103671, trivial, trivial⟩

theorem a103673 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103673 ⟨trivial, a103672, trivial⟩

theorem a103674 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2591.g103674 ⟨trivial, trivial, trivial⟩

theorem a103675 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103675 ⟨trivial, a103674, trivial⟩

theorem a103676 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2591.g103676 ⟨trivial, a103675, trivial, trivial⟩

theorem a103677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2591.g103677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103678 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2591.g103678 ⟨a103677, trivial, trivial⟩

theorem a103679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2591.g103679 ⟨trivial, a103678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
