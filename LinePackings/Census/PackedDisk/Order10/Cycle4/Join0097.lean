module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0388
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0389
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0390
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0391
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0096

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15520 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0388.g15520 ⟨trivial, trivial, a15519, trivial⟩

theorem a15521 : GoodAt (mkPar 10 4) tab10 [1, 5, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15521 ⟨trivial, a15520, trivial⟩

theorem a15522 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0388.g15522 ⟨trivial, a15521, trivial, trivial⟩

theorem a15523 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0388.g15523 ⟨trivial, trivial, trivial, trivial⟩

theorem a15524 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0388.g15524 ⟨trivial, trivial, trivial, a15523, trivial⟩

theorem a15525 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15525 ⟨trivial, a15524, trivial⟩

theorem a15526 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0388.g15526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15527 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block0388.g15527 ⟨a15526, a15525, a15522, trivial, trivial, trivial, trivial, a15518, trivial⟩

theorem a15528 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block0388.g15528 ⟨a15527, a15516, a15507, a15499, trivial, trivial, a15497, trivial⟩

theorem a15529 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0388.g15529 ⟨a15528, a15489, trivial, trivial⟩

theorem a15530 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0388.g15530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15531 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0388.g15531 ⟨a15530, trivial, trivial, trivial⟩

theorem a15532 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15532 ⟨trivial, a15531, trivial⟩

theorem a15533 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0388.g15533 ⟨a15532, a15529, trivial⟩

theorem a15534 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0388.g15534 ⟨trivial, trivial, trivial⟩

theorem a15535 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15535 ⟨trivial, a15534, trivial⟩

theorem a15536 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15536 ⟨trivial, a15535, trivial⟩

theorem a15537 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0388.g15537 ⟨trivial, a15536, trivial, trivial, trivial⟩

theorem a15538 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0388.g15538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15539 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0388.g15539 ⟨a15538, trivial, trivial, trivial⟩

theorem a15540 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0388.g15540 ⟨trivial, trivial, a15539, trivial⟩

theorem a15541 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0388.g15541 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15542 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0388.g15542 ⟨a15541, a15540, trivial⟩

theorem a15543 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0388.g15543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15544 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0388.g15544 ⟨a15543, a15542, trivial⟩

theorem a15545 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15545 ⟨trivial, a15544, trivial⟩

theorem a15546 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0388.g15546 ⟨trivial, trivial, trivial⟩

theorem a15547 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0388.g15547 ⟨trivial, trivial, a15546, trivial⟩

theorem a15548 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0388.g15548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15549 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0388.g15549 ⟨trivial, trivial, trivial⟩

theorem a15550 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0388.g15550 ⟨trivial, trivial, a15549, trivial⟩

theorem a15551 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0388.g15551 ⟨trivial, a15550, trivial⟩

theorem a15552 : GoodAt (mkPar 10 4) tab10 [8, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block0388.g15552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15553 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 110 Block0388.g15553 ⟨a15552, a15551, trivial, trivial, a15548, trivial, trivial, trivial, a15547, trivial⟩

theorem a15554 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0388.g15554 ⟨a15553, a15545, a15537, trivial, trivial⟩

theorem a15555 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0388.g15555 ⟨trivial, trivial, trivial⟩

theorem a15556 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0388.g15556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15557 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0388.g15557 ⟨a15556, a15555, trivial, trivial⟩

theorem a15558 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0388.g15558 ⟨trivial, trivial, a15557, trivial⟩

theorem a15559 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0388.g15559 ⟨trivial, trivial, trivial, trivial⟩

theorem a15560 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0389.g15560 ⟨trivial, trivial, a15559, trivial⟩

theorem a15561 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0389.g15561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15562 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0389.g15562 ⟨a15561, a15560, trivial⟩

theorem a15563 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0389.g15563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15564 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0389.g15564 ⟨a15563, trivial, a15562, trivial⟩

theorem a15565 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15565 ⟨trivial, a15564, trivial⟩

theorem a15566 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0389.g15566 ⟨trivial, trivial, trivial, trivial⟩

theorem a15567 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0389.g15567 ⟨trivial, trivial, trivial, a15566, trivial⟩

theorem a15568 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15568 ⟨trivial, a15567, trivial⟩

theorem a15569 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0389.g15569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15570 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 63 Block0389.g15570 ⟨a15569, a15568, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15571 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0389.g15571 ⟨a15570, a15565, trivial, trivial, trivial⟩

theorem a15572 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15572 ⟨trivial, a15571, trivial⟩

theorem a15573 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0389.g15573 ⟨trivial, trivial, trivial⟩

theorem a15574 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0389.g15574 ⟨trivial, trivial, a15573, trivial⟩

theorem a15575 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15575 ⟨trivial, a15574, trivial⟩

theorem a15576 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0389.g15576 ⟨trivial, a15575, trivial, trivial, trivial, trivial⟩

theorem a15577 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0389.g15577 ⟨trivial, trivial, trivial⟩

theorem a15578 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0389.g15578 ⟨trivial, trivial, trivial, a15577, trivial⟩

theorem a15579 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15579 ⟨trivial, a15578, trivial⟩

theorem a15580 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0389.g15580 ⟨trivial, a15579, trivial, trivial, trivial, trivial⟩

theorem a15581 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15581 ⟨trivial, a15580, trivial⟩

theorem a15582 : GoodAt (mkPar 10 4) tab10 [7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0389.g15582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15583 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0389.g15583 ⟨a15582, a15581, trivial, trivial, trivial, trivial, trivial, a15576, trivial⟩

theorem a15584 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block0389.g15584 ⟨a15583, a15572, a15558, trivial, trivial, trivial, a15554, trivial⟩

theorem a15585 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block0389.g15585 ⟨a15584, a15533, a15463, a15459, trivial⟩

theorem a15586 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0389.g15586 ⟨trivial, trivial, trivial, trivial⟩

theorem a15587 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15587 ⟨trivial, a15586, trivial⟩

theorem a15588 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15588 ⟨trivial, a15587, trivial⟩

theorem a15589 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0389.g15589 ⟨a15588, trivial⟩

theorem a15590 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0389.g15590 ⟨trivial, trivial, trivial, trivial⟩

theorem a15591 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0389.g15591 ⟨a15590, trivial⟩

theorem a15592 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0389.g15592 ⟨trivial, a15591, trivial⟩

theorem a15593 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0389.g15593 ⟨trivial, a15592, trivial, trivial⟩

theorem a15594 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0389.g15594 ⟨a15593, a15589, trivial⟩

theorem a15595 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0389.g15595 ⟨trivial, trivial, trivial⟩

theorem a15596 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0389.g15596 ⟨trivial, trivial, trivial, trivial⟩

theorem a15597 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0389.g15597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15598 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0389.g15598 ⟨a15597, trivial, trivial, trivial, a15596, trivial⟩

theorem a15599 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0389.g15599 ⟨a15598, a15595, trivial⟩

theorem a15600 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15600 ⟨trivial, trivial, trivial, trivial⟩

theorem a15601 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0390.g15601 ⟨a15600, trivial, a15599, trivial⟩

theorem a15602 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15602 ⟨trivial, trivial, trivial, trivial⟩

theorem a15603 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0390.g15603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15604 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0390.g15604 ⟨a15603, trivial, trivial, trivial, trivial⟩

theorem a15605 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0390.g15605 ⟨a15604, trivial, a15602, trivial⟩

theorem a15606 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15607 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0390.g15607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0390.g15608 ⟨a15607, trivial, a15606, trivial⟩

theorem a15609 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15609 ⟨trivial, trivial, trivial, trivial⟩

theorem a15610 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15611 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0390.g15611 ⟨trivial, trivial, trivial, trivial, trivial, a15610, trivial⟩

theorem a15612 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0390.g15612 ⟨a15611, a15609, trivial, trivial, a15608, trivial⟩

theorem a15613 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0390.g15613 ⟨a15612, a15605, trivial⟩

theorem a15614 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0390.g15614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15615 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0390.g15615 ⟨a15614, trivial, trivial, trivial⟩

theorem a15616 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0390.g15616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15617 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0390.g15617 ⟨a15616, trivial, trivial, trivial⟩

theorem a15618 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15618 ⟨trivial, a15617, trivial⟩

theorem a15619 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15620 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15621 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15621 ⟨trivial, a15620, trivial⟩

theorem a15622 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0390.g15622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15623 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0390.g15623 ⟨a15622, a15621, trivial, trivial, trivial, trivial, a15619, trivial⟩

theorem a15624 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0390.g15624 ⟨a15623, a15618, a15615, trivial⟩

theorem a15625 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15625 ⟨trivial, trivial, trivial, trivial⟩

theorem a15626 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15626 ⟨trivial, trivial, trivial, trivial⟩

theorem a15627 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15627 ⟨trivial, a15626, trivial⟩

theorem a15628 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0390.g15628 ⟨trivial, a15627, a15625, trivial⟩

theorem a15629 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15630 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0390.g15630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15631 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0390.g15631 ⟨a15630, a15629, trivial⟩

theorem a15632 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15632 ⟨trivial, a15631, trivial⟩

theorem a15633 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15634 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0390.g15634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15635 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15635 ⟨trivial, a15634, trivial⟩

theorem a15636 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0390.g15636 ⟨trivial, a15635, trivial, a15633, trivial⟩

theorem a15637 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15637 ⟨trivial, trivial, trivial, trivial⟩

theorem a15638 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0390.g15638 ⟨trivial, trivial, trivial, trivial⟩

theorem a15639 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0390.g15639 ⟨trivial, a15638, trivial⟩

theorem a15640 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0391.g15640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15641 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block0391.g15641 ⟨a15640, a15639, a15637, trivial, trivial, trivial, a15636, trivial⟩

theorem a15642 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0391.g15642 ⟨a15641, a15632, a15628, trivial, trivial, a15624, trivial⟩

theorem a15643 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15643 ⟨a15642, a15613, trivial⟩

theorem a15644 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0391.g15644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15645 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0391.g15645 ⟨a15644, trivial, trivial⟩

theorem a15646 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15646 ⟨trivial, a15645, trivial⟩

theorem a15647 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15647 ⟨a15646, a15643, trivial⟩

theorem a15648 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0391.g15648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15649 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0391.g15649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15650 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0391.g15650 ⟨a15649, trivial, a15648, trivial⟩

theorem a15651 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0391.g15651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15652 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15652 ⟨a15651, a15650, trivial⟩

theorem a15653 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15653 ⟨trivial, trivial, trivial, trivial⟩

theorem a15654 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0391.g15654 ⟨trivial, trivial, a15653, trivial⟩

theorem a15655 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0391.g15655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15656 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15656 ⟨trivial, a15655, trivial⟩

theorem a15657 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15657 ⟨trivial, a15656, trivial⟩

theorem a15658 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0391.g15658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15659 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0391.g15659 ⟨a15658, a15657, trivial, trivial, trivial, trivial, a15654, trivial⟩

theorem a15660 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15660 ⟨a15659, a15652, trivial⟩

theorem a15661 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15661 ⟨trivial, trivial, trivial, trivial⟩

theorem a15662 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0391.g15662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15663 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0391.g15663 ⟨a15662, trivial, trivial, trivial⟩

theorem a15664 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0391.g15664 ⟨trivial, trivial, a15663, trivial⟩

theorem a15665 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15665 ⟨trivial, trivial, trivial, trivial⟩

theorem a15666 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15666 ⟨trivial, trivial, trivial, trivial⟩

theorem a15667 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0391.g15667 ⟨trivial, trivial, trivial, trivial, trivial, a15666, trivial⟩

theorem a15668 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15668 ⟨a15667, a15665, trivial⟩

theorem a15669 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15669 ⟨trivial, trivial, trivial, trivial⟩

theorem a15670 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0391.g15670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15671 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0391.g15671 ⟨a15670, a15669, trivial⟩

theorem a15672 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15672 ⟨trivial, a15671, trivial⟩

theorem a15673 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15673 ⟨trivial, trivial, trivial, trivial⟩

theorem a15674 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0391.g15674 ⟨trivial, trivial, trivial, trivial⟩

theorem a15675 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15675 ⟨trivial, a15674, trivial⟩

theorem a15676 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0391.g15676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15677 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0391.g15677 ⟨a15676, a15675, trivial, trivial, trivial, trivial, a15673, trivial⟩

theorem a15678 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0391.g15678 ⟨a15677, a15672, a15668, trivial⟩

theorem a15679 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0391.g15679 ⟨trivial, a15678, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
