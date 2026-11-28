module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1660
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1661
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1662
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1663
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0414

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66400 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66401 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66401 ⟨trivial, a66400, trivial⟩

theorem a66402 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1660.g66402 ⟨trivial, a66401, trivial, trivial, trivial, trivial, trivial⟩

theorem a66403 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1660.g66403 ⟨a66402, a66399, a66392, trivial⟩

theorem a66404 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1660.g66404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66405 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1660.g66405 ⟨a66404, trivial, trivial, trivial⟩

theorem a66406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66406 ⟨trivial, a66405, trivial⟩

theorem a66407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66407 ⟨trivial, a66406, trivial⟩

theorem a66408 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1660.g66408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66409 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1660.g66409 ⟨a66408, a66407, trivial, trivial⟩

theorem a66410 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1660.g66410 ⟨trivial, trivial, trivial, trivial⟩

theorem a66411 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66411 ⟨trivial, a66410, trivial⟩

theorem a66412 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66412 ⟨trivial, a66411, trivial⟩

theorem a66413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1660.g66413 ⟨trivial, a66412, trivial, trivial⟩

theorem a66414 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66414 ⟨trivial, a66413, trivial⟩

theorem a66415 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1660.g66415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1660.g66416 ⟨a66415, a66414, a66409, trivial⟩

theorem a66417 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66417 ⟨trivial, a66416, trivial⟩

theorem a66418 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66419 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66420 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66421 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66421 ⟨trivial, a66420, trivial⟩

theorem a66422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1660.g66422 ⟨trivial, a66421, trivial, a66419, trivial⟩

theorem a66423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66423 ⟨trivial, a66422, trivial⟩

theorem a66424 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1660.g66424 ⟨trivial, a66423, trivial, trivial, trivial, a66418, trivial⟩

theorem a66425 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1660.g66425 ⟨a66424, a66417, a66403, trivial⟩

theorem a66426 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1660.g66426 ⟨a66425, trivial⟩

theorem a66427 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1660.g66427 ⟨trivial, trivial, trivial, trivial⟩

theorem a66428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1660.g66428 ⟨a66427, trivial, trivial⟩

theorem a66429 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66430 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1660.g66430 ⟨trivial, trivial, trivial, trivial⟩

theorem a66431 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1660.g66431 ⟨trivial, trivial, trivial, trivial⟩

theorem a66432 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1660.g66432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66433 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1660.g66433 ⟨a66432, a66431, trivial, trivial, trivial⟩

theorem a66434 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66434 ⟨trivial, a66433, trivial⟩

theorem a66435 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1660.g66435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block1660.g66436 ⟨a66435, a66434, a66430, a66429, trivial, trivial, trivial⟩

theorem a66437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1660.g66437 ⟨a66436, a66428, trivial, trivial⟩

theorem a66438 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1660.g66438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1660.g66439 ⟨trivial, a66438, trivial⟩

theorem a66440 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66440 ⟨trivial, a66439, trivial⟩

theorem a66441 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1661.g66441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66442 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1661.g66442 ⟨trivial, trivial, trivial, trivial, a66441, trivial⟩

theorem a66443 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1661.g66443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66444 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66444 ⟨trivial, a66443, trivial⟩

theorem a66445 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1661.g66445 ⟨trivial, a66444, trivial, trivial, trivial, trivial, trivial, a66442, trivial⟩

theorem a66446 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1661.g66446 ⟨a66445, a66440, trivial, trivial, trivial⟩

theorem a66447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66447 ⟨trivial, a66446, trivial⟩

theorem a66448 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1661.g66448 ⟨trivial, trivial, trivial, trivial⟩

theorem a66449 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1661.g66449 ⟨a66448, a66447, trivial⟩

theorem a66450 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1661.g66450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1661.g66451 ⟨a66450, trivial, trivial, trivial, trivial, trivial⟩

theorem a66452 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1661.g66452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66453 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66453 ⟨trivial, a66452, trivial⟩

theorem a66454 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66454 ⟨trivial, a66453, trivial⟩

theorem a66455 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1661.g66455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66456 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66456 ⟨trivial, a66455, trivial⟩

theorem a66457 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1661.g66457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66458 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1661.g66458 ⟨a66457, a66456, a66454, trivial, trivial, trivial, trivial, a66451, trivial⟩

theorem a66459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1661.g66459 ⟨a66458, a66449, trivial, trivial⟩

theorem a66460 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1661.g66460 ⟨trivial, trivial, trivial, trivial⟩

theorem a66461 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66461 ⟨trivial, a66460, trivial⟩

theorem a66462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1661.g66462 ⟨a66461, a66459, trivial⟩

theorem a66463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1661.g66463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66464 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1661.g66464 ⟨trivial, trivial, a66463, trivial⟩

theorem a66465 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1661.g66465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1661.g66466 ⟨a66465, a66464, trivial, trivial⟩

theorem a66467 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1661.g66467 ⟨trivial, trivial, trivial, trivial⟩

theorem a66468 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1661.g66468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1661.g66469 ⟨a66468, trivial, trivial, trivial, trivial⟩

theorem a66470 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66470 ⟨trivial, a66469, trivial⟩

theorem a66471 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1661.g66471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66472 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1661.g66472 ⟨a66471, a66470, a66467, trivial, trivial⟩

theorem a66473 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66473 ⟨trivial, a66472, trivial⟩

theorem a66474 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1661.g66474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66475 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1661.g66475 ⟨a66474, a66473, trivial, trivial, trivial, a66466, trivial⟩

theorem a66476 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1661.g66476 ⟨a66475, a66462, a66437, trivial⟩

theorem a66477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1661.g66477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1661.g66478 ⟨a66477, trivial, trivial⟩

theorem a66479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1661.g66479 ⟨trivial, a66478, trivial⟩

theorem a66480 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1662.g66480 ⟨trivial, trivial, a66479, trivial⟩

theorem a66481 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1662.g66481 ⟨trivial, trivial, trivial⟩

theorem a66482 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66482 ⟨trivial, a66481, trivial⟩

theorem a66483 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1662.g66483 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66484 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1662.g66484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66483, trivial⟩

theorem a66485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1662.g66485 ⟨a66484, a66482, trivial, trivial, trivial⟩

theorem a66486 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1662.g66486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66487 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1662.g66487 ⟨a66486, trivial, trivial, trivial, trivial⟩

theorem a66488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66488 ⟨trivial, a66487, trivial⟩

theorem a66489 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66489 ⟨trivial, a66488, trivial⟩

theorem a66490 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1662.g66490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66491 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1662.g66491 ⟨trivial, trivial, trivial⟩

theorem a66492 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1662.g66492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66493 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66493 ⟨trivial, a66492, trivial⟩

theorem a66494 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1662.g66494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66495 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1662.g66495 ⟨a66494, a66493, a66491, trivial, trivial, trivial, trivial, a66490, trivial⟩

theorem a66496 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1662.g66496 ⟨a66495, a66489, trivial, trivial, trivial⟩

theorem a66497 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66497 ⟨trivial, a66496, trivial⟩

theorem a66498 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1662.g66498 ⟨trivial, trivial, trivial, trivial⟩

theorem a66499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1662.g66499 ⟨a66498, a66497, a66485, trivial⟩

theorem a66500 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1662.g66500 ⟨trivial, trivial, trivial, trivial⟩

theorem a66501 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1662.g66501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66502 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1662.g66502 ⟨a66501, a66500, trivial, trivial, trivial⟩

theorem a66503 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1662.g66503 ⟨trivial, trivial, trivial, trivial⟩

theorem a66504 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1662.g66504 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66505 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1662.g66505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66506 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66506 ⟨trivial, a66505, trivial⟩

theorem a66507 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1662.g66507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66508 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1662.g66508 ⟨a66507, a66506, trivial, trivial, trivial, trivial⟩

theorem a66509 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66509 ⟨trivial, a66508, trivial⟩

theorem a66510 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1662.g66510 ⟨trivial, a66509, a66504, trivial⟩

theorem a66511 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1662.g66511 ⟨trivial, trivial, trivial, trivial⟩

theorem a66512 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1662.g66512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66513 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1662.g66513 ⟨a66512, a66511, trivial, trivial, trivial⟩

theorem a66514 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66514 ⟨trivial, a66513, trivial⟩

theorem a66515 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1662.g66515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66516 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1662.g66516 ⟨a66515, a66514, a66510, a66503, trivial, trivial, trivial, a66502, trivial⟩

theorem a66517 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1662.g66517 ⟨a66516, a66499, trivial, trivial⟩

theorem a66518 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1662.g66518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66519 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1662.g66519 ⟨trivial, a66518, trivial⟩

theorem a66520 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66520 ⟨trivial, a66519, trivial⟩

theorem a66521 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1663.g66521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66522 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1663.g66522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a66521, trivial⟩

theorem a66523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1663.g66523 ⟨a66522, a66520, trivial, trivial, trivial⟩

theorem a66524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66524 ⟨trivial, a66523, trivial⟩

theorem a66525 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66525 ⟨trivial, a66524, trivial⟩

theorem a66526 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1663.g66526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66527 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1663.g66527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66528 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66528 ⟨trivial, a66527, trivial⟩

theorem a66529 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66529 ⟨trivial, a66528, trivial⟩

theorem a66530 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1663.g66530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66531 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1663.g66531 ⟨a66530, trivial⟩

theorem a66532 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block1663.g66532 ⟨trivial, a66531, a66529, trivial, trivial, trivial, trivial, a66526, trivial⟩

theorem a66533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1663.g66533 ⟨a66532, a66525, trivial, trivial⟩

theorem a66534 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66534 ⟨trivial, a66533, trivial⟩

theorem a66535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1663.g66535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66536 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1663.g66536 ⟨trivial, trivial, a66535, trivial⟩

theorem a66537 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1663.g66537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66538 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1663.g66538 ⟨a66537, trivial, trivial, trivial, trivial⟩

theorem a66539 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66539 ⟨trivial, a66538, trivial⟩

theorem a66540 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1663.g66540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1663.g66541 ⟨a66540, a66539, a66536, trivial, trivial⟩

theorem a66542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1663.g66542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66543 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66543 ⟨trivial, a66542, trivial⟩

theorem a66544 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1663.g66544 ⟨trivial, a66543, trivial, trivial, trivial⟩

theorem a66545 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66545 ⟨trivial, a66544, trivial⟩

theorem a66546 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1663.g66546 ⟨trivial, a66545, trivial, trivial⟩

theorem a66547 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1663.g66547 ⟨trivial, trivial, trivial, trivial⟩

theorem a66548 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1663.g66548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66549 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1663.g66549 ⟨a66548, trivial, trivial, trivial, trivial⟩

theorem a66550 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66550 ⟨trivial, a66549, trivial⟩

theorem a66551 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1663.g66551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66552 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1663.g66552 ⟨a66551, a66550, a66547, trivial, trivial⟩

theorem a66553 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66553 ⟨trivial, a66552, trivial⟩

theorem a66554 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1663.g66554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66555 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1663.g66555 ⟨a66554, a66553, a66546, trivial, trivial, a66541, trivial⟩

theorem a66556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1663.g66556 ⟨a66555, a66534, a66517, trivial⟩

theorem a66557 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1663.g66557 ⟨trivial, trivial, trivial, trivial⟩

theorem a66558 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1663.g66558 ⟨trivial, trivial, a66557, trivial⟩

theorem a66559 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1663.g66559 ⟨trivial, a66558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
