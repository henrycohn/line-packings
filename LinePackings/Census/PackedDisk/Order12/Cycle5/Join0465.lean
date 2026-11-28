module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1860
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1861
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1862
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1863
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0463
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0464

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74400 ⟨trivial, a74399, trivial⟩

theorem a74401 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74401 ⟨trivial, a74400, trivial⟩

theorem a74402 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74402 ⟨trivial, a74401, trivial⟩

theorem a74403 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1860.g74403 ⟨a74402, trivial⟩

theorem a74404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1860.g74404 ⟨trivial, a74403, trivial, trivial, trivial⟩

theorem a74405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1860.g74405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74406 ⟨a74405, a74404, trivial⟩

theorem a74407 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74407 ⟨trivial, trivial, trivial, trivial⟩

theorem a74408 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1860.g74408 ⟨a74407, trivial⟩

theorem a74409 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1860.g74409 ⟨a74408, trivial, trivial, trivial, trivial, trivial⟩

theorem a74410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1860.g74410 ⟨a74409, trivial, trivial, trivial⟩

theorem a74411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74411 ⟨a74410, a74406, trivial⟩

theorem a74412 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74412 ⟨trivial, trivial, trivial, trivial⟩

theorem a74413 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74413 ⟨a74412, a74411, trivial⟩

theorem a74414 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1860.g74414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74415 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74415 ⟨a74414, a74413, trivial⟩

theorem a74416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74416 ⟨trivial, trivial, trivial, trivial⟩

theorem a74417 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74417 ⟨trivial, a74416, trivial⟩

theorem a74418 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1860.g74418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74419 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1860.g74419 ⟨a74418, trivial, trivial, trivial, trivial⟩

theorem a74420 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1860.g74420 ⟨a74419, a74417, trivial, trivial⟩

theorem a74421 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74421 ⟨trivial, a74420, trivial⟩

theorem a74422 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1860.g74422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74423 ⟨a74422, a74421, trivial⟩

theorem a74424 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74424 ⟨trivial, a74423, trivial⟩

theorem a74425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74425 ⟨trivial, trivial, trivial, trivial⟩

theorem a74426 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74426 ⟨trivial, trivial, trivial, trivial⟩

theorem a74427 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74427 ⟨trivial, a74426, trivial⟩

theorem a74428 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1860.g74428 ⟨trivial, a74427, trivial, trivial, trivial, a74425, trivial⟩

theorem a74429 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1860.g74429 ⟨a74428, a74424, a74415, trivial⟩

theorem a74430 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1860.g74430 ⟨trivial, trivial, trivial⟩

theorem a74431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1860.g74431 ⟨trivial, trivial, trivial, trivial⟩

theorem a74432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74432 ⟨trivial, a74431, trivial⟩

theorem a74433 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1860.g74433 ⟨trivial, a74432, trivial, trivial⟩

theorem a74434 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1860.g74434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74435 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1860.g74435 ⟨a74434, a74433, trivial⟩

theorem a74436 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1860.g74436 ⟨a74435, trivial⟩

theorem a74437 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1860.g74437 ⟨trivial, a74436, trivial, a74430, trivial⟩

theorem a74438 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1860.g74438 ⟨trivial, trivial, trivial⟩

theorem a74439 : GoodAt (mkPar 12 5) tab12 [3, 3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1860.g74439 ⟨trivial, a74438, trivial⟩

theorem a74440 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block1861.g74440 ⟨trivial, a74439, trivial, a74437, trivial, trivial⟩

theorem a74441 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1861.g74441 ⟨trivial, trivial, trivial, trivial⟩

theorem a74442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1861.g74442 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1861.g74443 ⟨a74442, trivial, trivial⟩

theorem a74444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1861.g74444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74445 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1861.g74445 ⟨a74444, a74443, trivial⟩

theorem a74446 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1861.g74446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74447 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1861.g74447 ⟨a74446, trivial, trivial⟩

theorem a74448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74448 ⟨trivial, a74447, trivial⟩

theorem a74449 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74449 ⟨trivial, a74448, trivial⟩

theorem a74450 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1861.g74450 ⟨trivial, trivial, trivial, trivial⟩

theorem a74451 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74451 ⟨trivial, a74450, trivial⟩

theorem a74452 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1861.g74452 ⟨trivial, a74451, trivial, trivial, trivial, trivial, trivial⟩

theorem a74453 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1861.g74453 ⟨a74452, a74449, a74445, trivial⟩

theorem a74454 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74454 ⟨trivial, a74453, trivial⟩

theorem a74455 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1861.g74455 ⟨trivial, a74454, trivial, a74441, trivial⟩

theorem a74456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1861.g74456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1861.g74457 ⟨trivial, trivial, a74456, trivial⟩

theorem a74458 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1861.g74458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1861.g74459 ⟨a74458, trivial, trivial, trivial, trivial⟩

theorem a74460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1861.g74460 ⟨a74459, a74457, trivial⟩

theorem a74461 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1861.g74461 ⟨trivial, trivial, trivial, trivial⟩

theorem a74462 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74462 ⟨trivial, a74461, trivial⟩

theorem a74463 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1861.g74463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1861.g74464 ⟨a74463, a74462, trivial, trivial, trivial⟩

theorem a74465 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1861.g74465 ⟨a74464, a74460, trivial⟩

theorem a74466 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1861.g74466 ⟨trivial, trivial, trivial, trivial⟩

theorem a74467 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74467 ⟨trivial, a74466, trivial⟩

theorem a74468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1861.g74468 ⟨trivial, a74467, trivial, trivial, trivial, trivial⟩

theorem a74469 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1861.g74469 ⟨a74468, a74465, trivial⟩

theorem a74470 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1861.g74470 ⟨trivial, trivial, trivial⟩

theorem a74471 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1861.g74471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74472 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74472 ⟨trivial, a74471, trivial⟩

theorem a74473 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1861.g74473 ⟨trivial, a74472, trivial⟩

theorem a74474 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1861.g74474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74475 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1861.g74475 ⟨a74474, a74473, trivial, trivial, trivial, trivial⟩

theorem a74476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1861.g74476 ⟨a74475, a74470, trivial, trivial⟩

theorem a74477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1861.g74477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1861.g74478 ⟨a74477, a74476, trivial⟩

theorem a74479 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1861.g74479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1862.g74480 ⟨a74479, a74478, trivial⟩

theorem a74481 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74481 ⟨trivial, a74480, trivial⟩

theorem a74482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74482 ⟨trivial, trivial, trivial, trivial⟩

theorem a74483 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74483 ⟨trivial, a74482, trivial⟩

theorem a74484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1862.g74484 ⟨trivial, trivial, a74483, trivial⟩

theorem a74485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74485 ⟨trivial, trivial, trivial, trivial⟩

theorem a74486 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74486 ⟨trivial, a74485, trivial⟩

theorem a74487 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1862.g74487 ⟨trivial, a74486, trivial, trivial⟩

theorem a74488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74488 ⟨trivial, trivial, trivial, trivial⟩

theorem a74489 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74489 ⟨trivial, a74488, trivial⟩

theorem a74490 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1862.g74490 ⟨trivial, a74489, a74487, trivial⟩

theorem a74491 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74491 ⟨trivial, a74490, trivial⟩

theorem a74492 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1862.g74492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74493 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1862.g74493 ⟨a74492, a74491, trivial, trivial, trivial, a74484, trivial⟩

theorem a74494 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1862.g74494 ⟨a74493, a74481, a74469, trivial⟩

theorem a74495 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74495 ⟨trivial, a74494, trivial⟩

theorem a74496 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1862.g74496 ⟨trivial, trivial, trivial⟩

theorem a74497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74497 ⟨trivial, a74496, trivial⟩

theorem a74498 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1862.g74498 ⟨trivial, trivial, a74497, trivial⟩

theorem a74499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74499 ⟨trivial, trivial, trivial, trivial⟩

theorem a74500 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74500 ⟨trivial, a74499, trivial⟩

theorem a74501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1862.g74501 ⟨trivial, trivial, a74500, trivial⟩

theorem a74502 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74502 ⟨trivial, a74501, trivial⟩

theorem a74503 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1862.g74503 ⟨trivial, a74502, trivial, a74498, trivial⟩

theorem a74504 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74504 ⟨trivial, trivial, trivial, trivial⟩

theorem a74505 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1862.g74505 ⟨a74504, trivial⟩

theorem a74506 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74506 ⟨trivial, trivial, trivial, trivial⟩

theorem a74507 : GoodAt (mkPar 12 5) tab12 [3, 4, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1862.g74507 ⟨a74506, trivial⟩

theorem a74508 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block1862.g74508 ⟨trivial, a74507, trivial, a74505, trivial, trivial⟩

theorem a74509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74509 ⟨trivial, trivial, trivial, trivial⟩

theorem a74510 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74510 ⟨trivial, trivial, trivial, trivial⟩

theorem a74511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1862.g74511 ⟨trivial, trivial, a74510, trivial⟩

theorem a74512 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74512 ⟨trivial, a74511, trivial⟩

theorem a74513 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1862.g74513 ⟨trivial, a74512, trivial, a74509, trivial⟩

theorem a74514 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1862.g74514 ⟨a74513, trivial⟩

theorem a74515 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1862.g74515 ⟨trivial, a74514, trivial, trivial, trivial⟩

theorem a74516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1862.g74516 ⟨trivial, trivial, trivial⟩

theorem a74517 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1862.g74517 ⟨trivial, trivial, a74516, trivial⟩

theorem a74518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1862.g74518 ⟨trivial, trivial, trivial, trivial⟩

theorem a74519 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1862.g74519 ⟨trivial, a74518, trivial⟩

theorem a74520 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1863.g74520 ⟨trivial, trivial, a74519, trivial⟩

theorem a74521 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74521 ⟨trivial, a74520, trivial⟩

theorem a74522 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1863.g74522 ⟨trivial, a74521, trivial, a74517, trivial⟩

theorem a74523 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74523 ⟨trivial, a74522, trivial⟩

theorem a74524 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1863.g74524 ⟨trivial, trivial, trivial, trivial⟩

theorem a74525 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1863.g74525 ⟨a74524, trivial⟩

theorem a74526 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1863.g74526 ⟨a74525, trivial, trivial, trivial, trivial⟩

theorem a74527 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1863.g74527 ⟨a74526, trivial⟩

theorem a74528 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block1863.g74528 ⟨a74527, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74529 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block1863.g74529 ⟨a74528, a74523, trivial, a74515, a74508, trivial, trivial, trivial, a74503, trivial⟩

theorem a74530 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1863.g74530 ⟨a74529, a74495, trivial, a74455, a74440, trivial, trivial, a74429, trivial⟩

theorem a74531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1863.g74531 ⟨a74530, a74398, a74294, trivial, trivial, a74264, trivial⟩

theorem a74532 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1863.g74532 ⟨a74531, a74162, trivial⟩

theorem a74533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1863.g74533 ⟨trivial, trivial, trivial, trivial⟩

theorem a74534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1863.g74534 ⟨trivial, trivial, trivial, trivial⟩

theorem a74535 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74535 ⟨trivial, a74534, trivial⟩

theorem a74536 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1863.g74536 ⟨trivial, a74535, a74533, trivial⟩

theorem a74537 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1863.g74537 ⟨a74536, trivial⟩

theorem a74538 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74538 ⟨trivial, a74537, trivial⟩

theorem a74539 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1863.g74539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74540 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1863.g74540 ⟨a74539, a74538, trivial, trivial, trivial⟩

theorem a74541 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1863.g74541 ⟨a74540, trivial, trivial⟩

theorem a74542 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1863.g74542 ⟨a74541, trivial, trivial⟩

theorem a74543 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1863.g74543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74544 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1863.g74544 ⟨a74543, trivial, trivial, trivial, trivial, trivial⟩

theorem a74545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1863.g74545 ⟨a74544, trivial, trivial, trivial, trivial⟩

theorem a74546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1863.g74546 ⟨a74545, a74542, trivial⟩

theorem a74547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1863.g74547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74548 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1863.g74548 ⟨a74547, trivial, trivial⟩

theorem a74549 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1863.g74549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1863.g74550 ⟨a74549, trivial, a74548, trivial⟩

theorem a74551 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1863.g74551 ⟨trivial, trivial, trivial⟩

theorem a74552 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1863.g74552 ⟨a74551, trivial⟩

theorem a74553 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1863.g74553 ⟨trivial, trivial, trivial, trivial⟩

theorem a74554 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1863.g74554 ⟨trivial, trivial, trivial, a74553, trivial⟩

theorem a74555 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1863.g74555 ⟨trivial, trivial, trivial⟩

theorem a74556 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74556 ⟨trivial, a74555, trivial⟩

theorem a74557 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1863.g74557 ⟨trivial, a74556, trivial⟩

theorem a74558 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1863.g74558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74559 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block1863.g74559 ⟨a74558, trivial, a74557, trivial, trivial, trivial, a74554, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
