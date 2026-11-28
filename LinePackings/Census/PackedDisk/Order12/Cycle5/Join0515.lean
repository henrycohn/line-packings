module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2060
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2061
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2062
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2063
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0514

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82400 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2060.g82400 ⟨trivial, trivial, trivial⟩

theorem a82401 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2060.g82401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2060.g82402 ⟨a82401, a82400, trivial, trivial, a82399, trivial⟩

theorem a82403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2060.g82403 ⟨a82402, trivial, trivial⟩

theorem a82404 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2060.g82404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2060.g82405 ⟨a82404, a82403, trivial⟩

theorem a82406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82406 ⟨trivial, a82405, trivial⟩

theorem a82407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2060.g82407 ⟨trivial, trivial, trivial⟩

theorem a82408 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2060.g82408 ⟨trivial, trivial, trivial, trivial⟩

theorem a82409 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82409 ⟨trivial, a82408, trivial⟩

theorem a82410 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2060.g82410 ⟨trivial, a82409, trivial, trivial, trivial, a82407, trivial⟩

theorem a82411 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2060.g82411 ⟨a82410, a82406, trivial, trivial⟩

theorem a82412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2060.g82412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82413 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2060.g82413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82414 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82414 ⟨trivial, a82413, trivial⟩

theorem a82415 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2060.g82415 ⟨trivial, a82414, trivial, trivial, a82412, trivial⟩

theorem a82416 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2060.g82416 ⟨a82415, a82411, trivial⟩

theorem a82417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2060.g82417 ⟨trivial, trivial, trivial, trivial⟩

theorem a82418 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82418 ⟨trivial, a82417, trivial⟩

theorem a82419 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2060.g82419 ⟨a82418, trivial⟩

theorem a82420 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2060.g82420 ⟨a82419, trivial⟩

theorem a82421 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2060.g82421 ⟨trivial, trivial, trivial, trivial⟩

theorem a82422 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82422 ⟨trivial, a82421, trivial⟩

theorem a82423 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2060.g82423 ⟨trivial, trivial, trivial, trivial⟩

theorem a82424 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2060.g82424 ⟨trivial, a82423, trivial⟩

theorem a82425 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2060.g82425 ⟨a82424, trivial⟩

theorem a82426 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2060.g82426 ⟨trivial, a82425, a82422, trivial⟩

theorem a82427 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2060.g82427 ⟨a82426, a82420, a82416, trivial⟩

theorem a82428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2060.g82428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2060.g82429 ⟨a82428, trivial, trivial, trivial⟩

theorem a82430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2060.g82430 ⟨trivial, trivial, a82429, trivial⟩

theorem a82431 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2060.g82431 ⟨trivial, trivial, trivial⟩

theorem a82432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2060.g82432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82433 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2060.g82433 ⟨trivial, trivial, trivial, trivial, trivial, a82432, trivial⟩

theorem a82434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2060.g82434 ⟨a82433, a82431, a82430, trivial⟩

theorem a82435 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2060.g82435 ⟨trivial, trivial, trivial⟩

theorem a82436 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2060.g82436 ⟨trivial, a82435, trivial, trivial⟩

theorem a82437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2060.g82437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82438 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2060.g82438 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82439 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2060.g82439 ⟨trivial, trivial, trivial, trivial, trivial, a82438, trivial⟩

theorem a82440 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2061.g82440 ⟨a82439, trivial, a82437, trivial⟩

theorem a82441 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82441 ⟨trivial, a82440, trivial⟩

theorem a82442 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82442 ⟨trivial, a82441, trivial⟩

theorem a82443 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2061.g82443 ⟨trivial, trivial, trivial, trivial⟩

theorem a82444 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2061.g82444 ⟨trivial, trivial, trivial, a82443, trivial⟩

theorem a82445 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2061.g82445 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82446 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82446 ⟨trivial, a82445, trivial⟩

theorem a82447 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82447 ⟨trivial, a82446, trivial⟩

theorem a82448 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2061.g82448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82449 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2061.g82449 ⟨trivial, trivial, a82448, trivial⟩

theorem a82450 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82450 ⟨trivial, a82449, trivial⟩

theorem a82451 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2061.g82451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82452 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2061.g82452 ⟨a82451, a82450, a82447, trivial, trivial, trivial, trivial, a82444, trivial⟩

theorem a82453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2061.g82453 ⟨a82452, a82442, a82436, trivial, trivial, a82434, trivial⟩

theorem a82454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2061.g82454 ⟨a82453, trivial, trivial⟩

theorem a82455 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2061.g82455 ⟨trivial, trivial, trivial, trivial⟩

theorem a82456 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2061.g82456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2061.g82457 ⟨a82456, trivial, a82455, trivial⟩

theorem a82458 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82458 ⟨trivial, a82457, trivial⟩

theorem a82459 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2061.g82459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82460 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82460 ⟨trivial, a82459, trivial⟩

theorem a82461 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2061.g82461 ⟨trivial, a82460, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2061.g82462 ⟨a82461, a82458, trivial, trivial⟩

theorem a82463 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2061.g82463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82464 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2061.g82464 ⟨a82463, trivial, trivial⟩

theorem a82465 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82465 ⟨trivial, a82464, trivial⟩

theorem a82466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2061.g82466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82467 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82467 ⟨trivial, a82466, trivial⟩

theorem a82468 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2061.g82468 ⟨trivial, a82467, trivial, trivial, trivial⟩

theorem a82469 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2061.g82469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82470 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82470 ⟨trivial, a82469, trivial⟩

theorem a82471 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82471 ⟨trivial, a82470, trivial⟩

theorem a82472 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2061.g82472 ⟨trivial, trivial, trivial, trivial⟩

theorem a82473 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82473 ⟨trivial, a82472, trivial⟩

theorem a82474 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2061.g82474 ⟨trivial, a82473, a82471, trivial, trivial, trivial, trivial, a82468, trivial⟩

theorem a82475 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2061.g82475 ⟨a82474, a82465, trivial, trivial, a82462, trivial⟩

theorem a82476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2061.g82476 ⟨a82475, a82454, trivial⟩

theorem a82477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2061.g82477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2061.g82478 ⟨a82477, trivial, trivial⟩

theorem a82479 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2061.g82479 ⟨trivial, a82478, trivial⟩

theorem a82480 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82480 ⟨trivial, a82479, trivial⟩

theorem a82481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2062.g82481 ⟨a82480, a82476, trivial⟩

theorem a82482 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82482 ⟨trivial, trivial, trivial, trivial⟩

theorem a82483 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2062.g82483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2062.g82484 ⟨a82483, a82482, trivial, trivial, trivial, trivial, trivial⟩

theorem a82485 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2062.g82485 ⟨a82484, trivial, trivial⟩

theorem a82486 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2062.g82486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2062.g82487 ⟨a82486, a82485, trivial⟩

theorem a82488 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82488 ⟨trivial, trivial, trivial, trivial⟩

theorem a82489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82489 ⟨trivial, trivial, trivial, trivial⟩

theorem a82490 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82490 ⟨trivial, trivial, trivial, trivial⟩

theorem a82491 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82491 ⟨trivial, a82490, trivial⟩

theorem a82492 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2062.g82492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2062.g82493 ⟨a82492, a82491, trivial, trivial, trivial, trivial, a82489, trivial⟩

theorem a82494 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2062.g82494 ⟨a82493, trivial, trivial⟩

theorem a82495 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2062.g82495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2062.g82496 ⟨a82495, trivial, trivial⟩

theorem a82497 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82497 ⟨trivial, a82496, trivial⟩

theorem a82498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82498 ⟨trivial, trivial, trivial, trivial⟩

theorem a82499 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2062.g82499 ⟨trivial, trivial, trivial, trivial, trivial, a82498, trivial⟩

theorem a82500 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2062.g82500 ⟨a82499, a82497, a82494, trivial⟩

theorem a82501 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82501 ⟨trivial, a82500, trivial⟩

theorem a82502 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82502 ⟨trivial, trivial, trivial, trivial⟩

theorem a82503 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2062.g82503 ⟨trivial, trivial, a82502, trivial⟩

theorem a82504 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82504 ⟨trivial, trivial, trivial, trivial⟩

theorem a82505 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2062.g82505 ⟨trivial, trivial, trivial, trivial⟩

theorem a82506 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82506 ⟨trivial, a82505, trivial⟩

theorem a82507 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2062.g82507 ⟨trivial, a82506, trivial, a82504, trivial⟩

theorem a82508 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82508 ⟨trivial, a82507, trivial⟩

theorem a82509 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 183 Block2062.g82509 ⟨trivial, a82508, trivial, trivial, a82503, trivial, trivial, trivial, trivial⟩

theorem a82510 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2062.g82510 ⟨a82509, a82501, a82488, trivial, trivial, a82487, trivial⟩

theorem a82511 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2062.g82511 ⟨a82510, a82481, trivial, trivial⟩

theorem a82512 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2062.g82512 ⟨trivial, trivial, trivial⟩

theorem a82513 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2062.g82513 ⟨trivial, trivial, trivial⟩

theorem a82514 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2062.g82514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2062.g82515 ⟨a82514, a82513, a82512, trivial⟩

theorem a82516 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2062.g82516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82517 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2062.g82517 ⟨a82516, trivial, trivial, trivial⟩

theorem a82518 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82518 ⟨trivial, a82517, trivial⟩

theorem a82519 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2062.g82519 ⟨trivial, a82518, trivial⟩

theorem a82520 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2063.g82520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82521 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2063.g82521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82522 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82522 ⟨trivial, a82521, trivial⟩

theorem a82523 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82523 ⟨trivial, a82522, trivial⟩

theorem a82524 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2063.g82524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82525 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block2063.g82525 ⟨a82524, trivial, a82523, trivial, trivial, trivial, trivial, a82520, trivial⟩

theorem a82526 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2063.g82526 ⟨a82525, a82519, trivial, trivial, trivial, a82515, trivial⟩

theorem a82527 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2063.g82527 ⟨a82526, trivial, trivial⟩

theorem a82528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2063.g82528 ⟨trivial, trivial, trivial, trivial⟩

theorem a82529 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82529 ⟨trivial, a82528, trivial⟩

theorem a82530 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2063.g82530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82531 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2063.g82531 ⟨a82530, a82529, trivial, trivial⟩

theorem a82532 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2063.g82532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82533 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2063.g82533 ⟨a82532, trivial, trivial, trivial, a82531, trivial⟩

theorem a82534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2063.g82534 ⟨a82533, a82527, trivial⟩

theorem a82535 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82535 ⟨trivial, a82534, trivial⟩

theorem a82536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2063.g82536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82537 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2063.g82537 ⟨a82536, trivial, trivial⟩

theorem a82538 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2063.g82538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2063.g82539 ⟨a82538, trivial, a82537, trivial⟩

theorem a82540 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2063.g82540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2063.g82541 ⟨a82540, trivial, trivial, trivial⟩

theorem a82542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82542 ⟨trivial, a82541, trivial⟩

theorem a82543 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2063.g82543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2063.g82544 ⟨a82543, a82542, trivial, trivial⟩

theorem a82545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2063.g82545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82546 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2063.g82546 ⟨a82545, a82544, trivial⟩

theorem a82547 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82547 ⟨trivial, a82546, trivial⟩

theorem a82548 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82548 ⟨trivial, a82547, trivial⟩

theorem a82549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2063.g82549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82550 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2063.g82550 ⟨a82549, trivial, trivial⟩

theorem a82551 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2063.g82551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2063.g82552 ⟨a82551, trivial, trivial⟩

theorem a82553 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82553 ⟨trivial, a82552, trivial⟩

theorem a82554 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2063.g82554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82555 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2063.g82555 ⟨a82554, a82553, a82550, trivial⟩

theorem a82556 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2063.g82556 ⟨trivial, a82555, trivial⟩

theorem a82557 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2063.g82557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2063.g82558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82559 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2063.g82559 ⟨trivial, trivial, a82558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
